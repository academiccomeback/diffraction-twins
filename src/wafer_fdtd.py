"""Time-domain check of a periodic pattern and an isolated fault.

A scattered-field Yee scheme at a fixed optical frequency. Dimensions in nm,
fields with exp(-i omega t) convention, H scaled by the vacuum impedance.
OpenCL handles the time steps. All optical port reductions use double precision.
This module has no dependency on grcwa, its Fourier matrices or eigensolver.
"""
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
from time import perf_counter

import numpy as np
from masks import EXAMPLES, require


@dataclass(frozen=True)
class Test:
    # Natural index order is (x column, y row) even though storage is [z,y,x].
    layout: str = "A"
    dx: float = 10.
    panel: int = 0  # 0 means repeated infinitely. Otherwise panel by panel in open space.
    fault: tuple = ()  # column, row, copy column, copy row
    wavelength: float = 632.8
    pitch: float = 100.
    height: float = 80.
    ridge: float = 2.
    oxide: float = 100.
    film: float = 1.46
    substrate: complex = 3.88163 + .01896923j
    side_clear: float = 420.
    pml: float = 360.
    air: float = 300.
    backing: float = 140.
    steps_per_sample: int = 0
    samples: int = 24
    ramp: int = 5
    cfl: float = .55

    def grid(self, d):
        q = round(d/self.dx)
        require(abs(q*self.dx-d) < 1e-7 and q >= 0, f"grid alignment {d} / {self.dx}")
        return q

    def controls(self):
        return self.layout in ("empty", "full")

    def pixels(self):
        n = max(self.panel, 1)
        mask = np.zeros((n*12, n*12), dtype=bool)
        if self.controls():
            require(not self.fault, "no control edits")
            mask[:] = self.layout == "full"
        else:
            require(self.layout in ("A", "B"), "unknown mask")
            seed = EXAMPLES["plane"][1 if self.layout == "A" else 2]
            motif = np.array([x == "#" for x in seed]).reshape(9, 6)
            for row in range(n):
                for col in range(n):
                    mask[1+12*row:10+12*row, 3+12*col:9+12*col] = motif
            require(mask.sum() == n*n*27, "area")
            if self.fault:
                x, y, c, r = self.fault
                require(0 <= x < 6 and 0 <= y < 9 and 0 <= c < n and 0 <= r < n, "edit")
                mask[1+y+12*r, 3+x+12*c] ^= True
        return mask


def epsilon(f):
    return complex(f)**2


def stack(test, z, z0):
    """Unpatterned complex permittivity at a z index (oxide starts at z0)."""
    return np.where(z < z0, 1., np.where(
        z < z0+test.grid(test.oxide), epsilon(test.film), epsilon(test.substrate)))


def bare_wave(test, nz, z0, period, courant):
    # Solve the discrete normal-incidence system from the outgoing half-space
    # back to the air. The centered update uses the exact loss at this omega.
    z = np.arange(nz)
    normal = stack(test, z+.5, z0)
    tangent = (normal+stack(test, z-.5, z0))*.5
    loss = math.tan(np.pi/period)
    q = np.column_stack((tangent.real, tangent.imag*loss,
                         normal.real, normal.imag*loss)).astype('f')
    k = 2*math.sin(np.pi/period)/courant
    phase = 2*math.asin(k/2)
    ks = 2*np.arcsin(k*test.substrate/2)
    ratio = np.exp(1j*ks)
    for value in tangent[z0:z0+test.grid(test.oxide)+1][::-1]:
        ratio = 1/(2.-k*k*value-ratio)
    r = (ratio*np.exp(-1j*phase)-1)/(1-ratio*np.exp(1j*phase))
    incident = np.exp(1j*(z-z0)*phase)
    both = incident + r*np.conj(incident)
    return q, both, r


def damping(n, width, offset, courant):
    """Cubic matched coordinate stretch with a small complex frequency shift."""
    if width == 0:
        return np.zeros((n, 2), dtype='f')
    z = np.arange(n)+offset
    u = np.clip(1-np.minimum(z, n-1-z)/width, 0, 1)
    sigma = 36.*u**3/width
    alpha = .4*(1.-u)/width
    b = np.exp(-(sigma+alpha)*courant)
    return np.column_stack((b, (b-1)*sigma/(sigma+alpha))).astype('f')


def edge_fill(mask):
    """Fractional tangential area of each Yee dual face of an aligned relief."""
    v = mask.astype('f')
    x = .5*(v+np.roll(v, 1, axis=0))
    y = .5*(v+np.roll(v, 1, axis=1))
    z = .5*(x+np.roll(x, 1, axis=1))
    return np.stack([x,y,z,np.zeros_like(x)], axis=-1)


def as_pair(z):
    return np.ascontiguousarray(np.array([z.real, z.imag], dtype='f'))


def devices():
    import pyopencl as cl
    return [(p.name, d) for p in cl.get_platforms() for d in p.get_devices()]


def context(device=0):
    import pyopencl as cl
    d = devices()[device][1]
    return cl.Context(devices=[d])


class Run:
    def __init__(self, test, ctx, custom_fill=None, profiled=False):
        import pyopencl as cl
        self.ctx = ctx
        self.q = cl.CommandQueue(ctx)
        self.t = t = test
        self.width = t.grid(t.pitch)
        self.top = t.grid(t.pml+t.air)
        self.z0 = self.top + t.grid(t.height)
        self.mon = self.top - round(t.air*.57/t.dx)
        self.pad = t.grid(t.side_clear+t.pml) if t.panel else 0
        self.side = t.grid(t.pml) if t.panel else 0
        self.edge = t.grid(t.pml)
        self.size = self.width*12*max(1, t.panel)
        self.nx = self.ny = dim = self.size + 2*self.pad
        self.nz = self.z0 + t.grid(t.oxide+t.backing+t.pml) + 1
        self.volume = dim**2*self.nz
        self.slices = self.z0-self.top+2
        self.adjust = t.steps_per_sample or math.ceil(t.wavelength/(t.samples*t.dx*t.cfl))
        self.period = t.samples*self.adjust
        self.courant = t.wavelength/self.period/t.dx
        require(0 < self.courant < 1/math.sqrt(3), "CFL stability")
        require(self.volume < 2**31-1 and self.slices*t.height > 0, "grid size")
        require(self.top > self.mon > self.edge and self.edge > 4, "absorbing layer")
        self.dt = t.wavelength/self.period
        self.layer, self.background, self.reflection = bare_wave(t, self.nz, self.z0, self.period, self.courant)
        mask = np.kron(t.pixels(), np.ones((self.width, self.width), bool))
        padmask = np.pad(mask, self.pad)
        self.profiled = profiled
        self.profile = None
        if custom_fill is None:
            fills = edge_fill(padmask)
        else:
            require(custom_fill.shape == (self.size,self.size,3) and
                    -1e-6 <= custom_fill.min() and custom_fill.max() <= 1.+1e-6, "effective fill")
            fills = np.zeros((dim,dim,4), 'f')
            fills[self.pad:self.pad+self.size, self.pad:self.pad+self.size, :3] = custom_fill
        self.coverage = fills[self.pad:self.pad+self.size, self.pad:self.pad+self.size, :3].copy()
        if custom_fill is None:
            require(np.allclose(self.coverage.sum((0,1), dtype='d'), mask.sum()), "tangential fill")
        dims = dict(NX=dim, NY=dim, NZ=self.nz, TOP=self.top, ZERO=self.z0, MON=self.mon,
                    PAD=self.pad, SIDE=self.side, EDGE=self.edge, PROFILE=int(profiled))
        area = dim*dim
        self.ncells = c = self.size**2*self.slices
        self.memory = 24*self.volume + 32*self.side*dim*self.nz*2 + 32*self.edge*area + 16*area + 24*c
        if profiled:
            self.memory += 24*self.size**2*(self.slices-1)
        device = ctx.devices[0]
        require(self.memory < device.global_mem_size*.8 and
                max(4*self.volume, 24*c) < device.max_mem_alloc_size, "device memory")
        self.prog = cl.Program(ctx,Path(__file__).with_name('wafer_steps.cl').read_text('utf8')).build(
            options=[f"-D{k}={v}" for k,v in dims.items()])
        self.advance, self.record = self.prog.advance, self.prog.record

        def readonly(host):
            return cl.Buffer(ctx, cl.mem_flags.READ_ONLY | cl.mem_flags.COPY_HOST_PTR,
                             hostbuf=np.ascontiguousarray(host))

        def empty(n):
            return cl.Buffer(ctx, cl.mem_flags.READ_WRITE, size=n)

        self.field = [[empty(4*self.volume) for _ in range(3)] for _ in range(2)]
        self.hist, self.cpml = [], []
        for offset in (.5, 0.):
            self.hist.append([empty(16*max(1,self.side)*dim*self.nz) for _ in range(2)]
                             +[empty(16*self.edge*area)])
            self.cpml.append([readonly(damping(n,w,offset,self.courant)) for n,w in
                              [(dim,self.side),(dim,self.side),(self.nz,self.edge)]])
        self.setup = [readonly(self.layer),readonly(fills),readonly(self.background.astype('F'))]
        self.collected = empty(24*c)
        self.device = device.name
        self.shape = (dim, dim, self.nz)

    def set_profile(self, incident):
        """Set all three incident plus bare reflection fields in the relief."""
        import pyopencl as cl
        require(self.profiled and incident.shape==(3,self.slices-1,self.size,self.size)
                and np.isfinite(incident).all(), "profile")
        self.profile = np.ascontiguousarray(incident,dtype='F')
        self.setup[2] = cl.Buffer(self.ctx,cl.mem_flags.READ_ONLY | cl.mem_flags.COPY_HOST_PTR,
                                  hostbuf=self.profile)

    def excite(self, axis, windows, length=3, diagnostic=False):
        """Yield a group of phasors after each designated optical cycle."""
        import pyopencl as cl
        q = self.q
        t = self.t
        require(not self.profiled or self.profile is not None, "missing background")
        require(axis in (0,1) and min(windows) >= t.ramp+length, "windows")
        require(all(b-a >= length for a,b in zip(windows,windows[1:])), "overlap")
        for row in self.field+self.hist:
            for b in row:
                cl.enqueue_fill_buffer(q, b, np.float32(0), 0, b.size)
        period = self.period
        weight = 2./(length*t.samples)
        capture = {k for end in windows for k in range(end-length, end)}
        tail = [np.int32(axis), np.float32(t.ridge**2-1)]
        args = [(q,self.shape,None, np.int32(j),np.float32(self.courant),
                 *self.field[j],*self.field[1-j],*self.hist[j],*self.cpml[j],*self.setup)
                for j in (0,1)]
        harmonics = np.exp(2j*np.pi*np.arange(period)/period)

        def signal(step):
            u = min(1., step/(period*t.ramp))
            return harmonics[step%period] * (u**3*(10.-15.*u+6.*u**2))

        inc = [as_pair(signal(k+1)-signal(k)) for k in range((t.ramp+1)*period)]
        clock = perf_counter()
        for k in range(windows[-1]):
            for tick in range(period):
                df = inc[min(k,t.ramp)*period+tick]
                self.advance(*args[0], df, *tail)
                self.advance(*args[1], df, *tail)
                if k in capture and (tick+1)%self.adjust==0:
                    start = tick+1==self.adjust and k+length in windows
                    phase = as_pair(harmonics[(tick+1)%period]*weight)
                    self.record(q, (self.size, self.size, self.slices), None,
                                *self.field[0], self.collected, phase, np.int32(start))
            q.finish()
            if diagnostic:
                print("cycle", k+1, "elapsed", round(perf_counter()-clock,2), flush=True)
            if k+1 in windows:
                a = np.empty((3,self.slices,self.size,self.size), 'F')
                cl.enqueue_copy(q, a, self.collected)
                require(np.isfinite(a).all(), "finite fields")
                yield k+1, a

    def polarization(self, fields, axis):
        """Polarization density in the relief including half-volume boundary weights."""
        u = fields[:, :-1].copy()
        if self.profiled:
            u += self.profile
        else:
            u[axis] += self.background[self.top:self.z0+1,None,None]
        u *= (self.t.ridge**2-1)*self.coverage.transpose(2,0,1)[:,None]
        u[:2, [0,-1]] *= .5
        u[2,-1] = 0
        return u

    def flux_plane(self, fields):
        """Periodic upward order powers measured directly in air. No projection code."""
        require(not self.t.panel, "use volume radiation for finite apertures")
        m = np.arange(self.size)
        ft = np.fft.fft2(fields[:2,-1].astype('D'))/self.size**2
        star = 2*math.sin(math.pi/self.period)/self.courant
        a = 2*np.sin(np.pi*np.fft.fftfreq(self.size))/star
        x, y = a[None,:], a[:,None]
        cosz = np.sqrt(np.maximum(1-x*x-y*y,0.))
        xx = ft[0] * np.exp(-1j*np.pi*np.fft.fftfreq(self.size))[None,:]
        yy = ft[1] * np.exp(-1j*np.pi*np.fft.fftfreq(self.size))[:,None]
        zz = (x*xx+y*yy)/np.where(cosz > 1e-6, cosz, 1.)
        # Normal flux on a staggered grid averages magnetic fields at the two
        # adjacent half-steps in z. The temporal averaging cancels in a ratio.
        flux = cosz*np.sqrt((1-(star*cosz*.5)**2)/(1-(star*.5)**2))
        return (abs(xx)**2 + abs(yy)**2 + abs(zz)**2)*flux

    def metrics(self):
        return dict(grid=list(self.shape), period=self.period, cfl=self.courant,
                    memory_mib=round(self.memory/1048576, 1),
                    bare_reflectance=abs(self.reflection)**2)


def ports(a, cfg, axis, wavelengths=None, discrete=True):
    """Upward reflected amplitude from the electric polarization.

    Input transverse direction cosines are normalized by the air wavenumber.
    The direct field propagates upward. The second term reflects from the bare
    planar stack after first propagating down. Unit p polarization has the same
    tangential sign on both branches. Ex, Ey and Ez occupy different grid edges.
    """
    if wavelengths is None:
        orders = [(1,0), (0,1), (1,1), (1,-1), (-1,0), (0,-1), (-1,-1), (-1,1)]
        wavelengths = np.array(orders)*cfg.wavelength/(12*cfg.pitch)
    size = a.shape[-1]
    k = 2*np.pi/cfg.wavelength
    x, y = np.asarray(wavelengths).T
    n = np.hypot(x, y)
    require(np.all((n > 0) & (n < 1)), "nonzero propagating directions")
    # In the discrete radiation formula, use the exact lattice wavenumbers
    # and interface admittances. The cosine in flux comes from averaging H
    # at the two half steps straddling a plane of tangential E components.
    a0 = 2*math.pi/cfg.wavelength
    if discrete:
        period = cfg.samples*(cfg.steps_per_sample or math.ceil(cfg.wavelength/(cfg.samples*cfg.dx*cfg.cfl)))
        k0 = 2*math.sin(np.pi/period)*period/cfg.wavelength
        ux = 2*np.sin(k*x*cfg.dx/2)/(k0*cfg.dx)
        uy = 2*np.sin(k*y*cfg.dx/2)/(k0*cfg.dx)
    else:
        k0 = a0
        ux, uy = x, y
    n = np.hypot(ux, uy)
    u, v = ux/n, uy/n
    c = np.sqrt(1-n*n)
    layer = np.sqrt(cfg.film**2-n*n)
    bottom = np.sqrt(cfg.substrate**2-n*n+0j)

    def wave(g):
        return 2*np.arcsin(k0*g*cfg.dx/2)/cfg.dx if discrete else k0*g

    def corr(g):
        return np.cos(wave(g)*cfg.dx/2) if discrete else 1.

    def bounce(air, mid, sub):
        left = (air-mid)/(air+mid)
        right = (mid-sub)/(mid+sub)
        term = right*np.exp(2j*wave(layer)*cfg.oxide)
        return (left+term)/(1+left*term)

    rs = bounce(c*corr(c), layer*corr(layer), bottom*corr(bottom))
    rp = bounce(corr(c)/c, cfg.film**2*corr(layer)/layer, cfg.substrate**2*corr(bottom)/bottom)
    out = []
    # Reduce qx and qy independently for regular pupil sampling.
    xs, ids = np.unique(x,return_inverse=True)
    ys, jds = np.unique(y,return_inverse=True)
    loc = cfg.dx*np.arange(size)
    ix = np.exp(-1j*k*loc[:,None]*xs[None,:])/size
    iy = np.exp(-1j*k*ys[:,None]*loc[None,:])/size
    z = (np.arange(a.shape[1])-(a.shape[1]-1))*cfg.dx
    for j, cube in enumerate(a):
        # x runs fastest in storage. A stagger by half a grid step contributes
        # a transverse phase that cannot be shared across field components.
        shift = np.exp(-.5j*cfg.dx*k*(x if j==0 else y if j==1 else x*0))
        above, below = 0, 0
        for level, plane in enumerate(cube):
            p = ((iy @ plane) @ ix)[jds,ids]*shift
            travel = np.exp(1j*wave(c)*(z[level]+(.5*cfg.dx if j==2 else 0)))
            above += p*travel
            below += p*np.conj(travel)
        out.append((above,below))
    (xa,xb),(ya,yb),(za,zb) = out
    prefactor = 1j*k0*cfg.dx/(2*c*corr(c))
    s = prefactor*((-v*xa+u*ya)+rs*(-v*xb+u*yb))
    p = prefactor*((c*(u*xa+v*ya)+n*za)+rp*(c*(u*xb+v*yb)-n*zb))
    return s, p, c*corr(c)/corr(1.)


def direct(a, cfg, axis, points=None, discrete=True):
    s, p, c = ports(a, cfg, axis, points, discrete)
    return c*(abs(s)**2+abs(p)**2)
