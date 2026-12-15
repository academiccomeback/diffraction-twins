"""Check the discrete complex reflection and polarization radiation amplitudes.

Solve each transverse Fourier component as a first-order system on staggered
planes with outgoing substrate termination. This shares the Yee mesh and
material model with the solver. It uses neither a Fresnel recursion nor an
outgoing Green function. Arbitrary complex polarizations test all three
field components, including the two interfaces and the half-grid offsets.
No OpenCL context, recorded field maps or external optical data are needed.
"""
from pathlib import Path
import sys

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_fdtd.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_beam import transfer
from wafer_fdtd import Test, ports
from wafer_runs import SENSORS


def solve(t, period, source, direction, tm):
    """Time convention exp(-i omega t), positive z into the substrate.

    E is tangential. Its magnetic partner H is -H_radial for TE and H_s
    for TM, with vacuum impedance absorbed. A forward wave has H = Y E
    at equal z. E_j and H_(j-1/2) are the two incoming data at step j.
    """
    phase = 2*np.pi*t.dx/t.wavelength
    k = 2*np.sin(np.pi/period)*period*t.dx/t.wavelength
    x, y = direction
    a, b = 2*np.sin(.5*phase*direction)/k
    n = np.hypot(a, b)
    u, v = a/n, b/n
    air = np.sqrt(1-n*n)
    sub = np.sqrt(t.substrate**2-n*n+0j)
    da = 2*np.arcsin(k*air/2)
    ds = 2*np.arcsin(k*sub/2)
    ya = 1/air if tm else air
    ys = t.substrate**2/sub if tm else sub
    top = t.grid(t.height)  # index of the top of the substrate stack
    last = top + t.grid(t.oxide)
    row, col = np.indices(source.shape[-2:])

    def project(p, ox, oy):
        shift = np.exp(-1j*phase*((col+ox)*x+(row+oy)*y))
        return np.mean(p*shift, axis=(1, 2))

    px = project(source[0], .5, 0.)
    py = project(source[1], 0., .5)
    pz = project(source[2], 0., 0.)
    pt = u*px+v*py if tm else -v*px+u*py

    def eps(j):
        return 1. if j < top else t.film**2 if j < last else t.substrate**2

    def residual(incident, reflected, source_scale):
        # Set both free-space waves just above the relief, then propagate
        # H and E in alternating half-steps. The normal field eliminated
        # from the TM update is Ez = -(n H + Pz) / eps_normal.
        e = incident + reflected
        h = ya*(np.exp(-.5j*da)*incident - np.exp(.5j*da)*reflected)
        for j in range(last+1):
            normal = eps(j)
            tangent = .5*(normal+eps(j-1))
            drive = source_scale*pt[j] if j <= top else 0.
            h += 1j*k*((tangent if tm else tangent-n*n)*e+drive)
            if j < last:
                z = source_scale*pz[j] if j < top else 0.
                e += 1j*k*(h - n*(n*h+z)/normal if tm else h)
        # Outgoing waves in the substrate give zero residual.
        return h - ys*np.exp(.5j*ds)*e

    denom = residual(0., 1., 0.)
    r = -residual(1., 0., 0.)/denom
    out = -residual(0., 0., 1.)/denom
    # At the air plane j = -1, average H at the two adjacent planes.
    # Both temporal averages cancel against the normal incidence standard.
    e = out*np.exp(1j*da)
    h = -.5*ya*out*(np.exp(.5j*da)+np.exp(1.5j*da))
    normal_flux = np.cos(np.arcsin(k/2))
    power = -np.real(e*h.conjugate())/normal_flux
    # Compare at the oxide surface. TM output uses the full unit vector.
    return (r*np.exp(-2j*da*top), out*np.exp(-1j*da*top)/(air if tm else 1.), power)


def controls():
    rng = np.random.default_rng(836)
    points = np.vstack((SENSORS*6.328, [[-.12,.74], [.457,-.594], [-.901,-.301],
                                      [-.641,.361], [.001,-.001]]))
    errors = []
    for step in (10., 20/3, 5., 4., 2.5):
        for oxide in (0., 100.):
            t = Test(dx=step, oxide=oxide)
            period = t.samples*int(np.ceil(t.wavelength/(step*t.samples*t.cfl)))
            shape = (3, t.grid(t.height)+1, 8, 8)
            p = rng.normal(size=shape) + 1j*rng.normal(size=shape)
            p[2, -1] = 0.
            far = ports(p, t, 0, points)
            stack = transfer(t, period, *points.T)
            for i, point in enumerate(points):
                for tm in (0, 1):
                    r, out, power = solve(t, period, p, point, tm)
                    pred = far[tm][i]
                    errors.append((abs(r-stack[4+tm][i]), abs(out-pred),
                                   abs(power-far[2][i]*abs(pred)**2)))
    maxima = np.max(errors, axis=0)
    require(np.max(maxima) < 1e-12, "discrete field transfer and power check")
    return dict(cases=len(errors), reflection=float(maxima[0]),
                amplitude=float(maxima[1]), flux=float(maxima[2]))


if __name__ == "__main__":
    print(controls())
