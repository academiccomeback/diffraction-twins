"""Vector diffraction of dielectric patterns on an oxide-coated silicon wafer.

All lengths are in nanometers. See INSPECTION.md for scope and optical inputs.
Coordinates x, y match coupon_wave. Positive z points down into the wafer.
Each calculation includes the fundamental and all retained evanescent orders.
The two incident linear polarizations are mutually incoherent.
"""
import argparse
import csv
from dataclasses import dataclass
import math
from pathlib import Path
import time

import numpy as np
from coupon_wave import ORDERS, convolution, coupons
from masks import require

ROOT = Path(__file__).resolve().parents[1]
WAVELENGTH = 632.8
OXIDE = 1.46
SILICON = 3.88163 + 0.01896923j
PERIOD = 1200.0
RIDGE = 2.0


@dataclass(frozen=True)
class Setup:
    ridge: float = RIDGE
    oxide: float = 100.
    height: float = 80.
    bias: float = 0.
    taper: float = 0.
    slices: int = 1
    theta: float = 0.
    phi: float = 0.


def profiles():
    yield "nominal", Setup()
    yield "silica", Setup(ridge=OXIDE)
    for h in [76, 79, 81, 84]:
        yield f"height{h}", Setup(height=h)
    for h in [0, 50, 95, 105, 150]:
        yield f"oxide{h}", Setup(oxide=h)
    for b in [-2, 2]:
        yield f"bias{b:+}", Setup(bias=b)
    for n in [1.89, 1.98, 2.02]:
        yield f"index{n:.2f}", Setup(ridge=n)
    for s in [2, 4, 8]:
        yield f"taper{s}", Setup(taper=3., slices=s)
    for deg in range(0, 360, 45):
        yield f"angle{deg}", Setup(theta=2., phi=deg)


def biased_coefficients(mask, h, bias):
    """Fourier coefficients of an exact dilation or erosion by a square.

    Start from the union of the occupied cells. Grow this set by b if b>0.
    For erosion, grow its complement by -b. The empty guard border around
    the motif makes the local construction unambiguous at the cell edges.
    """
    require(abs(bias) < 50, "bias domain")
    # Cell j is centered at j * 100, including along y.
    b = abs(bias)
    bounds = np.arange(13) * 100. - 50.
    knots = np.unique(np.clip(np.r_[bounds, bounds+b, bounds-b], -50, PERIOD-50))
    mid = (knots[:-1]+knots[1:])/2
    support = (np.abs(mid[:, None]-np.arange(12)*100) < 50+b).astype(float)
    src = ~mask if bias < 0 else mask
    active = support @ src.astype(float) @ support.T > .5
    if bias < 0:
        active = ~active
    orders = np.arange(-2*h, 2*h+1)[:, None]
    widths = np.diff(knots)/PERIOD
    basis = (widths * np.sinc(orders * widths)
             * np.exp(-2j*np.pi * orders * (mid/PERIOD)))
    return basis @ active.astype(float) @ basis.T


def epsilon_matrix(mask, g, h, ridge, bias):
    if bias == 0.:
        return convolution(mask, g, ridge)
    f = biased_coefficients(mask, h, bias)
    a = g[:, 0, None] - g[:, 0] + 2*h
    b = g[:, 1, None] - g[:, 1] + 2*h
    return np.eye(len(g)) + (ridge**2 - 1.) * f[a, b]


def transverse_eps(mask, g, h, ridge, bias):
    """Inverse Fourier rule at normal discontinuities of axis-aligned walls.

    For each strip transverse to x, D_x is continuous at boundaries normal
    to x. Invert the finite 1/epsilon matrix there before projecting in y.
    Exchange the axes for D_y. The field coordinates in the magnetic-field
    eigensystem are (-E_y,E_x), so D_y occupies the first block. See Li (1997).
    """
    b = abs(bias)
    v = np.arange(13) * 100. - 50.
    knots = np.unique(np.clip(np.r_[v, v+b, v-b], -50, PERIOD-50))
    mid = (knots[:-1]+knots[1:])/2
    keep = (np.abs(mid[:, None]-np.arange(12)*100) < 50+b).astype(float)
    active = keep @ ((~mask if bias < 0 else mask).astype(float)) @ keep.T > .5
    if bias < 0:
        active = ~active
    orders = np.arange(-2*h,2*h+1)[:,None]
    widths = np.diff(knots)/PERIOD
    phase = widths*np.sinc(orders*widths)*np.exp(-2j*np.pi*orders*(mid/PERIOD))
    groups = np.arange(2*h+1)
    diff = groups[:,None] - groups + 2*h

    def component(x, y, strips):
        coeff = phase @ (strips.astype(float)*(1/ridge**2-1))
        coeff[2*h] += 1.
        D = np.linalg.inv(coeff[diff].transpose(2,0,1))
        table = np.einsum("ij,jkl->ikl",phase,D,optimize=True)
        return table[y[:,None]-y+2*h,x[:,None]+h,x+h]

    u, v = g.T
    eps = np.zeros((2*len(g),2*len(g)), complex)
    eps[:len(g),:len(g)] = component(v,u,active.T)
    eps[len(g):,len(g):] = component(u,v,active)
    return eps


def run(mask, h, cfg, inverse=False):
    """Reflected and entering substrate powers, normalized by incident flux."""
    import grcwa
    from grcwa import rcwa
    require(cfg.height > 0 and cfg.oxide >= 0 and cfg.slices >= 1, "layer dimensions")
    model = grcwa.obj((2*h+1)**2, [PERIOD, 0], [0, PERIOD], 1/WAVELENGTH,
                      math.radians(cfg.theta), math.radians(cfg.phi), verbose=0)
    model.Add_LayerUniform(0., 1.)
    for _ in range(cfg.slices):
        model.Add_LayerFourier(cfg.height/cfg.slices, None)
    if cfg.oxide:
        model.Add_LayerUniform(cfg.oxide, OXIDE**2)
    model.Add_LayerUniform(0., SILICON**2)
    model.Init_Setup(Gmethod=1)
    require(model.nG == (2*h+1)**2 and not np.any(model.G[0]), "square basis")
    for j in range(1, 1+cfg.slices):
        # The bottom follows the planar mask. Top edges recede by taper on each side.
        shift = cfg.bias - cfg.taper * (1.-(j-.5)/cfg.slices)
        eps = epsilon_matrix(mask, model.G, h, cfg.ridge, shift)
        kp = rcwa.MakeKPMatrix(model.omega, 1, np.linalg.inv(eps), model.kx, model.ky)
        model.kp_list[j] = kp
        model.q_list[j], model.phi_list[j] = rcwa.SolveLayerEigensystem(
            model.omega, model.kx, model.ky, kp, transverse_eps(mask,model.G,h,cfg.ridge,shift) if inverse else np.kron(np.eye(2), eps))
    output = []
    last = len(model.q_list)-1
    s11, _, s21, _ = rcwa.GetSMatrix(0, last, model.q_list, model.phi_list,
                                      model.kp_list, model.thickness_list)
    loc = {tuple(g): i for i, g in enumerate(model.G)}
    pick = [loc[p] for p in ORDERS + [(0, 0)]]
    for pol in [1., 0.]:
        model.MakeExcitationPlanewave(pol, 0., 1.-pol, 0.)
        def flux(j, a, b):
            return rcwa.GetZPoyntingFlux(a, b, model.omega, model.kp_list[j],
                                          model.phi_list[j], model.q_list[j], byorder=1)
        # The half-space is absorbing. T denotes flux entering silicon at the
        # interface. It includes all modes there, even if they decay rapidly.
        r = -flux(0, model.a0, s21 @ model.a0)[1].real*model.normalization
        t = flux(last, s11 @ model.a0, model.bN)[0].real*model.normalization
        residual = abs(1.-r.sum()-t.sum())
        require(residual < 1e-8 and r.min() > -1e-9 and t.sum() >= 0, "power conservation")
        require(abs(r[pick].sum()-r.sum()) < 1e-8, "all reflected orders")
        output.append(np.r_[r[pick], r.sum(), t.sum(), residual])
    return np.array(output)


KEYS = ["h", "condition", "label", "polarization"]
FIELDS = [f"R{i}" for i in range(1, 9)] + ["specular", "reflected", "entered", "imbalance"]

def jobs():
    # Anchor both materials at multiple cutoffs. All sensitivity calculations
    # use matched bases and appear twice so changes can be separated from drift.
    cases = list(profiles())
    for h in (7, 9, 13, 17, 19, 21):
        for name, cfg in cases[:2]:
            yield h, name, cfg
    for h in (9, 13):
        for name, cfg in cases[2:]:
            yield h, name, cfg


def fresnel(oxide=100., ridge=None, height=80.):
    """Exact specular power at normal incidence for a planar layer control."""
    media = [1.]
    widths = [0.]
    if ridge is not None:
        media.append(ridge)
        widths.append(height)
    media.extend([OXIDE, SILICON])
    widths.extend([oxide, 0.])
    r = 0j
    for j in range(len(media)-2, -1, -1):
        n, p = media[j:j+2]
        a = (n-p)/(n+p)
        b = r*np.exp(4j*np.pi*p*widths[j+1]/WAVELENGTH)
        r = (a+b)/(1+a*b)
    return abs(r)**2


def validate_rule(h=4):
    """Check the inverse rule on a uniform film and a one-dimensional grating."""
    g = np.array([(i,j) for i in range(-h,h+1) for j in range(-h,h+1)])
    mask = np.ones((12,12),bool)
    all_ridge = transverse_eps(mask,g,h,RIDGE,0.)
    require(np.max(abs(all_ridge-RIDGE**2*np.eye(2*len(g)))) < 1e-12,"homogeneous layer")
    mask[6:,:] = False
    e=transverse_eps(mask,g,h,RIDGE,0.)
    # For stripes normal to x, Ey is tangential and Ex is normal.
    regular=convolution(mask,g,RIDGE)
    inverted=np.linalg.inv(convolution(mask,g,1/RIDGE))
    require(np.max(abs(e[:len(g),:len(g)]-regular)) < 1e-12,"tangential rule")
    require(np.max(abs(e[len(g):,len(g):]-inverted)) < 1e-12,"normal rule")


def controls():
    validate_rule()
    for mask, n in [(np.zeros((12, 12), bool), None), (np.ones((12, 12), bool), RIDGE)]:
        for oxide in (0., 100.):
            cfg = Setup(oxide=oxide)
            powers = run(mask, 3, cfg)
            ref = fresnel(oxide, n)
            require(max(abs(powers[:, 8]-ref)) < 2e-11, "multilayer Fresnel control")
            require(powers[:, :8].max() < 1e-15, "flat wafer diffraction")
    g = np.array([(i, j) for i in range(-4, 5) for j in range(-4, 5)])
    for mask in coupons()[[0, 109]]:
        a = convolution(mask, g, RIDGE)
        b = biased_coefficients(mask, 4, 0.)
        d = g[:, None] - g[None, :]
        q = np.eye(len(g)) + (RIDGE**2-1) * b[8+d[..., 0], 8+d[..., 1]]
        require(np.max(abs(q-a)) < 1e-12, "zero edge bias")
        areas = [biased_coefficients(mask, 1, bias)[2, 2].real for bias in (-2., 0., 2.)]
        require(areas[0] < areas[1] < areas[2], "ordered fill")
        require(abs(areas[1]-27/144) < 1e-14, "unit cell area")
    a = run(coupons()[0], 5, Setup())
    b = run(coupons()[0], 5, Setup(slices=2))
    require(np.max(abs(a-b)) < 2e-11, "unchanged split layer")
    print("Planar Fresnel, fill, Fourier and split-layer controls passed.", flush=True)


def solve(folder, selected=None, inverse=False):
    folder.mkdir(exist_ok=True, parents=True)
    start = time.monotonic()
    shapes = coupons()
    path = folder / ("wafer_li.csv" if inverse else "wafer.csv")
    with path.open("w", encoding="ascii", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow(KEYS + FIELDS)
        for h, name, cfg in jobs():
            if selected and h not in selected:
                continue
            for label in (0, 109):
                pair = run(shapes[label], h, cfg, inverse=inverse)
                for pol, row in zip("ps", pair):
                    w.writerow([h, name, label, pol] + [f"{x:.13e}" for x in row])
                stream.flush()
                print(h, name, label, "R2 ppm", round(pair[:, 1].mean()*1e6, 5),
                      "R", round(pair[:, 9].mean(), 6), "elapsed",
                      round(time.monotonic()-start, 2), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=ROOT/"build/wafer")
    ap.add_argument("--inverse", action="store_true", help="Li inverse Fourier rule on axis-aligned walls")
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--cutoffs", nargs="+", type=int)
    params = ap.parse_args()
    controls()
    if not params.control:
        solve(params.output, params.cutoffs, params.inverse)
