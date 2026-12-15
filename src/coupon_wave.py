"""A synthetic periodic metrology coupon. All dimensions are in nm.

Compute reflected powers for a finite-thickness relief by a truncated
vector Fourier modal calculation (grcwa 0.1.2). One repeated 12 x 12
supercell contains one 6 x 9 motif. The ambient fills the empty squares.
No measured optical constants or experimental data are used.
"""
import numpy as np
from masks import EXAMPLES, require

PITCH, WAVELENGTH, HEIGHT = 100., 633., 80.
BASE, RIDGE = 1.46, 1.6
ORDERS = [(1, 0), (0, 1), (1, 1), (1, -1),
          (-1, 0), (0, -1), (-1, -1), (-1, 1)]


def coupons():
    """0 = clean A, 1..54 = edits of A, 55..108 = edits of B, 109 = clean B."""
    _, a, b = EXAMPLES["plane"]
    ab = np.array([[c == "#" for c in mask] for mask in (a, b)])
    flips = np.eye(54, dtype=bool)
    masks = np.vstack([ab[0], ab[0] ^ flips, ab[1] ^ flips, ab[1]])
    out = np.zeros((110, 12, 12), dtype=bool)
    # grcwa uses (x,y) array axes. Put the finite motif inside a blank rim.
    out[:, 3:9, 1:10] = masks.reshape(110, 9, 6).transpose(0, 2, 1)
    return out


def convolution(cells, g, ridge):
    """Integrate the piecewise constant permittivity over the exact squares."""
    u = g[:, 0, None] - g[:, 0]
    v = g[:, 1, None] - g[:, 1]
    # The origin is the centre of cell (0,0). Sinc includes pi.
    f = np.fft.fft2(cells) / cells.size
    factor = np.sinc(u / 12) * np.sinc(v / 12)
    return np.eye(len(g)) + (ridge**2 - 1) * f[u % 12, v % 12] * factor


def response(cells, h, height=HEIGHT, pitch=PITCH, wavelength=WAVELENGTH, ridge=RIDGE,
             base=BASE, check=None):
    """Square truncation from -h to h inclusive on each axis, normal incidence.

    Return eight reflected orders and specular reflection for x and y
    incident electric fields, as fractions of incident power. Powers include
    both output polarizations. An optional raster checks the analytic setup.
    """
    import grcwa
    from grcwa import rcwa
    period = 12 * pitch
    m = grcwa.obj((2*h+1)**2, [period, 0], [0, period], 1/wavelength, 0., 0., verbose=0)
    m.Add_LayerUniform(0., 1.)
    if check is None:
        m.Add_LayerFourier(height, None)
    else:
        m.Add_LayerGrid(height, 12*check, 12*check)
    m.Add_LayerUniform(0., base**2)
    m.Init_Setup(Gmethod=1)
    require(m.nG == (2*h+1)**2 and not np.any(m.G[0]), "truncation")
    if check is None:
        conv = convolution(cells, m.G, ridge)
        epsinv = np.linalg.inv(conv)
        transverse = np.kron(np.eye(2), conv)
        m.kp_list[1] = rcwa.MakeKPMatrix(m.omega, 1, epsinv, m.kx, m.ky)
        m.q_list[1], m.phi_list[1] = rcwa.SolveLayerEigensystem(
            m.omega, m.kx, m.ky, m.kp_list[1], transverse)
    else:
        eps = 1 + (ridge**2 - 1) * np.kron(cells, np.ones((check, check)))
        m.GridLayer_geteps(eps.ravel())
    idx = {tuple(g): i for i, g in enumerate(m.G)}
    pick = [idx[g] for g in ORDERS + [(0, 0)]]
    s11, _, s21, _ = rcwa.GetSMatrix(0, 2, m.q_list, m.phi_list, m.kp_list, m.thickness_list)
    output = []
    for p in [1, 0]:
        m.MakeExcitationPlanewave(p, 0., 1-p, 0.)
        rt, tt = s21 @ m.a0, s11 @ m.a0
        def flux(layer, a, b):
            return rcwa.GetZPoyntingFlux(a, b, m.omega, m.kp_list[layer],
                                          m.phi_list[layer], m.q_list[layer], byorder=1)
        r = -flux(0, m.a0, rt)[1].real
        t = flux(2, tt, m.bN)[0].real
        residual = abs(float(r.sum() + t.sum()) - 1.)
        require(residual < 1e-8 and min(r.min(), t.min()) > -1e-9, "power balance")
        output.append(np.r_[r[pick], residual])
    return np.array(output)


# Each preset is a separate numerical test. Vary the truncation for all
# labels before perturbing the assumed thickness by one nm in each direction.
PRESETS = [(7, 80), (9, 80), (11, 80), (13, 80), (13, 79), (13, 81), (15, 80)]


def simulate(h, height, folder):
    import csv
    from pathlib import Path
    from time import perf_counter
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / f"orders_{h}_{height}.csv"
    names = ["R" + str(j) for j in range(1, 9)] + ["specular", "imbalance"]
    header = ["label", "polarization"] + names
    start = perf_counter()
    with path.open("w", newline="", encoding="ascii") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header)
        for label, cells in enumerate(coupons()):
            both = response(cells, h, height=height)
            for pol, r in zip("xy", both):
                writer.writerow([label, pol] + [f"{v:.13e}" for v in r])
            f.flush()
            if label % 10 == 9:
                print(path.name, label + 1, round(perf_counter() - start, 2), flush=True)


def main():
    import argparse
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--h", type=int, help="maximum order in each axis (default preset sweep)")
    p.add_argument("--height", type=int, default=80)
    p.add_argument("--output", type=Path, default=Path("build/coupon"))
    a = p.parse_args()
    for h, height in (PRESETS if a.h is None else [(a.h, a.height)]):
        simulate(h, height, a.output)


if __name__ == "__main__":
    main()
