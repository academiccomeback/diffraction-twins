"""Cross-check the grcwa calculations at modest truncation.

The second calculation below uses tangential electric and magnetic fields
and a direct matrix exponential. It shares the finite Fourier basis and
Maxwell model with the production solver. The convolution, boundary match,
field propagation, order indexing and flux calculations are independent.
All lengths are in nm. Run from the repository root.
"""
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import expm
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from coupon_wave import (BASE, HEIGHT, ORDERS, PITCH, RIDGE, WAVELENGTH,
                         coupons, response)
from masks import require


def transfer(mask, h):
    """exp(-i omega t). z points from the air into the substrate.

    Work with the first order Maxwell system for transverse fields,
        d(E,H)/dz = i k0 (A H, B E).
    Eliminate Ez with the inverse of the permittivity convolution.
    This dense transfer matrix is suitable for thin layers at low cutoffs.
    """
    gs = [(i, j) for i in range(-h, h+1) for j in range(-h, h+1)]
    n = len(gs)
    xy = np.argwhere(mask)
    # Integrate each rectangle by direct complex phase sums, no FFT.
    g = np.array(gs)
    factors = np.exp(-2j*np.pi/12 * (g @ xy.T))
    shape = np.prod(np.sinc((g[:, None, :] - g[None, :, :])/12), axis=2)
    eye = np.eye(n)
    eps = eye + (RIDGE**2 - 1) * (factors @ factors.conj().T) * shape / 144
    ie = np.linalg.inv(eps)
    u, v = (g * (WAVELENGTH / (12*PITCH))).T
    x, y = np.diag(u), np.diag(v)
    a = np.block([[x@ie@y, eye - x@ie@x], [y@ie@y - eye, -y@ie@x]])
    b = np.block([[-x@y, x@x - eps], [eps - y@y, y@x]])
    zero = np.zeros_like(a)
    t = expm(2j*np.pi*HEIGHT/WAVELENGTH * np.block([[zero, a], [b, zero]]))

    def admittance(index):
        # Forward waves decay in the substrate. Backward waves use -Y.
        w = np.sqrt(index**2 - u*u - v*v + 0j)
        return np.block([[np.diag(-u*v/w), -np.diag(w + v*v/w)],
                         [np.diag(w + u*u/w), np.diag(u*v/w)]])

    top, bottom = admittance(1.), admittance(BASE)
    # [H - Y_base E] at exit must vanish. At entry H = Y_air (Ei - Er).
    boundary = t[2*n:] - bottom @ t[:2*n]
    l, r = boundary[:, :2*n], boundary[:, 2*n:] @ top
    inc = np.zeros((2*n, 2))
    inc[gs.index((0, 0)), 0] = inc[gs.index((0, 0))+n, 1] = 1
    er = np.linalg.solve(l - r, -(l + r) @ inc)
    hr = -top @ er
    power = (er[n:] * hr[:n].conj() - er[:n] * hr[n:].conj()).real
    return power[[gs.index(order) for order in ORDERS + [(0, 0)]]].T


def fresnel(n):
    front = (1. - n)/(1. + n)
    back = (n - BASE)/(n + BASE)
    p = np.exp(4j*np.pi*n*HEIGHT/WAVELENGTH)
    return abs((front + back*p)/(1. + front*back*p))**2


def controls():
    cells = coupons()
    errors = {}
    for m, n in [(np.zeros_like(cells[0]), 1.), (np.ones_like(cells[0]), RIDGE)]:
        data = response(m, 3)
        err = max(abs(data[:, 8] - fresnel(n)).max(), abs(data[:, :8]).max())
        require(err < 1e-11, "uniform layer Fresnel check")
        errors[f"fresnel_n{n}"] = float(err)
    # A translation preserves every power, a transpose interchanges x and y.
    r = response(cells[0], 5)
    moved = response(np.roll(cells[0], (2, -3), axis=(0, 1)), 5)
    swapped = response(cells[0].T, 5)
    ids = [ORDERS.index((j, i)) for i, j in ORDERS] + [8]
    errors["translation"] = float(np.max(abs(moved[:, :9] - r[:, :9])))
    errors["reflection_xy"] = float(np.max(abs(swapped[::-1, ids] - r[:, :9])))
    require(max(errors.values()) < 1e-10, "symmetry")
    # Compare with the package's ordinary real-space grid input.
    for s in [8, 32]:
        b = response(cells[0], 5, check=s)
        errors[f"raster_{12*s}"] = float(np.max(abs(b[:, :9] - r[:, :9])))
    require(errors["raster_384"] < errors["raster_96"]/10 < 1e-5, "raster refinement")
    # Check both sources and the two closest toggles in the scalar model.
    for h in [3, 5, 7]:
        diffs = []
        for label in [0, 109, 15, 21]:
            v = response(cells[label], h)
            w = transfer(cells[label], h)
            diffs.append(float(abs(v[:, :9] - w).max()))
        errors[f"transfer_h{h}"] = max(diffs)
        require(max(diffs) < 1e-10, "two implementations")
    return errors


if __name__ == "__main__":
    import json
    print(json.dumps(controls(), indent=2))
