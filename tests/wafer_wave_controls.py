"""Independent low-order control for both wafer Fourier factorizations.

For a single uniform-height relief, propagate the tangential Maxwell
fields by a matrix exponential. Explicit rectangular integrals and strip
inversions build the constitutive matrices. A 2 nm tiling represents a
square dilation or erosion of 2 nm exactly. This shares a truncated
basis with the grcwa calculation and tests implementation agreement,
not convergence in the number of harmonics.
"""
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import expm
from scipy.ndimage import maximum_filter, minimum_filter

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_rcwa.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_rcwa import (ORDERS, OXIDE, PERIOD, SILICON, WAVELENGTH, Setup,
                        coupons, run)


def constitutive(mask, h, g, cfg, inverse):
    """Explicit integration over rectangles in (x, y) storage order."""
    b = cfg.bias
    require(b in (-2., 0., 2.) and cfg.slices == 1 and cfg.taper == 0., "reference domain")
    if b:
        mask = np.repeat(np.repeat(mask, 50, axis=0), 50, axis=1)
        operation = maximum_filter if b > 0 else minimum_filter
        mask = operation(mask, 3, mode="constant")
    n = len(mask)
    loc = (np.arange(n)+.5)/n - .5/12
    orders = np.arange(-2*h, 2*h+1)[:, None]
    basis = np.exp(-2j*np.pi*orders*loc)*np.sinc(orders/n)/n
    dx, dy = (g[:, None, :]-g[None, :, :]+2*h).transpose(2, 0, 1)
    contrast = cfg.ridge**2
    scalar = np.eye(len(g)) + (contrast-1)*(basis @ mask @ basis.T)[dx, dy]
    iz = np.linalg.inv(scalar)
    if not inverse:
        return scalar, scalar, iz

    def normal(indices, other, cells):
        # Within each strip, invert the 1/epsilon convolution in its normal
        # coordinate. Sum those matrices over the tangential coordinate.
        harmonic = np.arange(2*h+1)
        diff = harmonic[:, None]-harmonic[None, :]+2*h
        coeff = (1./contrast-1)*(basis @ cells)
        result = np.zeros_like(scalar)
        for j in range(n):
            d = np.linalg.inv(np.eye(2*h+1)+coeff[diff, j])
            result += d[indices[:, None]+h, indices+h]*basis[other, j]
        return result

    return normal(g[:, 0], dy, mask), normal(g[:, 1], dx, mask.T), iz


def transfer(mask, h, cfg, inverse):
    """Propagate (Ex, Ey, Hx, Hy), positive z downward, exp(-i omega t)."""
    orders = [(i, j) for i in range(-h, h+1) for j in range(-h, h+1)]
    g = np.array(orders)
    n = len(g)
    eye = np.eye(n)
    theta, phi = np.deg2rad([cfg.theta, cfg.phi])
    q = g*WAVELENGTH/PERIOD + np.sin(theta)*np.array([np.cos(phi), np.sin(phi)])
    u, v = q.T
    x, y = np.diag(u), np.diag(v)

    def layer(depth, ex, ey, iz):
        a = np.block([[x@iz@y, eye-x@iz@x], [y@iz@y-eye, -y@iz@x]])
        b = np.block([[-x@y, x@x-ey], [ex-y@y, y@x]])
        zero = np.zeros_like(a)
        return expm((2j*np.pi*depth/WAVELENGTH)*np.block([[zero, a], [b, zero]]))

    stack = layer(cfg.height, *constitutive(mask, h, g, cfg, inverse))
    if cfg.oxide:
        e = OXIDE**2*eye
        stack = layer(cfg.oxide, e, e, eye/OXIDE**2) @ stack

    def admittance(index):
        w = np.sqrt(index**2-u*u-v*v+0j)
        return np.block([[np.diag(-u*v/w), -np.diag(w+v*v/w)],
                         [np.diag(w+u*u/w), np.diag(u*v/w)]])

    front = admittance(1.)
    residual = stack[2*n:]-admittance(SILICON) @ stack[:2*n]
    left, right = residual[:, :2*n], residual[:, 2*n:] @ front
    inc = np.zeros((2*n, 2))
    spec = orders.index((0, 0))
    inc[spec, :] = [np.cos(theta)*np.cos(phi), -np.sin(phi)]
    inc[spec+n, :] = [np.cos(theta)*np.sin(phi), np.cos(phi)]
    e = np.linalg.solve(left-right, -(left+right) @ inc)
    mag = -front @ e
    r = (e[n:]*mag[:n].conj()-e[:n]*mag[n:].conj()).real/np.cos(theta)
    return r[[orders.index(o) for o in ORDERS+[(0, 0)]]].T


def controls():
    errors = {}
    samples = coupons()
    for inverse in (False, True):
        for tag in (0, 109):
            for name, cfg in (("normal", Setup()), ("tilt", Setup(theta=2., phi=135.)),
                              ("dilate", Setup(bias=2.)), ("erode", Setup(bias=-2.))):
                output = run(samples[tag], 3, cfg, inverse)[:, :9]
                reference = transfer(samples[tag], 3, cfg, inverse)
                key = ("inverse" if inverse else "ordinary")+f"_{tag}_{name}"
                errors[key] = float(np.max(abs(output-reference)))
                require(errors[key] < 1e-11, "wafer transfer check "+key)
    return errors


if __name__ == "__main__":
    print(controls())
