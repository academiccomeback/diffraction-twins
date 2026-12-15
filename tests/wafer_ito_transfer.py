"""Independent low-cutoff test of the graded, absorbing ITO layer.

The comparison shares the prescribed footprint and truncated Fourier basis.
We compute rectangular-bin integrals by FFT, exponentiate the tangential
Maxwell equations through ITO, and analytically terminate each order against
the thick oxide. Finally we integrate electric dissipation through the ITO.
The absorption check uses no subtraction of reflected or transmitted powers.
"""
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import expm

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_conductor.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_conductor import Model, solve
from wafer_contact import mask

WL = 632.8
D = 1200.
SI = 3.88163 + .01896923j
OXIDE = 1.46
ORDERS = [(1,0), (0,1), (1,1), (1,-1), (-1,0), (0,-1), (-1,-1), (-1,1), (0,0)]


def optical_indices(model):
    """Independently interpolate the two tabulated rows of the wafer data."""
    b = (WL-631.36737)/(632.96338-631.36737)
    top = (1-b)*(1.84054+.01204j) + b*(1.83934+.01214j)
    bottom = (1-b)*(1.65329+.02688j) + b*(1.65097+.02712j)
    t = np.arange(.5, model.layers, 1.) / model.layers
    if model.profile == "n":
        return top + t*(bottom-top)
    require(model.profile == "eps", "known optical depth profile")
    return np.sqrt(top**2+t*(bottom**2-top**2))


def coefficients(samples, h):
    """Exact rectangle integrals for each last-axis bin, then an FFT."""
    modes = np.arange(-2*h, 2*h+1)
    # The first 1 nm bin has its center 49.5 nm left of the origin.
    shift = np.sinc(modes/D)*np.exp(2j*np.pi*49.5*modes/D)/D
    return np.fft.fft(samples, axis=-1)[..., modes % 1200]*shift


def integrals(image, orders, h, inverse):
    # picture coordinates are (row = y, col = x)
    first = coefficients(image, h)
    f = coefficients(first.T, h)
    ix, iy = orders.T
    ax = ix[:, None] - ix + 2*h
    ay = iy[:, None] - iy + 2*h
    shape = f[ax, ay]
    eye = np.eye(len(orders))

    def normal(axis, other_difference, lines):
        # Independently invert all 1,200 strips, including duplicates.
        k = np.arange(2*h+1)
        B = lines[:, k[:, None]-k+2*h]
        def component(n):
            local = np.linalg.inv(np.eye(2*h+1)+(1/n**2-1)*B)
            table = coefficients(local.transpose(1, 2, 0), h)
            return table[axis[:, None]+h, axis+h, other_difference]
        return component

    if inverse:
        cx = normal(ix, ay, first)
        cy = normal(iy, ax, coefficients(image.T, h))

    def material(n):
        cz = eye+(n**2-1)*shape
        return (cx(n), cy(n), cz) if inverse else (cz, cz, cz)
    return material


def termination(orders, thickness):
    """Tangential admittance for propagation toward positive z.

    The magnetic coordinates are (Hy, -Hx). Work with the two scalar
    polarizations of each order separately to avoid growing exponentials
    from evanescent components inside the thick oxide.
    """
    x, y = orders.T*WL/D
    q2 = x*x + y*y
    den = np.where(q2 > 0, q2, 1.)
    xx = np.where(q2 > 0, x*x/den, 1.)
    xy = x*y/den
    def matrix(s, p):
        return np.block([[np.diag(s+(p-s)*xx), np.diag((p-s)*xy)],
                         [np.diag((p-s)*xy), np.diag(p+(s-p)*xx)]])

    def pair(n):
        z = np.sqrt(n*n-q2+0j)
        return np.array([z, n*n/z])

    layer, sub = pair(OXIDE), pair(SI)
    r = (layer-sub)/(layer+sub)
    phase = np.exp(2j*np.pi*thickness*layer[0]/WL)
    bounce = r*phase**2
    front = layer*(1-bounce)/(1+bounce)
    exit_factor = (1+r)*phase/(1+bounce)
    return matrix(*pair(1.)), matrix(*front), matrix(*exit_factor), matrix(*sub)


def transfer(image, model, h, rule, quadrature=8):
    """First-order transfer in tangential E and H with exp(-i omega t)."""
    labels = [(i, j) for i in range(-h, h+1) for j in range(-h, h+1)]
    orders = np.array(labels)
    N = len(orders)
    qx, qy = map(np.diag, orders.T*WL/D)
    q = np.vstack([qx, qy])
    transverse = np.vstack([-qy, qx])
    zero = np.zeros((N, N))
    z2 = np.zeros((2*N, 2*N))
    step = 2j*np.pi*model.height/(WL*model.layers)
    cells = integrals(image, orders, h, rule == "inverse")
    stack = np.eye(4*N)
    stages = []
    for index in optical_indices(model):
        ex, ey, ez = cells(index)
        et = np.block([[ex, zero], [zero, ey]])
        longitudinal = -np.linalg.solve(ez, q.T)
        a = np.eye(2*N)+q @ longitudinal
        b = et-transverse @ transverse.T
        generator = step*np.block([[z2, a], [b, z2]])
        p = expm(generator)
        stack = p @ stack
        stages.append((ex, ey, ez, longitudinal, generator, p))

    air, bottom, exit_factor, substrate = termination(orders, model.oxide)
    residual = stack[2*N:] - bottom @ stack[:2*N]
    a, b = residual[:, :2*N], residual[:, 2*N:] @ air
    incident = np.zeros((2*N, 2))
    incident[labels.index((0, 0)), 0] = 1.
    incident[labels.index((0, 0))+N, 1] = 1.
    reflected = np.linalg.solve(a-b, -(a+b) @ incident)
    face = np.vstack([incident+reflected, air @ (incident-reflected)])
    transmitted = exit_factor @ (stack[:2*N] @ face)

    def power(e, y):
        terms = (np.conj(e)*(y @ e)).real
        return terms[:N]+terms[N:]
    r = power(reflected, air)
    t = power(transmitted, substrate)
    selected = [labels.index(pair) for pair in ORDERS]

    # For complex anisotropic finite matrices, use the dissipative
    # Hermitian part through Im(E* D), not elementwise imaginary entries.
    result = np.zeros(2)
    nodes, weights = np.polynomial.legendre.leggauss(quadrature)
    for ex, ey, ez, longitudinal, generator, p in stages:
        if h>=4:
            # Evaluate exp(xG) on two columns by a common Taylor expansion.
            # Match the action of the independently exponentiated full layer
            # at x = 1 before accepting any quadrature values.
            term=face
            terms=[term]
            for k in range(1,91):
                term=(generator@term)/k
                terms.append(term)
                if k>=12 and np.max(abs(term))<1.e-20:break
            require(np.max(abs(term))<1.e-20 and
                    np.max(abs(sum(terms)-p@face))<1.e-11,"layer exponential action")
        for s, w in zip(nodes, weights):
            tau=.5*(s+1)
            if h>=4:
                state=sum((tau**j)*v for j,v in enumerate(terms))
            else:
                state = expm(tau*generator) @ face
            components = (state[:N], state[N:2*N], longitudinal @ state[2*N:])
            for e, eps in zip(components, (ex, ey, ez)):
                local = (np.conj(e)*(eps @ e)).sum(axis=0).imag
                require(local.min() > -1e-10, "passive finite coefficients")
                result += .5*w*step.imag*local
        face = p @ face
    return np.vstack([r[selected], r.sum(0), t.sum(0), result]).T


def controls():
    h = 2
    errors = []
    for label, cfg in [("A", Model()), ("B", Model()), ("B", Model(form="plus")),
                       ("A", Model(form="rough", profile="eps", layers=5)),
                       ("B", Model(form="rough", layers=1))]:
        image = mask(label, cfg.form)
        for rule in ("direct", "inverse"):
            other = transfer(image, cfg, h, rule)
            production = solve(image, cfg, h, rule)
            diff = abs(other-production)
            errors.append((diff[:, :9].max(), diff[:, 9].max(), diff[:, 10].max(),
                           diff[:, 11].max(), abs(other[:, 9:].sum(1)-1.).max()))
    maxima = np.max(errors, axis=0)
    require(max(maxima) < 1.e-11, "multilayer ITO cross-check")
    return dict(cases=len(errors), cutoff=h, order=float(maxima[0]),
                reflected=float(maxima[1]), entered=float(maxima[2]),
                absorption=float(maxima[3]), energy=float(maxima[4]))


if __name__ == "__main__":
    print(controls())
