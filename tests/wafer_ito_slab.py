"""Continuum benchmark for the ITO finite-volume solver with top contacts.

The film occupies 0 < x < L and 0 < z < d, with z measured downward.
Both top contacts span the whole transverse width b. The imposed metal
potential U is 1 V for 0 < x < a and zero for a < x < L. The metals do
not touch electrically. This is a prescribed step in the Robin data.
All other faces are insulating. The solution is independent of y, so we
use a 1 nm reference width. Resistance varies inversely with this width.
Positive specific contact resistance is essential for this geometry.

Reference derivation
--------------------
For m >= 1 set k = m*pi/L. A potential mode v(z) cos(kx) obeys
    (sigma v')' - sigma k^2 v = 0,     v'(d) = 0.
Define Y = -sigma(0) v'(0)/v(0). The incoming current density mode is
    j_m = Y U_m / (1 + rho_c Y),        U_m = 2 sin(ka)/(k L).
The constant mode carries no current. Integrating over the left pad
gives the total current I. Integrating rho_c j^2 over both contacts
gives the contact power P. With W = sin(ka)^2/k^2 and f = 1/(1+rho_c Y),
    I = 2 b/(L rho_c) sum W (1-f),
    P = 2 b/(L rho_c) sum W (1-f)^2.
At unit applied voltage the total power has the numerical value I.
By Parseval for U, sum W = a(L-a)/2. Extract this common term exactly,
leaving terms of order m^(-3) or smaller for numerical summation.

For uniform conductivity Y = sigma k tanh(kd). For a linear resistivity
grade g > 0 set t = d(1+g)/g - z. Then sigma is proportional to 1/t and
the equation becomes v_tt - v_t/t - k^2 v = 0. Substituting v=t w(kt)
gives the modified Bessel equation of order 1. A solution is
    v = t [I_1(kt) + C K_1(kt)],       C = I_0(kd/g)/K_0(kd/g).
Its t derivative is kt [I_0(kt) - C K_0(kt)], zero at the bottom.
The formulas below use exponentially scaled functions for stability.

Sources
-------
The separation of variables and summation above are derived for this
benchmark. Modified Bessel equation and identities follow NIST DLMF,
https://dlmf.nist.gov/10.25 and https://dlmf.nist.gov/10.29 .
SciPy special functions i0e, i1e, k0e, k1e wrap Cephes routines,
https://docs.scipy.org/doc/scipy/reference/special.html .
The tested graph uses the SciPy sparse direct solver with SuperLU.
Thickness and effective four-wire resistivity use Minenkov et al.,
Table 1, https://doi.org/10.1021/acsami.3c17923 . A grade of 0.5 is a
model inspired by the reported ellipsometric grade. The largest contact
resistivity uses the scale reported by Alam et al. for a different
ITO/Ag interface, https://doi.org/10.1016/j.tsf.2024.140398 .
The other two contact values and all lateral dimensions are test inputs.
"""
import json
from pathlib import Path
import sys

import numpy as np
from scipy.special import i0e, i1e, k0e, k1e

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_volume.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_volume import grid, solve

# Lateral length, width of the first pad, transverse width, depth in nm.
LENGTH, SPLIT, WIDTH, DEPTH = 192, 64, 1, 88
RHO = 2.3e-6  # ohm m
CASES = {
    "sharp": RHO*5e-9,                  # series equivalent of 5 nm of uniform film
    "transfer100": RHO/88e-9*(100e-9)**2,
    "resistive": 3.e-7,                 # 3 milliohm cm^2 in ohm m^2
}


def admittance(k, d, grade):
    """Incoming current density per top-surface potential, in S/m^2."""
    if grade == 0.:
        return k*np.tanh(k*d)/RHO
    bottom = k*d/grade
    top = bottom+k*d
    ratio = np.exp(-2*k*d)*i0e(bottom)/k0e(bottom)
    # Normalize the continuous depth mean of conductivity to 1/RHO.
    sigma_top = grade/((1+grade)*RHO*np.log1p(grade))
    return sigma_top*k*(i0e(top)-ratio*k0e(top))/(i1e(top)+ratio*k1e(top))


def reference(grade, rho_c, terms):
    """Compute resistance in ohms and contact share of total power in SI."""
    require(grade >= 0 and rho_c > 0, "finite Robin data")
    length, a, b, d = np.array([LENGTH, SPLIT, WIDTH, DEPTH])*1e-9
    k = np.arange(1, terms+1)*np.pi/length
    f = 1./(1.+rho_c*admittance(k, d, grade))
    w = (np.sin(a*k)/k)**2
    total = .5*a*(length-a)
    current = 2*b/(length*rho_c)*(total-w @ f)
    loss = 2*b/(length*rho_c)*(total-w @ (f*(2-f)))
    return np.array([1./current, loss/current])


def controls():
    slab = np.ones((WIDTH, LENGTH), bool)
    pads = np.ones(slab.shape, np.int8)
    pads[:, SPLIT:] = -1
    results = {}
    for grade in (0., .5):
        for name, rc in CASES.items():
            coarse = reference(grade, rc, 65536)
            ref = reference(grade, rc, 262144)
            change = np.max(abs(coarse/ref-1))
            require(change < 1.e-7, "continuum series convergence")
            errors = []
            for dx in (8, 4, 2, 1):
                mesh = grid(slab, pads, dx)
                r = solve(*mesh, DEPTH//dx, DEPTH, grade, rc, method="direct")
                errors.append(np.array([r["ohms"], r["contacts"]])/ref-1.)
            errors = np.asarray(errors)
            require(np.all(np.diff(abs(errors), axis=0) < 0.), "refinement")
            limits = {"sharp": (.008, .04), "transfer100": (.00015, .00025),
                      "resistive": (2.e-10, 2.e-10)}
            require(np.all(abs(errors[-1]) < limits[name]), "fine-grid reference")
            key = ("graded_" if grade else "uniform_")+name
            results[key] = dict(ohms=float(ref[0]), contact_share=float(ref[1]),
                                max_relative_series_change=float(change),
                                spacing_nm=[8, 4, 2, 1],
                                resistance_relative_error=errors[:, 0].tolist(),
                                contact_share_relative_error=errors[:, 1].tolist())
    return results


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2, allow_nan=False))
