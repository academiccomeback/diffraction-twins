"""Incident flux through the nominal 3.6 um square at the patterned surface.

The beam is normalized over the whole transverse plane. Integrate the
incident E x H* over the nominal panel rectangle by keeping all cross
terms of its coherent plane waves. This calculation excludes the bare
reflection and diffraction. It needs no OpenCL context or saved fields.
"""
from dataclasses import replace
import json
import math
from pathlib import Path
import sys

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_fdtd.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_beam import angular, exposures
from wafer_runs import bank


def rectangle(t, p, axis):
    """Fraction of the incident beam flux crossing the nominal square.

    Use the trigonometric interpolation of the Yee angular spectrum at
    z = 0. The two adjacent magnetic half planes are averaged to the
    electric plane, and normal incidence sets the reference flux.
    """
    period = t.samples*(t.steps_per_sample or
                        int(np.ceil(t.wavelength/(t.dx*t.samples*t.cfl))))
    q, weights = angular(t, p, period, axis)[:2]
    width = 12*t.panel*t.pitch
    k = 2*np.pi/t.wavelength
    kd = 2*np.sin(np.pi/period)*period/t.wavelength
    ux, uy = np.meshgrid(2*np.sin(k*t.dx*q/2)/(kd*t.dx),
                         2*np.sin(k*t.dx*q/2)/(kd*t.dx))
    c = np.sqrt(1-ux*ux-uy*uy)
    ca = np.sqrt((1-(kd*t.dx*c/2)**2)/(1-(kd*t.dx/2)**2))

    # For E_t = xhat, Ez = -ux/c and H_y = c+ux^2/c for each incoming
    # wave. With E_t = yhat the corresponding component is -H_x.
    h = ca*(c+(ux if axis == 0 else uy)**2/c)
    dx, dy = p.shift
    e = weights*np.exp(-1j*k*(dx*q[None, :]+dy*q[:, None]))
    if getattr(p, "defocus", 0.):
        phase=2*np.arcsin(kd*t.dx*c/2)
        e*=np.exp(1j*(phase-2*np.arcsin(kd*t.dx/2))*p.defocus/t.dx)
    # For each spatial coordinate the exact normalized integral over
    # [-width/2, width/2] of the phase difference is sinc(width*dq/lambda).
    # The area cancels against the full beam's incident power in these units.
    kernel = np.sinc((q[:, None]-q[None, :])*width/t.wavelength)
    flux = np.sum(np.conj(e*h)*(kernel @ e @ kernel.T)).real
    require(0 < flux <= 1., "incoming beam over rectangle")
    return float(flux)


def panel_fraction(profile="beam", dx=10.):
    """Average incident fraction for two equally weighted input polarizations.

    For a target of N photons through this area use N / panel_fraction(...)
    incident photons over the entire beam in expectation.
    """
    t = replace(dict(bank())["cleanA"], dx=dx)
    p = dict(exposures())[profile]
    require(p.waist > 0., "focused profile")
    return .5*(rectangle(t, p, 0)+rectangle(t, p, 1))


def controls():
    results = {}
    for dx in (10., 20/3):
        t = replace(dict(bank())["cleanA"], dx=dx)
        for profile in ("beam", "move"):
            p = dict(exposures())[profile]
            values = np.array([rectangle(t, p, axis) for axis in (0, 1)])
            fine = [rectangle(t, replace(p, nodes=2*p.nodes), axis) for axis in (0, 1)]
            error = float(np.max(abs(values-fine)))
            require(error < 1e-9, "rectangular flux quadrature")
            # Scalar paraxial comparison only. A full Gaussian has intensity
            # proportional to exp(-2r^2/w^2) and infinite angular support.
            half = 6*t.pitch*t.panel
            b = math.sqrt(2)/p.waist
            estimate = math.prod(.5*(math.erf(b*(half-s))+math.erf(b*(half+s)))
                                 for s in p.shift)
            require(abs(values.mean()-estimate) < 1e-4, "scalar Gaussian limit")
            results[f"{profile}_{dx:.5f}"] = dict(
                incident_fraction=float(values.mean()), polarizations=values.tolist(),
                max_change=error, scalar_estimate=estimate)
    return results


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2, allow_nan=False))
