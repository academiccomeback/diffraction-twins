"""Estimate the on-axis charge if the central field stop were omitted.

Use the retained focused, aligned hole4 maps. The incident beam and bare
stack reflection are coherent with the scattering from the relief. Only
the two illumination polarizations are averaged as independent intensities.
A central red photosite is assumed, with the nominal subframe budget and
no background, dark charge, clipping or read noise in this diagnostic.
"""
import argparse
import json
from pathlib import Path
import sys

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_fdtd.py").is_file())
sys.path.insert(0, str(ROOT / "src"))
from masks import require
from wafer_beam import Exposure, transfer
from wafer_camera import FRAME, THROUGHPUT
from wafer_design import ANGLE
from wafer_fdtd import edge_fill, ports
from wafer_pixels import FULL_WELL, QE, moments, verify
from wafer_runs import bank, parameters, pupil


def central_pixel(t, p, period, m, axis, order):
    """Return bare, isolated scattered, and coherent total power fractions.

    For direction cosines q the field expansion uses d²q. The bare reflected
    spectrum is referenced to the beam center. ports() instead uses the
    patterned area's origin and a spatial transform divided by that area.
    Convert the bare term to the same normalization before adding fields.
    """
    width = t.pitch*12*t.panel
    k = 2*np.pi/t.wavelength
    norm = (width/t.wavelength)**2

    def gaussian(q):
        return np.exp(-(.5*k*p.waist)**2*(q*q).sum(axis=1))

    # Normalize by the integral of full vector incident flux. The z component
    # adds (u_axis/c)^2 to the squared norm of the unit transverse field.
    nodes, weights = pupil(np.zeros((1, 2)), 64, p.truncation)
    x, y, c, _, _, _, flux = transfer(t, period, *nodes.T)
    vector = 1 + ((x if axis == 0 else y)/c)**2
    scale = np.sqrt(norm / np.sum(weights*flux*vector*gaussian(nodes)**2))

    # Even-order quadrature avoids the removable basis singularity at q=0.
    require(order % 2 == 0 and .5*ANGLE < p.truncation, "on-axis quadrature")
    q, weights = pupil(np.zeros((1, 2)), order, .5*ANGLE)
    x, y, c, _, rs, rp, _ = transfer(t, period, *q.T)
    radial = np.hypot(x, y)
    s = (-y if axis == 0 else x)/radial
    r = (x if axis == 0 else y)/radial
    origin = np.asarray(p.shift) + .5*width
    incident = scale*gaussian(q)*np.exp(-1j*k*(q @ origin))/norm
    bs, bp = s*rs*incident, r*rp*incident/c
    us, up, flux = ports(m, t, axis, q)

    def power(te, tm):
        return norm*np.sum(weights*flux*(abs(te)**2+abs(tm)**2))

    return np.array([power(bs, bp), power(us, up), power(bs+us, bp+up)])


def controls(folder):
    stem = "beam_hole4_10.00000"
    t = dict(bank())["hole4"]
    p = Exposure()
    record = json.loads((folder/(stem+".json")).read_text(encoding="utf8"))
    require(record["parameters"] == parameters(t) and
            record["exposure"] == json.loads(json.dumps(vars(p))), "focused sample identity")
    period = record["simulation"]["period"]
    width = t.grid(t.pitch)
    fill = edge_fill(np.kron(t.pixels(), np.ones((width, width), bool)))[..., :3]
    values = []
    errors = []
    for axis in (0, 1):
        with np.load(folder/f"{stem}_{axis}.npz", allow_pickle=False) as data:
            m = moments(data["total"], t, fill)
        verify(m, t, record["outputs"][axis][-1]["counts"])
        coarse = central_pixel(t, p, period, m, axis, 4)
        fine = central_pixel(t, p, period, m, axis, 8)
        errors.append(float(np.max(abs(fine-coarse))))
        values.append(fine)
        del m
    means = np.mean(values, axis=0)
    charge = means*FRAME*THROUGHPUT*QE
    require(max(errors) < 1e-12, "central pixel quadrature")
    require(charge[2] > FULL_WELL, "unblocked central mean above saturation capacity")
    return dict(sample=stem, photons_per_frame=FRAME, full_well=FULL_WELL,
                bare_fraction=float(means[0]), coherent_fraction=float(means[2]),
                bare_mean_electrons=float(charge[0]), coherent_mean_electrons=float(charge[2]),
                max_fraction_change=max(errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT/"build/focus",
                        help="Directory containing the beam_hole4 JSON and both complex maps")
    print(controls(parser.parse_args().input))
