"""Image the angular distribution in the centered beam, central-hole example.

This is a plot before the central stop. It includes the coherent reflection
of the bare multilayer and the finite relief. Keep point samples distinct
from the small-area, high-order integrals used by the detector experiment.
Angles are transverse wavevector components divided by the air wavenumber.
"""
import argparse
from dataclasses import replace
import json
from pathlib import Path

import numpy as np
from masks import require
from wafer_beam import Exposure, angular, transfer
from wafer_fdtd import edge_fill,ports
from wafer_pixels import ANGLE, moments, verify, WINDOWS, RED
from wafer_runs import NA,bank,parameters,pupil

ROOT=Path(__file__).resolve().parents[1]
KEY="beam_hole4_10.00000"
RADIUS=182
SIZE=2*RADIUS+1
SAMPLES=2


def spectrum(m,t,ex,period,axis,q):
    """Return incident-normalized reflected power per unit dq_x dq_y."""
    n=12*t.panel*t.pitch
    k=2*np.pi/t.wavelength
    norm=(n/t.wavelength)**2
    # Convert quadrature weights to the Gaussian's continuous density.
    d,weights=angular(t,ex,period,axis)[:2]
    raw=np.exp(-(.5*k*ex.waist)**2*d**2)*np.polynomial.legendre.leggauss(ex.nodes)[1]*ex.truncation
    ratio=weights/np.outer(raw,raw)
    require(np.ptp(ratio)<1e-8,"angular normalization")
    amplitude=ratio.mean()/norm
    h,g,f=ports(m,t,axis,q)
    inside=np.max(np.abs(q),axis=1)<ex.truncation
    theta=q[inside]
    x,y,c,_,rs,rp,_=transfer(t,period,*theta.T)
    v=np.hypot(x,y)
    s=(-y if axis==0 else x)/v
    p=(x if axis==0 else y)/v
    # Coordinate origin for the polarization transform is the upper left.
    displacement=theta @ (.5*n+np.array(ex.shift))
    gaussian=np.exp(-(.5*k*ex.waist)**2*(theta**2).sum(1)-1j*k*displacement)
    h[inside]+=amplitude*gaussian*rs*s
    g[inside]+=amplitude*gaussian*rp*p/c
    return norm*f*(abs(h)**2+abs(g)**2)


def project(src,out):
    t=dict(bank())["hole4"]
    ex=Exposure()
    doc=json.loads((src/(KEY+".json")).read_text(encoding="utf8"))
    require(doc["parameters"]==parameters(t) and doc["exposure"]==json.loads(json.dumps(ex.__dict__)),
            "central-hole illustration")
    n=t.grid(t.pitch)
    f=edge_fill(np.kron(t.pixels(),np.ones((n,n),bool)))[...,:3]
    pol=doc["simulation"]["period"]
    # Four sample points per nominal pixel. The sub-pixel grid is even, so
    # the normal-incidence singularity in the s,p basis is never evaluated.
    pixels=np.arange(SIZE*SAMPLES)
    coords=(pixels+.5-len(pixels)*.5)*ANGLE/SAMPLES
    uv=np.stack(np.meshgrid(coords,coords),axis=-1)
    visible=np.linalg.norm(uv,axis=-1)<NA
    grid=np.zeros(visible.shape)
    patch,weights=pupil(np.zeros((1,2)),8,ANGLE/2)
    center=0.
    store=np.zeros((len(WINDOWS),25))
    for axis in (0,1):
        with np.load(src/f"{KEY}_{axis}.npz",allow_pickle=False) as z:
            m=moments(z['total'],t,f)
        verify(m,t,doc["outputs"][axis][-1]["counts"])
        # Limit the number of simultaneous phase factors on modest machines.
        for start in range(0,len(grid),100):
            sl=slice(start,start+100)
            grid[sl][visible[sl]]+=.5*spectrum(m,t,ex,pol,axis,uv[sl][visible[sl]])
        center+=.5*float(spectrum(m,t,ex,pol,axis,patch) @ weights)
        points=(WINDOWS[:,None]+RED).reshape(-1,2)*ANGLE
        q,w=pupil(points,3,ANGLE/2)
        store+=.5*(spectrum(m,t,ex,pol,axis,q).reshape(-1,9) @ w).reshape(store.shape)
        del m
    approx=grid.reshape(SIZE,SAMPLES,SIZE,SAMPLES).mean((1,3))*ANGLE**2
    require(abs(approx[RADIUS,RADIUS]/center-1)<.001,"central-pixel display")
    loc=(WINDOWS[:,None]+RED).astype(int)+RADIUS
    window=approx[loc[...,1],loc[...,0]]
    err=np.max(abs(window-store))
    require(err<3e-9,"integration for displayed patches")
    # Weighted sum over this pupil. Its rim and the illumination cutoff are
    # discretized only in the display. This is not the power balance test.
    visible_power=grid.sum()*(ANGLE/SAMPLES)**2
    require(0.<visible_power<1.,"collected power")
    out.mkdir(parents=True,exist_ok=True)
    grid.astype("<f4").tofile(out/"pupil.bin")
    print("unblocked center integral",center,"display",approx[RADIUS,RADIUS],
          "max display error on active sites",err,"pupil sum",visible_power)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input",type=Path,default=ROOT/"build/focus")
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    opt=ap.parse_args()
    project(opt.input,opt.output)
