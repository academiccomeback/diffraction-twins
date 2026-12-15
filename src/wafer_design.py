"""Select two more detector windows from a thin-screen surrogate.

This design step takes no Maxwell outputs or recorded camera counts. The
question is conditional: the local missing square (2,2) of A is known, and
only its copy in the 3 by 3 panel is unknown. Other tasks may favor entirely
different locations. Distances have arbitrary common units.
"""
import argparse
import numpy as np
from masks import require
from wafer_runs import BASE, NA, SENSORS

ANGLE=BASE.wavelength/(BASE.pitch*12*120)
CENTERS=np.rint(SENSORS*BASE.wavelength/BASE.pitch/(2*ANGLE))*2
X,Y=np.meshgrid(2*np.arange(-2,3),2*np.arange(-2,3))
RED=np.stack([X,Y],axis=-1).reshape(25,2)
MARGIN=4.5
DIRECT=.26
# Frozen choice from order 3, before projection from the Maxwell maps.
EXTRA=np.array([[0,156],[84,60]])


def allowed(x,y,stop=DIRECT):
    return (np.hypot(abs(x)+MARGIN,abs(y)+MARGIN)*ANGLE<NA
            and (max(abs(x),abs(y))-MARGIN)*ANGLE>stop)


def candidates(stop=DIRECT):
    # Keep one representative from each pair of antipodes. A real
    # thin screen gives identical readings in the two directions.
    return np.array([(x,y) for x in range(0,181,12) for y in range(-180,181,12)
                     if (x>0 or y>0) and allowed(x,y,stop)
                     and not np.any(np.all(CENTERS[:4]==(x,y),axis=1))])


def features(coords,order=3):
    """Thin square Fourier amplitudes integrated over physical red pixels.

    Only relative intensities enter the design criterion. All pixels have
    the same area. The surrogate weights intensities equally per unit area
    in the sensor plane without obliquity or a polarization model.
    """
    seeds=BASE.pixels()
    iy,ix=np.where(seeds)
    require(seeds[1+2,3+2] and len(ix)==27,"local removal site")
    u,w=np.polynomial.legendre.leggauss(order)
    grid=np.stack(np.meshgrid(u,u),axis=-1).reshape(-1,2)
    weights=.25*np.outer(w,w).ravel()
    pts=(coords[:,None,None,:]+RED[None,:,None,:]+.5*grid[None,None,:,:])
    x,y=(pts.reshape(-1,2)/1440).T
    # Separate one motif, nine translations, and a single deleted square.
    motif=np.zeros_like(x,dtype=complex)
    for i,j in zip(ix,iy):
        motif+=np.exp(-2j*np.pi*(i*x+j*y))
    copy=np.array([np.exp(-2j*np.pi*12*((k%3)*x+(k//3)*y)) for k in range(9)])
    panel=motif*copy.sum(axis=0)
    edit=np.exp(-2j*np.pi*(5*x+3*y))
    pixel=np.sinc(x)*np.sinc(y)
    power=abs((panel[None,:]-copy*edit[None,:])*pixel)**2
    values=(power.reshape(9,len(coords),25,-1)@weights).sum(axis=-1)
    return values.T


def separation(values):
    root=np.sqrt(values)
    i,j=np.triu_indices(9,1)
    return (root[:,i]-root[:,j])**2


def choose(order=3,stop=DIRECT):
    trial=candidates(stop)
    require(all(allowed(x,y,stop) for x,y in CENTERS[:6]),"all original patches valid")
    all_windows=np.vstack([CENTERS[:6],trial])
    d=separation(features(all_windows,order))
    original=d[:6].sum(axis=0)
    fixed=d[:4].sum(axis=0)
    # Distinct centers are at least 12 pixels apart along at least one axis.
    i,j=np.triu_indices(len(trial),1)
    distances=fixed+d[6+i]+d[6+j]
    worst=distances.min(axis=1)
    # First pair in lexicographic order among numerical ties.
    inc=np.flatnonzero(worst>=worst.max()*(1-1e-12))[0]
    picked=trial[[i[inc],j[inc]]]
    result=dict(candidates=len(trial),pairs=len(worst),selected=picked.tolist(),
                standard=float(original.min()),chosen=float(worst[inc]),
                minimum_fixed=float(fixed.min()))
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--order",type=int,default=3)
    ap.add_argument("--stop",type=float,default=DIRECT)
    a=ap.parse_args()
    print(choose(a.order,a.stop))
