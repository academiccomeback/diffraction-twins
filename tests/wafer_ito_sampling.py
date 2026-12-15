"""Audit how sampling positions or an additional erosion affect a B bridge.

These alternatives are sensitivity probes of the thresholded drawing. They
do not alter the canonical 1 nm binary footprint. For each nominal field
sample interpolate the signed difference (blurred mask minus threshold)
to the same raster shifted by half a pixel along one or both axes.
Keep the terminals in the interiors of their original conducting squares.
"""
import csv
from pathlib import Path
import sys

import numpy as np
from scipy.ndimage import gaussian_filter, label, minimum_filter
from scipy.special import ndtr

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_contact.py").is_file())
sys.path.insert(0, str(ROOT/"src"))
from wafer_contact import mask, terminals, REGION, SEEDS
from masks import require

pads = terminals()[REGION]
left = np.where(pads==1)
right = np.where(pads==-1)
blurred = gaussian_filter(mask("B","ideal").astype(np.float32),8.,mode="constant")[REGION]
with (ROOT/"results/wafer/contacts.csv").open(encoding="ascii",newline="") as f:
    archive = {(int(r["seed"]),int(r["bias"])):r for r in csv.DictReader(f)}


def test(m, strict=True):
    tags, count = label(m)
    a, b = np.unique(tags[left]), np.unique(tags[right])
    if 0 in a or 0 in b:
        require(not strict, "pads still covered")
        return -1, count
    return int(np.intersect1d(a,b).size), count


def audit(seed):
    noise = np.random.default_rng(seed).standard_normal((1200,1200), dtype=np.float32)
    gaussian_filter(noise,40/np.sqrt(2),mode='wrap',output=noise)
    noise -= noise.mean(dtype='d')
    noise *= 2./noise.std(dtype='d')
    for bias in (-2,0,2):
        d = blurred-ndtr(-(bias+noise[REGION])/8.)
        m = d>=0
        n,c = test(m)
        row = archive[seed,bias]
        require(n==int(row["spanning_B"]) and c==int(row["parts_B"]) and
                m.sum()==int(row["area_B"]), "nominal B comparison")
        x = d+np.roll(d,-1,axis=1)
        y = d+np.roll(d,-1,axis=0)
        xy = x+np.roll(x,-1,axis=0)
        alternatives = [(t>=0) for t in (x,y,xy)]
        alternatives += [minimum_filter(m,1+2*i,mode="constant") for i in (1,)]
        yield [seed,bias,n,*[test(t,False)[0] for t in alternatives]]


def controls():
    out = np.array([record for seed in (1729,*SEEDS) for record in audit(seed)])
    for bias, count, eroded in [(-2,25,18),(0,54,51),(2,64,64)]:
        sel=out[(out[:,0]!=1729)&(out[:,1]==bias)]
        require(len(sel)==64 and sel[:,2:].min()>=0, "unchanged terminals")
        hit=sel[:,2:]>0
        require(np.array_equal(hit.sum(0),[count]*4+[eroded]), "sensitivity counts")
        require((hit[:,1:4]==hit[:,0,None]).all(), "offset samples")
        print("B at bias",bias,"nm, original/X/Y/XY/erode-1",hit.sum(0))

if __name__=="__main__":
    controls()
