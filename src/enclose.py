"""Build rational finite-element certificates for the *continuum* problem.

The sparse solve only proposes admissible nodal voltages. Rounding them to a
fixed integer denominator gives a separately checkable trial field. Upper and
lower energies are evaluated exactly. See certify.py for a stdlib-only check.
"""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
from pathlib import Path
from fractions import Fraction
import csv, json, zipfile
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from masks import EXAMPLES, require, repeated

OUT = Path(__file__).resolve().parents[1]/"results"
Q=1<<32
DESIGNS={"strip":EXAMPLES["strip"],"plane":EXAMPLES["plane"],
         "repeater":EXAMPLES["repeater"],"long":repeated(3,10)}


def trial(material,den,dual):
    # Transpose the domain for the complementary direction. Conductivity
    # 1/k, divided by a harmless global constant in the solve, swaps phases.
    coef=(~material.T if dual else material)
    k=np.where(coef,1.,1./den)
    h,w=k.shape
    dx=np.pad(k,((0,1),(0,0)))+np.pad(k,((1,0),(0,0)))
    dy=np.pad(k,((0,0),(0,1)))+np.pad(k,((0,0),(1,0)))
    ids=np.arange((h+1)*(w+1),dtype=np.int32).reshape(h+1,w+1)
    i=np.r_[ids[:,:-1].ravel(),ids[:-1,:].ravel()]
    j=np.r_[ids[:,1:].ravel(),ids[1:,:].ravel()]
    c=np.r_[dx.ravel(),dy.ravel()]
    mat=coo_matrix((np.r_[c,c,-c,-c],(np.r_[i,j,i,j],np.r_[i,j,j,i])),
                   shape=(ids.size,ids.size)).tocsr()
    free=ids[:,1:-1].ravel()
    rhs=np.zeros(ids.shape)
    rhs[:,-2]=dx[:,-1]
    v=np.zeros(ids.shape)
    v[:,1:-1]=spsolve(mat[free,:][:,free],rhs.ravel()[free]).reshape(h+1,w-1)
    v[:,-1]=1
    z=np.rint(np.clip(v,0.,1.)*Q).astype(np.int64)
    if dual: z=z.T.copy()
    return z


def sumsq(d):
    """Sum exact squares without any 64-bit multiply or sum overflowing."""
    require(d.size<=50_000_000 and abs(d).max(initial=0)<=Q,"limb range")
    hi=d>>16
    lo=d&65535
    return (int(np.sum(hi*hi))<<32)+(int(np.sum(lo*hi))<<17)+int(np.sum(lo*lo))


def energy(z,material,den,dual):
    if dual:
        require((z[0,:]==0).all() and (z[-1,:]==Q).all(),"dual boundary")
    else:
        require((z[:,0]==0).all() and (z[:,-1]==Q).all(),"primal boundary")
    dx=z[:,1:]-z[:,:-1]
    dy=z[1:,:]-z[:-1,:]
    high=low=0
    for delta in (dx[1:,:],dx[:-1,:],dy[:,1:],dy[:,:-1]):
        high+=sumsq(delta[material])
        low+=sumsq(delta[~material])
    return (Fraction(high+den*low,2*Q*Q) if dual else Fraction(den*high+low,2*Q*Q*den))


def save_voltage(z):
    # Q itself is 2^32. Use unsigned 64-bit little endian integers.
    return np.ascontiguousarray(z,dtype="<u8").tobytes()


def main():
    records=[]
    catalog={"Q":Q,"format":"row-major little-endian uint64, including all boundary nodes","fields":{}}
    with zipfile.ZipFile(OUT/"trial_fields.zip","w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as zf:
        for name in ("repeater","strip","plane","long"):
            (w,h,d),a,b=DESIGNS[name]
            highest=dict(repeater=32,strip=64,plane=64,long=16)[name]
            for den in (1000,1000000):
                for m in (1,2,4,8,16,32,64):
                    if m>highest: continue
                    fields=[]
                    info=dict(design=name,epsilon_den=den,mesh=m)
                    for tag,txt in (("A",a),("B",b)):
                        base=np.array([x=="#" for x in txt]).reshape(h,w)
                        material=base.repeat(m,axis=0).repeat(m,axis=1)
                        for dual in (False,True):
                            voltage=trial(material,den,dual)
                            E=energy(voltage,material,den,dual)
                            fields.append(E)
                            if m==highest:
                                ident=f"{name}_{den}_{tag}_{'dual' if dual else 'primal'}"
                                zf.writestr(ident+".bin",save_voltage(voltage))
                                catalog["fields"][ident]=dict(name=name,den=den,label=tag,dual=dual,
                                      mesh=m,rows=h*m+1,cols=w*m+1,numerator=str(E.numerator),
                                      denominator=str(E.denominator))
                    pA,vA,pB,vB=fields
                    require(pA*vA>=1 and pB*vB>=1,"primal-dual contradiction")
                    lo=1/(vA*pB)
                    hi=pA*vB
                    require(hi>=lo>0,"ratio bounds")
                    info.update(low_A=float(1/vA),up_A=float(pA),low_B=float(1/vB),up_B=float(pB),
                                lower=float(lo),upper=float(hi),
                                lower_exact=str(lo),upper_exact=str(hi))
                    records.append(info)
                    print(name,den,m,float(lo),float(hi),flush=True)
        zf.writestr("manifest.json",json.dumps(catalog,indent=2))
    with (OUT/"enclosures.csv").open("w",encoding="ascii",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]),lineterminator="\n")
        w.writeheader(); w.writerows(records)


if __name__=="__main__":
    main()
