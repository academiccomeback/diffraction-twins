"""Recheck all archived continuum certificates with standard Python integers.

No floating-point linear algebra, NumPy, quadrature or external programs are
used. A binary trial field stores all the nodal values, including boundaries.
See the paper for the determinant identity and complementary Dirichlet principle.
"""
from array import array
from csv import DictReader
from fractions import Fraction
from pathlib import Path
import json, sys, zipfile

from masks import EXAMPLES, require, repeated

OUT=Path(__file__).resolve().parents[1]/"results"
DESIGNS={k:EXAMPLES[k] for k in ("strip","plane","repeater")}
DESIGNS["long"]=repeated(3,10)
MAX_MESH={"strip":64,"plane":64,"repeater":32,"long":16}


def rational_energy(data,dim,mask,m,den,dual,Q):
    w,h,d=dim
    s=w*m+1
    rows=h*m+1
    values=array("Q")
    require(values.itemsize==8 and len(data)==s*rows*8,"field dimensions")
    values.frombytes(data)
    if sys.byteorder!="little":
        values.byteswap()
    if dual:
        require(all(values[x]==0 and values[x+(rows-1)*s]==Q for x in range(s)),"y electrodes")
    else:
        require(all(values[y*s]==0 and values[y*s+s-1]==Q for y in range(rows)),"x electrodes")
    numerator=0
    for j in range(h*m):
        for i in range(w*m):
            filled=mask[(j//m)*w+i//m]=="#"
            weight=den if filled!=dual else 1
            p=j*s+i
            a,b=values[p],values[p+1]
            c,e=values[p+s],values[p+s+1]
            numerator+=weight*((a-b)**2+(a-c)**2+(b-e)**2+(c-e)**2)
    return Fraction(numerator,2*Q**2*(1 if dual else den))


def main():
    with (OUT/"enclosures.csv").open(encoding="ascii") as stream:
        bounds={(r["design"],int(r["epsilon_den"]),int(r["mesh"])):r for r in DictReader(stream)}
    with zipfile.ZipFile(OUT/"trial_fields.zip") as archive:
        catalog=json.loads(archive.read("manifest.json"))
        Q=catalog["Q"]
        require(Q==2**32 and len(catalog["fields"])==32,"manifest")
        for key,(dim,a,b) in DESIGNS.items():
            m=MAX_MESH[key]
            for den in (1000,1000000):
                fields=[]
                for tag,mask in (("A",a),("B",b)):
                    for dual in (False,True):
                        stem=f"{key}_{den}_{tag}_{'dual' if dual else 'primal'}"
                        item=catalog["fields"][stem]
                        require(item["mesh"]==m and item["rows"]==m*dim[1]+1
                                and item["cols"]==m*dim[0]+1,"wrong field geometry")
                        E=rational_energy(archive.read(stem+".bin"),dim,mask,m,den,dual,Q)
                        require(E==Fraction(int(item["numerator"]),int(item["denominator"])),"energy")
                        fields.append(E)
                uA,vA,uB,vB=fields
                lo=1/(vA*uB)
                hi=uA*vB
                row=bounds[key,den,m]
                require(uA*vA>=1 and uB*vB>=1 and hi>=lo>0,"weak duality")
                require(Fraction(row["lower_exact"])==lo and Fraction(row["upper_exact"])==hi,"bounds")
                # Display outward-rounded values in thousandths.
                print(f"{key:10} 1/{den:7} mesh {m:2}   {int(lo*1000)} <= 1000*ratio <= {-(-1000*hi//1)}")
    print("Verified 32 rational trial fields and eight continuum enclosures.")


if __name__=="__main__":
    main()
