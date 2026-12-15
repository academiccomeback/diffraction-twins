"""Independent small SI resistor circuits for sheet and top contacts."""
from pathlib import Path
import sys
import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p/"src/wafer_volume.py").is_file())
sys.path.insert(0,str(ROOT/"src"))
from wafer_volume import grid, solve
from wafer_contact import analyze
from masks import require

def fit(n, branches):
    # Fit all edge-voltage drops in SI units, weighted by sqrt(conductance).
    B = np.zeros((len(branches),n))
    c = np.zeros(len(branches))
    for j,(a,b,g,d,tag) in enumerate(branches):
        B[j,a] = np.sqrt(g)
        if b is None:
            c[j] = np.sqrt(g)*d
        else:
            B[j,b] = -np.sqrt(g)
    x = np.linalg.lstsq(B,c,rcond=None)[0]
    power = (B@x-c)**2
    parts = np.bincount([tag for _,_,_,_,tag in branches],weights=power,minlength=3)
    return x, 1/power.sum(), parts/power.sum()

def sheet(m,p):
    n=(m&(p==0)).sum()
    idx=np.full(m.shape,-1,int)
    idx[m&(p==0)]=np.arange(n)
    rows=[]
    for i,j in zip(*np.nonzero(m&(p==0))):
        for y,x in ((i,j+1),(i+1,j),(i,j-1),(i-1,j)):
            if y<0 or x<0 or y>=m.shape[0] or x>=m.shape[1] or not m[y,x]:continue
            if p[y,x]!=0:
                rows.append((idx[i,j],None,88e-9/2.3e-6,float(p[y,x]>0),0))
            elif idx[i,j]<idx[y,x]:
                rows.append((idx[i,j],idx[y,x],88e-9/2.3e-6,0.,0))
    u,R,_=fit(n,rows)
    ref,a=analyze(m,p,True)
    return max(abs(u-a[m&(p==0)])),abs(R/ref["ohms"]-1)

def independent(display,pads,h,grade,rho_c):
    dx,dy=np.diff(display['X'])*1e-9,np.diff(display['Y'])*1e-9
    h=np.array(h)*1e-9
    z=np.cumsum(h)-.5*h
    q=1+grade*(h.sum()-z)/h.sum()
    rho=2.3e-6*q*(h/q).sum()/h.sum()
    idx=display['cells']
    n=display['live'].sum()
    columns=n*len(h)
    edges=[]
    for j,i in zip(*np.nonzero(display["live"])):
        base=idx[j,i]
        for k in range(len(h)):
            a=base+n*k
            if i+1<len(dx) and idx[j,i+1]>=0:
                g=dy[j]*h[k]/(rho[k]*(dx[i]+dx[i+1])*.5)
                edges.append((a,idx[j,i+1]+n*k,g,0.,0))
            if j+1<len(dy) and idx[j+1,i]>=0:
                g=dx[i]*h[k]/(rho[k]*(dy[j]+dy[j+1])*.5)
                edges.append((a,idx[j+1,i]+n*k,g,0.,0))
            if k+1<len(h):
                g=dx[i]*dy[j]/(.5*(h[k]*rho[k]+h[k+1]*rho[k+1]))
                edges.append((a,a+n,g,0.,1))
        if pads[base]!=0:
            g=dx[i]*dy[j]/(.5*h[0]*rho[0])
            metal=float(pads[base]>0)
            if rho_c==0.:
                edges.append((base,None,g,metal,1))
            else:
                edges.append((base,columns,g,0.,1))
                edges.append((columns,None,dx[i]*dy[j]/rho_c,metal,2))
                columns+=1
    v,R,parts=fit(columns,edges)
    return v[:n*len(h)].reshape(len(h),n),R,parts

def controls():
    m=np.ones((11,23),bool)
    m[:4,7:10]=0
    m[5:,9:13]=0
    m[2:7,15:17]=0
    m[:2,-3:]=0
    p=np.zeros(m.shape,np.int8)
    p[1:4,1:3]=1
    p[7:10,2:4]=1
    p[3:8,19:22]=-1
    check=sheet(m,p)
    require(max(check)<1e-8,"independent sheet circuit")
    print("sheet absolute potential and relative resistance errors",check)
    errors=[]
    for grid_step in (3.5,6.):
        d={}
        mesh=grid(m,p,grid_step,display=d)
        for h in ([1.,2.,3.,4.],[.5,1.,2.,12.5,72.]):
            for grade,rc in ((0.,0.),(.5,0.),(.5,2.613636363636363e-13),(.5,3e-7)):
                reference,R,parts=independent(d,mesh[2],h,grade,rc)
                r=solve(*mesh,h,sum(h),grade,rc,method="direct",display=d)
                vals=np.array([r[key] for key in ('horizontal','vertical','contacts')])
                errors.append([abs(d['v']-reference).max(),abs(r["ohms"]/R-1),abs(parts-vals).max()])
    print(len(errors),"SI cases, max errors in V, relative R, absolute power shares",np.max(errors,axis=0))
    require(np.max(errors)<1e-8,"independent volume circuits")

if __name__=="__main__":
    controls()
