"use strict";
/* 6 x 9 specimen. Unit gains, power divided by the common form factor.
   The experiment passes only the 187 real numbers to the inverse routine. */
const Recovery=(()=>{
  const nx=11,ny=17,n=nx*ny,half=(n+1)/2,sites=54,labels=52580;
  const index=i=>i%6+11*Math.floor(i/6),tau=2*Math.PI;
  const freq=Array.from({length:n},(_,j)=>[(j%nx-5)/nx,(Math.floor(j/nx)-8)/ny]);
  const waves=freq.map(([u,v])=>Float64Array.from({length:half},(_,h)=>{
    const dx=(h+5)%11-5,dy=(h-dx)/11;
    return Math.cos(tau*(u*dx+v*dy));
  }));
  function measure(values){
    return Float64Array.from(freq,([u,v])=>{
      let re=0,im=0;
      for(let i=0;i<sites;i++)if(values[i]){
        const phase=tau*(u*(i%6)+v*Math.floor(i/6));
        re+=Math.cos(phase);im+=Math.sin(phase);
      }
      return re*re+im*im;
    });
  }
  function correlation(reading){
    if(reading.length!==n||!reading.every(Number.isFinite))throw Error("Expected 187 finite powers");
    const a=new Float64Array(half);
    for(let j=0;j<n;j++){
      const v=reading[j]/n;
      for(let h=0;h<half;h++)a[h]+=v*waves[j][h];
    }
    return a;
  }
  function mix(a,b,t){return Float64Array.from(a,(v,i)=>v*(1-t)+b[i]*t)}
  function rms(a,b){return Math.sqrt(a.reduce((s,x,i)=>s+(x-b[i])**2,0)/n)}
  function editsOf(x){
    let edits=[];
    for(let j=0;j<3;j++){
      let at=x&63;
      if(at)edits.push(at-1);
      x>>>=6;
    }
    return {side:x,edits};
  }
  function create(pair){
    const bases=[pair.on,pair.off].map(s=>Uint8Array.from(s,c=>+(c==="#")));
    if(bases.some(a=>a.length!==54))throw Error("Requires the 6 x 9 specimen");
    const codes=new Uint32Array(labels),C=new Uint8Array(labels*half);
    const delta=Array.from({length:sites},(_,i)=>Uint8Array.from({length:sites},
      (_,j)=>Math.abs(index(i)-index(j))));
    let size=0;
    for(let side=0;side<2;side++){
      const bits=bases[side].slice(),a=new Uint8Array(half);
      for(let i=0;i<sites;i++)if(bits[i]){
        a[0]++;
        for(let j=0;j<i;j++)if(bits[j])a[delta[i][j]]++;
      }
      function flip(i){
        const sign=bits[i]?-1:1;
        a[0]+=sign;
        for(let j=0;j<sites;j++)if(i!==j&&bits[j])a[delta[i][j]]+=sign;
        bits[i]^=1;
      }
      function visit(first,depth,code){
        C.set(a,size*half);codes[size++]=code;
        if(depth===3)return;
        for(let i=first;i<sites;i++){
          flip(i);visit(i+1,depth+1,code|((i+1)<<(depth*6)));flip(i);
        }
      }
      visit(0,0,side<<18);
    }
    if(size!==labels)throw Error("Catalog incomplete");
    function mask({side,edits}){
      const out=bases[side].slice();
      for(const i of edits)out[i]^=1;
      return out;
    }
    const get=q=>editsOf(codes[q]);
    function match(reading){
      const a=correlation(reading);
      let best=Infinity,second=Infinity,ids=[];
      // For real centrosymmetric measurements the distances are the true RMS.
      // More generally the projection discards only a common perpendicular term.
      for(let j=0;j<size;j++){
        const start=j*half;
        let d=(C[start]-a[0])**2;
        for(let h=1;h<half;h++){
          d+=2*(C[start+h]-a[h])**2;
          if(d>second+1e-8)break;
        }
        if(d<best-1e-8){second=best;best=d;ids=[j]}
        else if(Math.abs(d-best)<1e-8)ids.push(j);
        else if(d<second)second=d;
      }
      const hits=ids.map(get),error=rms(reading,measure(mask(hits[0])));
      return {hits,error,nearestCode:ids[0]};
    }
    function nearestOther(label){
      const p=correlation(measure(mask(label)));
      let target,distance=Infinity;
      for(let j=0;j<size;j++){
        const start=j*half;
        let d=(C[start]-p[0])**2;
        for(let h=1;h<half;h++){
          d+=2*(C[start+h]-p[h])**2;
          if(d>distance+1e-8)break;
        }
        if(d>1e-8&&d<distance-1e-8){distance=d;target=j}
      }
      return get(target);
    }
    function histogram(j){return C.slice(j*half,(j+1)*half)}
    return {size,match,mask,get,histogram,nearestOther};
  }
  return {create,measure,correlation,mix,rms};
})();
if(typeof module!=="undefined"&&module.exports)module.exports=Recovery;
