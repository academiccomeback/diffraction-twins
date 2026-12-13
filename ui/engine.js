"use strict";
/* Self-contained numerical core. All histogram bins and code arithmetic are exact. */
const Twins=(()=>{
  const tau=2*Math.PI;
  const shape=([w,h,d],i)=>[i%w,Math.floor(i/w)%h,Math.floor(i/(w*h))];
  const key=([w,h],[x,y,z])=>x+w*(y+h*z);
  const read=s=>Array.from(s,c=>+(c==="#"));
  const plus=(a,b)=>a.map((t,i)=>t+b[i]);
  function inside(dim,n){return n.every((x,j)=>x>=0&&x<dim[j])}
  function trace(dim,bits,diagonal=false,axes="xyz"){
    const [w]=dim, offsets=[], q=[], parent=new Int32Array(bits.length).fill(-1);
    for(let z=-1;z<=1;z++)for(let y=-1;y<=1;y++)for(let x=-1;x<=1;x++){
      const len=Math.abs(x)+Math.abs(y)+Math.abs(z);
      if(!len || (!diagonal && len>1) || (z&&!axes.includes("z")) || (y&&!axes.includes("y")))continue;
      offsets.push([x,y,z]);
    }
    for(let i=0;i<bits.length;i+=w)if(bits[i]){q.push(i);parent[i]=-2}
    for(let a=0;a<q.length;a++){
      const p=q[a],r=shape(dim,p);
      if(r[0]===w-1){
        const out=[];
        for(let t=p;t>=0;t=parent[t])out.push(t);
        return out.reverse();
      }
      for(const delta of offsets){
        const u=plus(r,delta);
        if(!inside(dim,u))continue;
        const to=key(dim,u);
        if(parent[to]===-1&&bits[to]){parent[to]=p;q.push(to)}
      }
    }
    return [];
  }
  function tiled(dim,bits){
    const [w,h,d]=dim,dd=d>1?3:1;
    const fine=[w*3,h*3,d*dd],out=new Uint8Array(w*h*d*9*dd);
    for(let j=0;j<bits.length;j++){
      if(!bits[j])continue;
      const [x,y,z]=shape(dim,j);
      for(let c=0;c<dd;c++)for(let b=0;b<3;b++)for(let a=0;a<3;a++){
        if((a===1)+(b===1)+(dd===1||c===1)>=2)
          out[key(fine,[x*3+a,y*3+b,z*dd+c])]=1;
      }
    }
    return [fine,out]
  }
  function optical(dim,bits,kind,arms){
    const [size,mask]=arms?tiled(dim,bits):[dim,bits],pts=[];
    mask.forEach((value,i)=>{if(!!value!==(kind==="invert"))pts.push(shape(size,i))});
    const extent=size.slice();
    if(kind==="pin"){pts.push([-1,0,0]);extent[0]++}
    return {pts,size:extent};
  }
  function histogram({pts,size}){
    const [w,h,d]=size.map(j=>2*j-1),arr=new Int32Array(w*h*d),center=(arr.length-1)>>1;
    for(let j=0;j<pts.length;j++){
      const p=pts[j];
      for(let k=0;k<pts.length;k++){
        let q=pts[k];
        arr[center+(p[0]-q[0])+w*((p[1]-q[1])+h*(p[2]-q[2]))]++;
      }
    }
    return arr;
  }
  function compare(a,b){
    let changed=0,worst=0;
    for(let i=0;i<a.length;i++)if(a[i]!==b[i]){
      changed++;worst=Math.max(worst,Math.abs(a[i]-b[i]));
    }
    return {changed,total:a.length,worst}
  }
  function power(pts,t){
    let x=0,y=0;
    for(const p of pts){
      const a=tau*(p[0]*t[0]+p[1]*t[1]+p[2]*t[2]);
      x+=Math.cos(a);y+=Math.sin(a);
    }
    return x*x+y*y;
  }
  function raster({pts,size},z,n){
    const result=new Float64Array(n*n),h=size[1],co=new Float64Array(n*h),si=new Float64Array(n*h);
    for(let x=0;x<n;x++){
      for(let j=0;j<pts.length;j++){
        const p=pts[j],t=tau*(p[0]*(x/n-.5)+p[2]*z);
        co[x*h+p[1]]+=Math.cos(t);
        si[x*h+p[1]]+=Math.sin(t);
      }
    }
    for(let y=0;y<n;y++){
      const c=Float64Array.from({length:h},(_,j)=>Math.cos(tau*j*(y/n-.5)));
      const s=Float64Array.from({length:h},(_,j)=>Math.sin(tau*j*(y/n-.5)));
      for(let x=0;x<n;x++){
        let re=0,im=0;
        for(let j=0;j<h;j++){
          const r=co[x*h+j],i=si[x*h+j];
          re+=r*c[j]-i*s[j];im+=i*c[j]+r*s[j];
        }
        result[x+n*y]=re*re+im*im;
      }
    }
    return result;
  }
  function codes(shape0,bits,probe){
    const {direction:[a,b,c],order}=probe;
    const phases=order===4?[[1,0],[0,1],[-1,0],[0,-1]]:[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
    let u=0,v=0;
    const changes=bits.map((bit,i)=>{
      const [x,y,z]=shape(shape0,i);
      const [r,s]=phases[((x*a+y*b+z*c)%order+order)%order];
      u+=bit*r;v+=bit*s;
      return [(1-2*bit)*r,(1-2*bit)*s];
    });
    const norm=(x,y)=>x*x+y*y+(order===6?x*y:0);
    return {value:norm(u,v),flips:changes.map(([x,y])=>norm(u+x,v+y))};
  }
  function qlist(n){
    const q=[2n,1n];for(let j=2;j<=n;j++)q.push(q[j-1]-4n*q[j-2]);return q;
  }
  function readBits(bits,precision){
    const n=bits.length,q=qlist(n),den=1n<<BigInt(n);
    let clean=0n,contrast=0n;
    for(let i=0;i<n;i++){
      contrast=2n*contrast+BigInt(bits[i])*q[i+1];
      if(!bits[i])continue;
      clean+=den;
      for(let j=0;j<i;j++)if(bits[j])clean+=q[i-j]<<BigInt(n-i+j);
    }
    const marked=clean+den+contrast;
    const stride=1n<<BigInt(n-precision),mag=contrast<0n?-contrast:contrast;
    let code=(contrast<0n?-1n:1n)*((mag+stride/2n)/stride)*stride,c=code;
    const recovered=Array(n).fill(0);
    for(let i=n;i>0;i--){
      const bit=c&1n;recovered[i-1]=Number(bit);c=(c-bit*q[i])/2n;
    }
    return {recovered,code,contrast,den,clean,marked,remainder:c}
  }
  return {key,shape,read,trace,tiled,optical,histogram,compare,power,raster,codes,readBits};
})();
if(typeof module!=="undefined"&&module.exports)module.exports=Twins;
