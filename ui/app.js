"use strict";
const $=id=>document.getElementById(id), all=q=>Array.from(document.querySelectorAll(q));
const DB=JSON.parse($("dataset").textContent);
const warm="#ffb979", cool="#63e1cf", muted="#859daf", light="#f2f6f3", gridColor="#30404f";
const colors=[warm,cool];
const fmt=(n,d=2)=>Number(n).toLocaleString("en-US",{maximumFractionDigits:d});
const sizeName=shape=>shape.slice(0,shape[2]>1?3:2).join(" × ");
const names={plane:"Smallest plane",slim:"Narrow pass",forced:"All axes after an edit",spatial:"Every axis needed",corners:"Corner-safe stack",stacked:"Two layers",repeater:"Three insulating gaps",strip:"One insulating gap",pilot:"First prototype",long:"Ten insulating gaps"};
const info={
  plane:"Two complete rows span A. The gaps in B defeat every single-cell repair under face contacts.",
  slim:"The two independent crossings in A both turn. A straight conducting row is optional.",
  forced:"Remove either transverse direction and A loses every path. This remains true after any one cell changes.",
  spatial:"At least one vertical move and one layer change are necessary. A single addition can create a path confined to a layer.",
  corners:"Even if every corner contact conducts, B stays off through every single-cell edit.",
  stacked:"The two layers differ, but a crossing can stay in just one of them.",
  repeater:"Three uninterrupted conducting rows in A face three completely empty columns in B. Two edits cannot reverse either result.",
  strip:"This 12 × 3 seed has a full wire in A and a full gap in B. A single edit can reverse either state.",
  pilot:"The original 11 × 10 construction uses 60 occupied sites in each mask.",
  long:"A has three independent horizontal rows. B has ten separate gaps."
};
const mode={contact:"faces",axes:"xyz",field:"a"};
let id="plane",spec,dim,base,bits,views,spectra,audit,screenData,marker,probe,raw,powerNow,editCounts;
const chooseOption=(value,text)=>new Option(text,value);
Object.keys(names).forEach(k=>$("pair").add(chooseOption(k,sizeName(DB.lab[k].shape)+" · "+names[k])));
const axesLab=mode=>mode==="xy"?"Each path must stay in one z layer.":"Each path must stay at a fixed y coordinate.";
const line=(x1,y1,x2,y2,c,w=1,other="")=>'<line x1="'+x1+'" y1="'+y1+'" x2="'+x2+'" y2="'+y2+'" stroke="'+c+'" stroke-width="'+w+'" '+other+'/>';
const caption=(x,y,copy,c=muted,sz=11,anchor="middle")=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" font-family="Consolas,monospace" text-anchor="'+anchor+'" font-size="'+sz+'">'+copy+'</text>';
const rect=(x,y,w,h,fill,rad=0)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+rad+'" fill="'+fill+'"/>';
const circle=(x,y,r,fill,extra="")=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+fill+'" '+extra+'/>';
const svg=(w,h,text,title="")=>'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+w+' '+h+'" role="group" aria-label="'+title+'">'+text+'</svg>';
function mini(shape,bits,color,editable=false,wrong=null){
  const [w,h,d]=shape, gap=9, step=14, W=step*w*d+(d-1)*gap,H=step*h;
  return svg(W,H,bits.map((q,i)=>{
    const [x,y,z]=Twins.shape(shape,i),l=x*step+z*(step*w+gap),t=y*step;
    const k=wrong&&wrong[i]!==q;
    return '<rect x="'+(l+.4)+'" y="'+(t+.4)+'" width="13.2" height="13.2" rx="1.2" fill="'+(q?color:"#213341")+'" '+
      (k?'stroke="#ff6666" stroke-width="2.1" ':'')+(editable?'data-bit="'+i+'" role="button" tabindex="0" aria-label="Edit cell '+(i+1)+'"':'')+'/>';
  }).join(""),sizeName(shape)+" mask");
}
["A","B"].forEach((letter,i)=>{
  $("u"+letter).innerHTML='<div class="heading"><div class="unitName"><span class="led">'+letter+'</span><span id="name'+i+'">Circuit '+letter+'</span></div><div id="state'+i+'" class="result"></div></div><div class="board" id="board'+i+'"></div><div class="under"><small id="population'+i+'"></small><small id="edits'+i+'"></small></div>';
  $("board"+i).onclick=e=>{const cell=e.target.closest("[data-toggle]");if(cell)toggle(i,+cell.dataset.toggle)};
  $("board"+i).onkeydown=e=>{if((e.key==="Enter"||e.key===" ")&&e.target.dataset.toggle!==undefined){
    const j=e.target.dataset.toggle;e.preventDefault();toggle(i,+j);
    $("board"+i).querySelector('[data-toggle="'+j+'"]').focus({preventScroll:true});
  }};
});
function board(i){
  const field=$("board"+i), [w,h,d]=dim;
  const width=field.clientWidth||320,height=field.clientHeight||260,col=colors[i];
  const arms=$("arms").checked;
  let best={step:0};
  for(let nx=1;nx<=d;nx++){
    const ny=Math.ceil(d/nx),cw=width/nx,ch=height/ny;
    let step=Math.min((cw-26)/w,(ch-(d>1?26:19))/h,42);
    if(step>best.step)best={nx,ny,cw,ch,step};
  }
  const {nx,cw,ch,step:s}=best,margin=Math.min(s*.12,s>=13?.65:.32);
  const pos=z=>[z%nx*cw+(cw-w*s)/2,Math.floor(z/nx)*ch+(ch-h*s)/2+(d>1?6:0)];
  const xy=j=>{const [x,y,z]=Twins.shape(dim,j),[ox,oy]=pos(z);return [ox+(x+.5)*s,oy+(y+.5)*s]};
  let out="";
  for(let z=0;z<d;z++){
    const [x,y]=pos(z);
    if(d>1)out+=caption(x+w*s/2,y-7,"z = "+z,muted,10);
    for(const edge of [x-5,x+w*s+5]){
      const mid=y+h*s/2,ext=edge<x?-1:1;
      out+=line(edge,y,edge,y+h*s,col,2.2,'opacity=".75"')+line(edge,mid,edge+ext*6,mid,col,2.2);
    }
  }
  bits[i].forEach((q,j)=>{
    const [x,y,z]=Twins.shape(dim,j),[ox,oy]=pos(z);
    const l=ox+x*s,t=oy+y*s,edited=q!==base[i][j];
    out+='<g data-toggle="'+j+'" role="button" aria-pressed="'+!!q+'" aria-label="Cell '+[x,y,z].slice(0,d>1?3:2).join(", ")+'" tabindex="0">';
    const fill=edited?(i?"#b4fff5":"#ffdaa8"):col;
    const r=Math.min(2.3,s*.08);
    out+=rect(l+margin,t+margin,s-2*margin,s-2*margin,q&&!arms?fill:"#22313f",r);
    if(q&&arms){
      out+=rect(l,t+s/3,s,s/3,fill)+rect(l+s/3,t,s/3,s,fill);
      if(d>1)out+=circle(l+s/2,t+s/2,s/10,"#466673");
    }
    if(edited){
      out+='<rect x="'+(l+.8)+'" y="'+(t+.8)+'" width="'+Math.max(.25,s-1.6)+'" height="'+Math.max(.25,s-1.6)+'" fill="none" rx="'+r+'" stroke="#fff" stroke-width="1.5"/>';
      if(!q)out+=line(l+s*.24,t+s*.24,l+s*.76,t+s*.76,"#ff8f80",1.7)+line(l+s*.76,t+s*.24,l+s*.24,t+s*.76,"#ff8f80",1.7);
      else out+=circle(l+s*.76,t+s*.24,Math.max(1.5,s*.09),"#223341");
    }
    out+=rect(l,t,s,s,"transparent",r)+'</g>';
  });
  const path=views[i];
  let strokes="";
  for(let n=0;n<path.length;n++){
    const j=path[n], [x,y]=xy(j);
    if(!n)strokes+="M"+(x-s/2-5)+" "+y+" L"+x+" "+y+" ";
    else if(Math.floor(path[n-1]/(w*h))===Math.floor(j/(w*h)))strokes+="L"+x+" "+y+" ";
    else{
      const [a,b]=xy(path[n-1]);
      for(const [cx,cy] of [[a,b],[x,y]])out+=circle(cx,cy,Math.max(2,s*.2),"#182331",'stroke="white" stroke-width="1.25" pointer-events="none"');
      strokes+="M"+x+" "+y+" ";
    }
    if(n===path.length-1)strokes+="L"+(x+s/2+5)+" "+y;
  }
  out+='<path class="trace" d="'+strokes+'"/>';
  field.innerHTML=svg(width,height,out,"Electrical mask "+(i?"B":"A")+". Select any cell to flip it.");
  let on=path.length>0;
  $("state"+i).className="result "+(on?"good":"bad");
  $("state"+i).textContent=on?"Conducts":"Open";
  $("population"+i).textContent=bits[i].reduce((a,b)=>a+b,0)+" / "+bits[i].length+(arms?" tiles":" cells");
  $("edits"+i).textContent=editCounts[i]===0?"Pristine":editCounts[i]+(editCounts[i]===1?" edit":" edits");
}
function loadPair(k){
  id=k;spec=k.startsWith("atlas")?DB.atlas[Number(k.slice(5))-1]:DB.lab[k];
  dim=spec.shape;base=[Twins.read(spec.on),Twins.read(spec.off)];
  probe=DB.detectors[id]||null;
  if(k.startsWith("atlas")){
    const old=$("pair").querySelector('option[value^=atlas]');if(old)old.remove();
    $("pair").add(chooseOption(k,sizeName(dim)+" · Atlas #"+k.slice(5)));
  }
  $("pair").value=k;$("axisControls").hidden=dim[2]===1;$("zControl").hidden=dim[2]===1;
  raw=probe?base.map(m=>Twins.codes(dim,m,probe)):null;
  $("multi").checked=false;reset();
}
function reset(){
  bits=base.map(m=>m.slice());mode.contact="faces";mode.axes="xyz";mode.field="a";
  $("optics").value="normal";$("arms").checked=false;$("zSlice").value=0;
  marker=probe?probe.direction.map(k=>k/probe.order):[0,1/6,0];refresh();
}
function toggle(side,j){
  const changed=base[side][j]!==bits[side][j];
  if(!$("multi").checked)bits[side]=base[side].slice();
  bits[side][j]=changed?base[side][j]:1-base[side][j];refresh();
}
function reflectControls(){
  all("[data-key]").forEach(el=>el.querySelectorAll("button").forEach(b=>
    b.setAttribute("aria-pressed",mode[el.dataset.key]===b.dataset.id)));
}
const N=288;
function evaluate(){
  marker[2]=Number($("zSlice").value);
  $("zValue").textContent="z = "+(marker[2]).toFixed(2)+" cycles";
  screenData=spectra.map(sp=>Twins.raster(sp,marker[2],N));
  drawHeat();
}
const stops=[[6,11,21],[13,26,51],[29,69,98],[29,147,155],[120,220,192],[255,209,116],[255,255,232]];
function drawHeat(){
  const ca=$("field"),ctx=ca.getContext("2d");ca.width=N;ca.height=N;
  const im=ctx.createImageData(N,N),pix=im.data;
  const scale=Math.max(1,spectra[0].pts.length**2,spectra[1].pts.length**2);
  for(let j=0;j<N*N;j++){
    const a=screenData[0][j],b=screenData[1][j];
    const v=mode.field==="a"?a:mode.field==="b"?b:(audit.changed?Math.abs(a-b):0);
    const u=Math.min(5.99999,Math.log1p(Math.max(0,v)*2)*6/Math.log1p(scale*2)),l=Math.floor(u),f=u-l;
    for(let k=0;k<3;k++)pix[4*j+k]=stops[l][k]*(1-f)+stops[l+1][k]*f;
    pix[4*j+3]=255;
  }
  ctx.putImageData(im,0,0);
  updateSample();
}
function updateSample(){
  const [x,y]=marker;
  $("crosshair").style.left=(100*(.5+x))+"%";$("crosshair").style.top=(100*(.5+y))+"%";
  const p=spectra.map(s=>Twins.power(s.pts,marker));
  $("sample").innerHTML="("+x.toFixed(2)+", "+y.toFixed(2)+")<br>"+fmt(p[0])+" / "+fmt(p[1]);
}
function pickPosition(e){
  const r=$("field").getBoundingClientRect();
  marker[0]=(e.clientX-r.left)/r.width-.5;marker[1]=(e.clientY-r.top)/r.height-.5;
  updateSample();
}
$("field").onpointermove=pickPosition;
$("field").onpointerdown=pickPosition;
$("field").onpointerleave=()=>{const target=probe?probe.direction.map(k=>k/probe.order):[0,1/6,0];marker[0]=target[0];marker[1]=target[1];updateSample()};
function refresh(){
  reflectControls();
  const arms=$("arms").checked,kind=$("optics").value;
  document.querySelector(".rig").classList.toggle("broad",dim[0]>=18);
  editCounts=bits.map((b,i)=>b.reduce((n,v,j)=>n+(v!==base[i][j]),0));
  views=bits.map(b=>Twins.trace(dim,b,!arms&&mode.contact==="corners",mode.axes));
  spectra=bits.map(b=>Twins.optical(dim,b,kind,arms));
  audit=Twins.compare(...spectra.map(Twins.histogram));
  board(0);board(1);evaluate();
  const eq=!audit.changed;
  $("match").className="result "+(eq?"good":"bad");$("match").textContent=eq?"Identical":"Different";
  $("lagCount").textContent=eq?"All "+fmt(audit.total)+" displacement counts match":
    fmt(audit.changed)+" of "+fmt(audit.total)+" displacement counts differ";
  $("explain").textContent=eq?"The two intensities agree at every frequency. This follows from the integer counts.":"The largest count difference is "+audit.worst+". A particular detector slice can still miss the difference.";
  let context=info[id]||"Atlas #"+id.slice(5)+". Pristine minimum edits to reverse each state are "+spec.kappa+" for A and "+spec.lam+" for B.";
  if(arms)context="Each cell is replaced by a cross. The white line traces the connected tiles. Click to toggle a whole tile. Adjacent faces touch, diagonal neighbors are separated.";
  else if(mode.axes!=="xyz")context=axesLab(mode.axes)+" Changing electrical contacts leaves the optical measurements alone.";
  else if(mode.contact==="corners")context="Diagonal moves are enabled. A point contact can carry current under this graph rule. The continuum problem needs a separate model.";
  else if(editCounts[0]+editCounts[1])context="The pristine guarantee covers "+(spec.kappa-1)+" arbitrary edits to A and "+(spec.lam-1)+" to B. Every edit also changes the optical mask.";
  if(kind==="pin")context+=" One reference point is added outside each mask at (−1, 0, 0).";
  if(kind==="invert")context+=" Optical scatterers now occupy the empty cells.";
  $("condition").textContent=context;
  signal();
}
function noise(){
  if($("noise").hidden||!probe)return;
  const s=probe.noise[Number($("gain").value)],p=s.worst_probability;
  $("gainRead").textContent=fmt(s.gain)+"×";
  $("error").textContent=fmt(s.clean_photons)+" expected clean photons · Worst error "+(p<1e-5?"<0.001%":fmt(p*100,3)+"%");
}
function signal(){
  const simple=probe&&!$("arms").checked&&$("optics").value==="normal";
  const target=probe?probe.direction.map(k=>k/probe.order):[0,1/6,0];
  const freq=probe&&probe.order===4?(probe.direction[0]?"(¼, −¼, 0)":"(0, ¼, 0)"):"(0, ⅙, 0)";
  powerNow=spectra.map(s=>Twins.power(s.pts,target));
  $("probeTag").textContent="Fixed probe · "+freq+" cycles per cell";
  $("powerA").textContent=fmt(powerNow[0],3);$("powerB").textContent=fmt(powerNow[1],3);
  $("noise").hidden=!simple;
  if(!simple){
    $("dotstrip").innerHTML="";$("dotlinks").innerHTML="";$("noiseNote").textContent="";
    $("probeTitle").textContent="What does this point see?";
    $("probeCopy").textContent="These are the reduced powers at one fixed frequency. Similar readings here can occur even when the full patterns differ. Choose the 6 × 9 pair with cells only for the single-defect test.";
    return;
  }
  $("probeTitle").textContent="Can a defect give it away?";
  $("probeCopy").textContent="Both masks start at "+probe.A.power+". Flip exactly one cell anywhere in either mask. Each possible reading identifies which circuit was changed. The nearest A and B levels are "+probe.margin+" unit"+(probe.margin===1?"":"s")+" apart.";
  const w=Math.max(260,$("dotstrip").clientWidth||960),pad=25,H=118;
  const allLevels=raw.map(p=>Array.from(new Set(p.flips)).sort((a,b)=>a-b));
  const levels=[...allLevels.flat(),probe.A.power,...powerNow],lo=Math.min(...levels),hi=Math.max(...levels);
  const X=v=>pad+(w-2*pad)*(v-lo)/(hi-lo);
  let s=line(X(probe.A.power),14,X(probe.A.power),100,"#758799",1,'stroke-dasharray="3 4"');
  for(let k=0;k<2;k++){
    const y=k?78:38;
    s+=line(pad,y,w-pad,y,"#364451")+caption(4,y+4,k?"B":"A",colors[k],13);
    let last=-100;
    for(const n of allLevels[k]){
      const x=X(n);
      s+=circle(x,y,4.2,colors[k]);
      if(x-last>26){s+=caption(x,k?y+22:y-14,n,colors[k],11);last=x}
    }
    s+=circle(X(powerNow[k]),y,8,"none",'stroke="white" stroke-width="1.8"');
  }
  s+=caption(X(probe.A.power),62,probe.A.power,light,11);
  $("dotstrip").innerHTML=svg(w,H,s,"All single-cell powers, with the current readings circled");
  $("dotlinks").innerHTML='<span>Try a reading</span>'+allLevels.map((l,i)=>l.map(n=>'<button data-level="'+n+'" data-side="'+i+'">'+(i?"B ":"A ")+n+'</button>').join("")).join("");
  $("noiseNote").textContent="The noise estimate assumes one defect, known gain and a Poisson photon count. It uses the nearest level and reports the worst case over possible defects. Two edits can produce a shared reading such as "+probe.overlap_two[0]+".";
  noise();
}
$("dotlinks").onclick=e=>{
  const el=e.target.closest("button");if(!el)return;
  const k=+el.dataset.side,j=raw[k].flips.indexOf(+el.dataset.level);
  bits[k]=base[k].slice();bits[k][j]^=1;refresh();
};
$("gain").oninput=noise;
$("zSlice").oninput=evaluate;
$("pair").onchange=e=>loadPair(e.target.value);
$("arms").onchange=refresh;$("optics").onchange=refresh;
$("multi").onchange=()=>{if(!$("multi").checked){bits=base.map(m=>m.slice());refresh()}};
$("both").onclick=()=>{
  bits=base.map((m,k)=>{
    const b=m.slice();
    let j=Math.floor(Math.random()*b.length);
    if(bits[k][j]!==base[k][j])j=(j+1)%b.length;
    b[j]^=1;return b;
  });
  refresh();
};
$("reset").onclick=()=>{$("multi").checked=false;reset()};
all("[data-key]").forEach(el=>el.onclick=e=>{
  const b=e.target.closest("button");if(!b)return;
  mode[el.dataset.key]=b.dataset.id;
  if(el.dataset.key==="field"){reflectControls();drawHeat()}else refresh();
});
$("about").onclick=()=>$("notes").showModal();
$("close").onclick=()=>$("notes").close();
