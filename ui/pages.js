"use strict";
let sliderPage=0,codeDims,codeBits,currentPage="";
function plotFlow(changeDesign=false){
  const which=$("material").value,v=DB.lab[which];
  const meshes=Array.from(new Set(DB.flows.filter(t=>t[0]===which).map(t=>t[1]))).sort((a,b)=>a-b);
  if(changeDesign||!$("mesh").options.length){
    $("mesh").innerHTML="";
    meshes.forEach(n=>$("mesh").add(chooseOption(n,n+" × "+n)));
    $("mesh").value=meshes.at(-1);
  }
  const e=+$("eps").value,den=10**e,m=+$("mesh").value;
  $("contrast").textContent=fmt(den)+"×";
  const data=DB.flows.filter(t=>t[0]===which&&t[1]===m);
  const sample=data.find(t=>Math.round(-Math.log10(t[2]))===e);
  const power=x=>x>=.001?fmt(x,5):x.toExponential(3);
  $("materials").innerHTML=[v.on,v.off].map((s,k)=>'<div>'+mini(v.shape,Twins.read(s),colors[k])+'<small style="color:'+colors[k]+'">'+(k?"B":"A")+" · "+power(sample[3+k])+'</small></div>').join("");
  $("ratio").textContent=fmt(sample[3]/sample[4],2)+"×";
  const chart=$("plot"),width=Math.max(240,chart.clientWidth||540),height=255,l=50,t=14,r=14,b=48,
    X=i=>l+(width-l-r)*i/6,Y=g=>t+(height-b-t)*(1-Math.log10(Math.max(g,1))/5);
  let parts="";
  for(let j=0;j<=5;j++){
    const yy=Y(10**j);
    parts+=line(l,yy,width-r,yy,gridColor)+caption(l-8,yy+4,["1","10","100","1k","10k","100k"][j],muted,11,"end");
  }
  for(let i=0;i<=6;i++)parts+=caption(X(i),height-b+18,["1","10","100","1k","10k","100k","1M"][i],muted,10);
  parts+=caption((width+l-r)/2,height-4,"Material contrast",muted,11);
  const p=data.map(t=>[X(Math.round(-Math.log10(t[2]))),Y(t[3]/t[4])]);
  parts+='<polyline stroke="'+cool+'" stroke-width="2.5" points="'+p.map(t=>t.join(",")).join(" ")+'" fill="none"/>';
  for(const [x,y] of p)parts+=circle(x,y,3.7,cool);
  parts+=line(X(e),t,X(e),height-b,light,1,'stroke-dasharray="3 3" opacity=".65"')+
      circle(X(e),Y(sample[3]/sample[4]),6.5,cool,'stroke="#eff9fb" stroke-width="2"');
  chart.innerHTML=svg(width,height,parts,"Conductance ratio versus material contrast. Both axes logarithmic.");
  $("energy").textContent="G(A) = "+power(sample[3])+"    /    G(B) = "+power(sample[4]);
  const bounds=DB.bounds.filter(a=>a[0]===which&&a[1]===den).sort((a,b)=>b[2]-a[2])[0];
  if(bounds){
    const limit=x=>fmt(x/1000,3);
    $("bound").textContent=limit(Math.floor(1000*bounds[3]))+" ≤ G(A) / G(B) ≤ "+limit(Math.ceil(1000*bounds[4]));
    $("flowText").textContent="Two admissible voltage fields per mask bound the continuum solution from both sides. The saved certificate uses "+bounds[2]+" subdivisions per cell edge. Changing the estimate’s mesh leaves this interval fixed."+(which==="plane"?" Near point contacts the interval stays wide. It would be misleading to treat the finite-volume estimate as a precise continuum value.":"");
  }else if(den===1){
    $("bound").textContent="Both masks conduct equally.";
    $("flowText").textContent="The entire sheet is homogeneous. With unit conductivity the conductance equals height divided by width.";
  }else if(which==="plane"){
    $("bound").textContent="This mesh is sensitive to point contacts.";
    $("flowText").textContent="Select 1,000× or 1,000,000× to see certified continuum intervals. An edge-only graph can miss a large change in the finite-contrast prediction as the mesh is refined.";
  }else{
    const holes={strip:1,repeater:3,long:10}[which];
    const lb=den*holes/(3*v.shape[0]);
    $("bound").textContent="G(A) / G(B) ≥ "+fmt(Math.floor(lb*1000)/1000,3);
    $("flowText").textContent="Test the intact rows of A against a voltage drop confined to the empty columns of B. This elementary bound applies at any positive contrast. Select 1,000× or 1,000,000× for the tighter trial-field bounds.";
  }
}
function startCode(){
  const key=$("codeMask").value,ex=DB.lab[key==="other"?"plane":key];
  codeDims=ex?ex.shape:[4,3,1];codeBits=Twins.read(ex?key==="other"?ex.off:ex.on:"#..#.##.###.");
  $("precision").max=codeBits.length;$("precision").value=codeBits.length;showCode();
}
function showCode(){
  const m=+$("precision").value,n=codeBits.length;
  const data=Twins.readBits(codeBits,m);
  const errors=data.recovered.reduce((a,v,i)=>a+Number(v!==codeBits[i]),0);
  $("bits").textContent=m+" / "+n;
  $("codeInput").innerHTML=mini(codeDims,codeBits,warm,true);
  $("codeOutput").innerHTML=mini(codeDims,data.recovered,cool,false,codeBits);
  $("wrong").textContent=errors===0?"All "+n+" cells match.":errors+" of "+n+" cells differ.";
  $("codeTitle").textContent=errors?"Rounding changed the recovered image.":m===n?"Exact recovery, with a precision cost.":"This pattern survived rounding.";
  $("rawDigits").innerHTML="<p>Power without reference</p>"+data.clean+" / "+data.den+
    "<p>Power with reference</p>"+data.marked+" / "+data.den+
    "<p>Exact scaled difference</p>"+data.contrast+"<p>Integer passed to decoder</p>"+data.code+
    (data.remainder!==0n?'<p style="color:#ffc18c">Nonzero remainder. This rounded integer has no exact mask.</p>':"");
}
$("codeInput").onclick=e=>{const node=e.target.closest("[data-bit]");if(node){codeBits[+node.dataset.bit]^=1;showCode()}};
$("codeInput").onkeydown=e=>{if((e.key==="Enter"||e.key===" ")&&e.target.dataset.bit!==undefined){
  e.preventDefault();const n=+e.target.dataset.bit;codeBits[n]^=1;showCode();$("codeInput").querySelector('[data-bit="'+n+'"]').focus({preventScroll:true})
}};
$("precision").oninput=showCode;
$("randomize").onclick=()=>{codeBits=codeBits.map(()=>Number(Math.random()<.5));showCode()};
$("original").onclick=startCode;
$("codeMask").onchange=startCode;
$("material").onchange=()=>plotFlow(true);
$("eps").oninput=()=>plotFlow();
$("mesh").onchange=()=>plotFlow();
function badges(item){
  if(item.corner_robust)return "Corner-safe after one edit";
  if(!item.corners)return "Open with corners";
  const need=Math.min(item.xy_cost,item.xz_cost);
  if(item.shape[2]===1)return "Planar";
  if(need>1)return "All axes after one edit";
  if(need>0)return "All axes needed";
  return "Layered";
}
function catalogue(){
  const label=$("filter").value;
  const subset=DB.atlas.map((v,i)=>[v,i]).filter(([v])=>{
    const spatial=v.shape[2]>1,level=Math.min(v.xy_cost,v.xz_cost);
    return {all:true,plane:!spatial,allaxes:spatial&&level>0,forced:spatial&&level>1,
            corner:!v.corners,cornerplus:v.corner_robust}[label];
  });
  const n=12,pages=Math.ceil(subset.length/n);
  sliderPage=Math.max(0,Math.min(sliderPage,pages-1));
  $("atlasCount").textContent=subset.length+" symmetr"+(subset.length===1?"y class":"y classes")+" · face contacts";
  $("prev").disabled=sliderPage===0;$("next").disabled=sliderPage+1>=pages;
  $("page").textContent=(1+sliderPage)+" / "+pages;
  $("catalogue").innerHTML=subset.slice(sliderPage*n,(sliderPage+1)*n).map(([v,i])=>
    '<button data-case="'+(i+1)+'"><div class="atlasName">'+sizeName(v.shape)+'<span>#'+String(i+1).padStart(3,"0")+'</span></div><div class="duo">'+mini(v.shape,Twins.read(v.on),warm)+mini(v.shape,Twins.read(v.off),cool)+'</div><div class="tag">'+v.count+' sites each · <i>'+badges(v)+'</i></div></button>').join("");
}
$("filter").onchange=()=>{sliderPage=0;catalogue()};
$("prev").onclick=()=>{sliderPage--;catalogue()};$("next").onclick=()=>{sliderPage++;catalogue()};
$("catalogue").onclick=e=>{
  const hit=e.target.closest("[data-case]");if(!hit)return;
  const key="atlas"+hit.dataset.case;
  location.hash="bench";navigate();loadPair(key);
};
function navigate(){
  const pageKey=location.hash.slice(1),want=["mesh","pupil","camera","print","transfer","noise","conductor","wall"].includes(pageKey)?"wafer":pageKey;
  currentPage=["bench","flow","decode","recover","atlas","inspect","wafer"].includes(want)?want:"bench";
  ["bench","flow","decode","recover","atlas","inspect","wafer"].forEach(k=>$(k).hidden=k!==currentPage);
  all("nav a").forEach(a=>{
    a.classList.toggle("active",a.hash==="#"+currentPage);
    if(a.hash==="#"+currentPage)a.setAttribute("aria-current","page");else a.removeAttribute("aria-current");
  });
  if(currentPage==="bench")refresh();
  if(currentPage==="flow")plotFlow();
  if(currentPage==="recover")findEdits();
  if(currentPage==="atlas")catalogue();
  if(currentPage==="inspect")Inspection.show();
  if(currentPage==="wafer")Wafer.show(pageKey);else Wafer.pause();
  window.scrollTo({top:0,behavior:"instant"});
}
let resizeFrame;
addEventListener("resize",()=>{cancelAnimationFrame(resizeFrame);resizeFrame=requestAnimationFrame(()=>{
  if(currentPage==="bench"){board(0);board(1);signal()}
  if(currentPage==="flow")plotFlow();
})});
addEventListener("hashchange",navigate);
all("a[href^='#']").forEach(link=>link.addEventListener("click",e=>{
  if(link.hash===location.hash){e.preventDefault();navigate()}
}));
loadPair("plane");
startCode();
navigate();
