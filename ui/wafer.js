"use strict";
const Wafer = (() => {
  const el=id=>document.getElementById("wf-"+id);
  const str=(id,value)=>{el(id).textContent=value};
  const fmt=(value,places=1)=>value.toLocaleString("en-US",{maximumFractionDigits:places,minimumFractionDigits:places});
  const pct=(a,b)=>fmt(100*a/b,2)+"%";
  const bounded=(n,m)=>Math.min(m,Math.max(0,n));
  const colors=["#ffb979","#63e1cf"];
  const titles={
    wafer:["What changes inside the ridges?","Follow one optical cycle in a repeating pattern. Only the ridge material changes."],
    mesh:["Do the calculations agree?","Check the same two undamaged layouts with two methods and three numerical settings."],
    pupil:["Why block the brightest spot?","Compare the predicted signal with a red pixel’s capacity. Then see what a stop removes."],
    noise:["Why did the search lose?","Work through a single noisy reading. Then see what happens when you replay the signal with different sources of noise."],
    wall:["Can a connection hide below the surface?","Follow one corner of layout B down through a transparent conductor. Compare the original drawing to a wider base. The top can look exactly the same."],
    conductor:["Can a tiny bridge close a circuit?","Try both patterns in indium tin oxide. Start with the original, then grow each edge by two nanometers. Watch the corner of B."],
    print:["What did the print actually lose?","Subtract two simulated prints at the same scale. One square is missing from the second drawing."],
    transfer:["Can one library handle a new specimen?","Use the same photon budget for one view or for two. Check how much a reference image helps when the pattern, beam and camera vary."],
    camera:["Which copy lost a square?","The local change is known. Find its position from the light scattered by a finite panel on silicon."]
  };
  const mark=(x,y)=>x>=3&&x<9&&y>=1&&y<10&&DB.lab.plane.on[6*(y-1)+x-3]==="#";
  let grid=[],fields,colorscale,current=38,point=[122,70],playing=false,ready=false;
  const canvases=["ox","nit"];
  function fieldSetup(){
    const source=atob(DB.wafer.layers),buf=Uint8Array.from(source,l=>l.charCodeAt(0));
    const view=new DataView(buf.buffer);
    fields=new Float32Array(buf.length/4);
    for(let j=0;j<fields.length;j++)fields[j]=view.getFloat32(4*j,true);
    const tones=["abf8ed","34c8ed","3366ab","193355","081821","702a30","db4939","ff9b3b","ffefb4"].map(t=>[0,2,4].map(x=>parseInt(t.slice(x,x+2),16)));
    colorscale=new Uint8ClampedArray(4*4097);
    for(let i=0;i<=4096;i++){
      const m=Math.min(7,i>>9),f=i/512-m;
      for(let k=0;k<3;k++)colorscale[4*i+k]=tones[m][k]*(1-f)+tones[m+1][k]*f;
      colorscale[4*i+3]=255;
    }
    for(let id of canvases){
      const c=el(id),s=document.createElement("canvas");
      s.width=s.height=300;
      const ctx=s.getContext("2d"),data=ctx.createImageData(300,300);
      grid.push({ctx,s,data,c:c.getContext("2d")});
      c.tabIndex=0;
      c.setAttribute("aria-describedby","wf-sample");
      function set(e){
        const r=c.getBoundingClientRect();
        point=[bounded(Math.floor(300*(e.clientX-r.left)/r.width),299),bounded(Math.round(300*(e.clientY-r.top)/r.height),299)];
        draw();
      }
      c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);set(e)};
      c.onpointermove=e=>{if(c.hasPointerCapture(e.pointerId))set(e)};
      c.onkeydown=e=>{
        const d={ArrowDown:[0,1],ArrowUp:[0,-1],ArrowRight:[1,0],ArrowLeft:[-1,0]}[e.key];
        if(!d)return;
        e.preventDefault();
        point=point.map((v,i)=>bounded(v+d[i]*(e.shiftKey?10:1),299));draw();
      };
    }
    el("home").onclick=()=>{point=[122,70];draw()};
    el("clock").oninput=e=>{pause();current=Number(e.target.value);draw()};
    el("play").onclick=()=>{
      if(playing){pause();return}
      playing=true;str("play","Pause");el("play").setAttribute("aria-pressed","true");
      const start=performance.now(),base=current;
      let last=0;
      function tick(t){
        if(!playing)return;
        if(t-last>32){
          current=(base+360*(t-start)/7500+360)%360;
          el("clock").value=Math.round(current);draw();last=t;
        }
        timer=requestAnimationFrame(tick);
      }
      timer=requestAnimationFrame(tick);
    };
    document.addEventListener("visibilitychange",()=>{if(document.hidden)pause()});
  }
  let timer=0;
  function pause(){
    playing=false;cancelAnimationFrame(timer);str("play","Play");el("play").setAttribute("aria-pressed","false");
  }
  function draw(){
    const angle=current*Math.PI/180,cos=Math.cos(angle),sin=Math.sin(angle);
    const chart=el("waves").getContext("2d");
    chart.clearRect(0,0,720,340);
    chart.lineWidth=2;chart.strokeStyle="#425963";chart.beginPath();
    chart.moveTo(19,170);chart.lineTo(701,170);chart.stroke();
    chart.setLineDash([8,8]);chart.beginPath();
    const marker=19+682*current/360;
    chart.moveTo(marker,12);chart.lineTo(marker,327);chart.strokeStyle="#a9bac5";chart.stroke();chart.setLineDash([]);
    grid.forEach(({ctx,s,data,c},side)=>{
      let base=side*180000;
      for(let j=0,k=base;j<data.data.length;j+=4,k+=2){
        const t=4*bounded(Math.round(2048+640*(fields[k]*cos+fields[k+1]*sin)),4096);
        data.data[j]=colorscale[t];data.data[j+1]=colorscale[t+1];data.data[j+2]=colorscale[t+2];data.data[j+3]=255;
      }
      ctx.putImageData(data,0,0);
      c.drawImage(s,0,-1,600,600);c.drawImage(s,0,599,600,600);
      c.lineWidth=1.7;c.strokeStyle="rgba(250,243,217,.5)";c.beginPath();
      for(let i=0;i<12;i++)for(let j=0;j<12;j++){
        if(!mark(i,j))continue;
        for(let [u,v,x,y,a,b] of [[1,0,1,0,1,1],[-1,0,0,0,0,1],[0,1,0,1,1,1],[0,-1,0,0,1,0]]){
          if(mark(i+u,j+v))continue;
          c.moveTo(50*(i+x),50*(j+y));c.lineTo(50*(i+a),50*(j+b));
        }
      }
      c.stroke();
      const [x,y]=point,p=base+2*(x+300*y);
      c.beginPath();c.arc(x*2+1,y*2,12,0,Math.PI*2);
      c.strokeStyle="#081821";c.lineWidth=8;c.stroke();c.strokeStyle="white";c.lineWidth=4;c.stroke();
      const field=a=>fields[p]*Math.cos(a)+fields[p+1]*Math.sin(a);
      const f=field(angle);
      str(side?"vn":"vo",(f>=0?"+":"−")+fmt(Math.abs(f),3));
      chart.lineWidth=5;chart.strokeStyle=chart.fillStyle=colors[side];chart.beginPath();
      for(let j=0;j<=342;j++){
        const y=170-50*field(2*Math.PI*j/342),x=19+682*j/342;
        if(j)chart.lineTo(x,y);else chart.moveTo(x,y);
      }
      chart.stroke();chart.beginPath();chart.arc(marker,170-50*f,8,0,Math.PI*2);chart.fill();
    });
    str("time",Math.round(current)+"°");
    str("sample","x = "+(4*point[0]+2)+" nm  ·  y = "+(4*point[1])+" nm");
  }

  function mesh(){
    const order=Number(el("order").value),type=el("index").value,method=el("solver").value;
    const series=m=>DB.wafer.waves.filter(row=>row[0]===type&&row[1]===m).map(row=>[row[2],row[3][order],row[4][order]]);
    const model=series(method);
    str("units",method==="yee"?"Step, nm":"Cutoff h");
    el("records").innerHTML=model.map(([x,a,b])=>"<tr><td>"+x+"</td><td>"+fmt(a)+"</td><td>"+fmt(b)+"</td><td>"+fmt(b/a,3)+"</td></tr>").join("");
    const ceiling=Math.ceil(1.09*Math.max(...DB.wafer.waves.filter(x=>x[0]===type).flatMap(row=>[row[3][order],row[4][order]]))/400)*400;
    let svg="";
    for(let i=0;i<5;i++){
      const y=284-i*62;
      svg+='<path d="M92 '+y+'H609" stroke="#324754"/><text x="78" y="'+(y+7)+'" text-anchor="end">'+fmt(ceiling*i/4,0)+'</text>';
    }
    const x=j=>108+j*482/(model.length-1),y=v=>284-v*248/ceiling;
    for(let m=1;m<=2;m++){
      svg+='<polyline points="'+model.map((r,j)=>x(j)+','+y(r[m])).join(' ')+'" stroke="'+colors[m-1]+'" stroke-width="4.4" fill="none"/>';
      model.forEach((r,j)=>{
        svg+='<circle cx="'+x(j)+'" cy="'+y(r[m])+'" r="7" stroke="#0b1722" stroke-width="2" fill="'+colors[m-1]+'"/>';
        if(m===2)svg+='<text x="'+x(j)+'" y="319" text-anchor="middle">'+r[0]+'</text>';
      });
    }
    el("lines").innerHTML='<g fill="#b8cad8" font-family="Segoe UI, sans-serif" font-size="22">'+svg+'</g>';
    str("caption",method==="yee"?"Smaller steps to the right, in nanometers. Each point uses the final sampled cycles.":"Larger cutoffs to the right. Each axis retains 2h + 1 Fourier orders.");
    const names=["Time domain","inverse Fourier rule","direct Fourier rule"];
    str("fine",["yee","inverse","direct"].map((m,i)=>{
      const [,a,b]=series(m).slice(-1)[0];return names[i]+" "+fmt(a,0)+" and "+fmt(b,0);
    }).join("  ·  ")+". Each pair gives Amber then Teal at the finest setting tested. The spread checks resolution. A measured uncertainty would need a calibrated sample.");
  }
  const halfsensor=182,pitch=632.8/144000;
  let chosenX=0,chosenY=0,surface=null;
  function renderPhoto(){
    const pixels=atob(DB.wafer.pupil.light),q=new DataView(Uint8Array.from(pixels,c=>c.charCodeAt(0)).buffer);
    const n=+el("photons").value,stop=el("plate").value==="in",scale=n*.6*.4412;
    const c=document.createElement("canvas");c.width=c.height=365;
    const g=c.getContext('2d'),photo=g.createImageData(365,365),values=[];
    const tones=['08121b','203359','434483','874164','cd5641','f8923c','ffc86f','fff7da'].map(s=>[0,2,4].map(z=>parseInt(s.slice(z,z+2),16)));
    let full=0,peak=0;
    for(let j=0;j<365*365;j++){
      const x=j%365-182,y=Math.floor(j/365)-182,blocked=stop&&Math.max(Math.abs(x),Math.abs(y))*pitch<.30;
      let v=blocked?0:scale*(x===0&&y===0?DB.wafer.pupil.peak:q.getFloat32(4*j,true));
      values.push(v);
      if(!(x%2)&&!(y%2)){peak=Math.max(v,peak);if(v>=11121)full++}
      let u=bounded(Math.log(1+v)/Math.log(1+60000)*7,7),k=Math.min(6,Math.floor(u)),f=u-k;
      for(let z=0;z<3;z++)photo.data[4*j+z]=tones[k][z]+(tones[k+1][z]-tones[k][z])*f;
      photo.data[4*j+3]=255;
    }
    g.putImageData(photo,0,0);
    surface={c,stop,peak,full,values};pickSite();
  }
  function pickSite(){
    const {c,stop,peak,full,values}=surface,canvas=el("photo"),ctx=canvas.getContext("2d");
    const x=chosenX,y=chosenY,a=365+2*x,b=365+2*y;
    const value=values[(y+182)*365+x+182],blocked=stop&&Math.max(Math.abs(x),Math.abs(y))*pitch<.30;
    ctx.drawImage(c,0,0,730,730);ctx.lineWidth=1.4;ctx.strokeStyle="#a7b9c6";
    ctx.beginPath();ctx.arc(365,365,.8*2/pitch,0,Math.PI*2);ctx.stroke();
    if(stop){
      let r=.30*2/pitch;
      ctx.strokeStyle="#889dae";ctx.strokeRect(365-r,365-r,2*r,2*r);
      ctx.font='25px "Segoe UI",sans-serif';ctx.fillStyle='#98aebb';ctx.textAlign="center";
      ctx.fillText("Stop",365,322);
    }
    ctx.beginPath();ctx.arc(a,b,13,0,2*Math.PI);
    ctx.strokeStyle="#0c1c2c";ctx.lineWidth=7;ctx.stroke();ctx.strokeStyle="#fffeeb";ctx.lineWidth=3;ctx.stroke();
    str("at","Red site ("+x+", "+y+")"+(blocked?" · behind the stop":Math.hypot(x,y)*pitch>.8?" · outside pupil":""));
    const given=value>=100?fmt(value,0):value>=.01?fmt(value,2):value>0?"<0.01":"0";
    str("e",given+" e⁻");
    const bar=document.querySelector('.wf-meter i');
    bar.style.width=Math.min(100,value/11121*100)+'%';
    bar.style.background=value>=11121?"#ffb379":"#62e1cf";
    const over=fmt(value/11121,2);
    str("room",blocked?"The stop blocks light at this location.":value>=11121?"The predicted charge is "+over+" times the capacity here. Clipping would lose the excess.":value>0?"The expected signal fits within this pixel’s capacity.":"No light reaches this site in the model.");
    str("area","Across all red sites, the largest predicted charge is about "+fmt(peak,0)+" electrons. "+(full?fmt(full,0)+" sites reach or exceed capacity in the mean.":"Every predicted mean is below capacity."));
  }
  function pupilSetup(){
    const c=el("photo");
    el("photons").onchange=el("plate").onchange=renderPhoto;
    const choose=(x,y)=>{
      chosenX=Math.round(Math.min(182,Math.max(-182,x))/2)*2;
      chosenY=Math.round(Math.min(182,Math.max(-182,y))/2)*2;
      pickSite();
    };
    function point(e){const r=c.getBoundingClientRect();choose(((e.clientX-r.left)/r.width-.5)*365,((e.clientY-r.top)/r.height-.5)*365)}
    c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);point(e)};
    c.onpointermove=e=>{if(c.hasPointerCapture(e.pointerId))point(e)};
    c.onkeydown=e=>{
      const q={ArrowLeft:[-2,0],ArrowRight:[2,0],ArrowUp:[0,-2],ArrowDown:[0,2]}[e.key];
      if(q){e.preventDefault();choose(chosenX+q[0],chosenY+q[1])}
    };
    for(let b of el("seek").children)b.onclick=()=>choose(...b.dataset.pos.split(",").map(Number));
  }
  function cases(){
    const mode=el("panel").value,fit=el("fit"),selected=fit.value;
    const items=[["","Matched library"]];
    if(mode==="plane"){
      items.push(["-absolute","Use the 10 nm library"],["-paired","10 nm + ideal correction"]);
    }else if(mode!=="flat"){
      if(mode!=="beam")items.push(["-absolute","Smooth, centered library"],["-paired","Ideal clean correction"]);
      items.push(["-before","Noisy before and after"]);
      if(mode==="rough"||mode==="other")items.push(["-independent","Use a different blank"]);
      items.push(["-area","Matched · equal panel dose"]);
    }
    fit.replaceChildren(...items.map(([k,v])=>new Option(v,k)));
    fit.disabled=items.length===1;
    if(items.some(([k])=>k===selected))fit.value=selected;
  }
  let selected=4,layout="tenths";
  const sizes={tilt:"One tilt",grid:"Four orders",tenths:"Six · tenths",designed:"Six · search"};
  const first=[[120,0],[0,120],[120,120],[120,-120]];
  const centers={tilt:[[2,118]],grid:first,tenths:[...first,[144,0],[0,144]],designed:[...first,[0,156],[84,60]]};
  function cameraSetup(){
    const target=el("copies");
    for(let z=0;z<9;z++){
      let b=document.createElement("button");
      b.type="button";b.setAttribute("aria-label","Row "+(1+Math.floor(z/3))+", column "+(1+z%3));
      b.onclick=()=>{selected=z;camera()};target.append(b);
    }
    for(let k of Object.keys(sizes)){
      for(let parent of ["options","rates"]){
        let b=document.createElement("button");
        b.type="button";b.dataset.wf=k;b.textContent=sizes[k];
        b.onclick=()=>{layout=k;camera()};el(parent).append(b);
      }
    }
  }
  function camera(){
    const profile=el("panel").value,fit=el("fit"),n=el("budget").value;
    const kind=(profile==="plane"&&fit.value?"camera-transfer":profile)+fit.value;
    str("unit",fit.value==="-area"?"Photons through panel":fit.value==="-before"||fit.value==="-independent"?"Photons per view":"Incident photons");
    const lookup=k=>DB.wafer.camera[[kind,n,el("readout").value,k].join("/")];
    const trials=8192,truth=selected;
    for(let [z,b] of Array.from(el("copies").children).entries()){
      const chosen=truth===z;
      b.setAttribute("aria-pressed",String(chosen));
      let svg="";
      for(let k=0;k<54;k++)if(DB.lab.plane.on[k]==="#"){
        const x=3+k%6,y=1+Math.floor(k/6),hole=k===14&&chosen;
        svg+='<rect x="'+(x+.05)+'" y="'+(y+.05)+'" width=".9" height=".9" rx=".12" fill="'+(hole?"#121920":chosen?"#ffb979":"#ba966f")+'"/>';
        if(hole)svg+='<circle cx="5.5" cy="3.5" r=".81" fill="none" stroke="white" stroke-width=".23"/>';
      }
      b.innerHTML='<svg aria-hidden="true" viewBox="0 0 12 11">'+svg+'</svg>';
    }
    const obs=lookup(layout)[truth];
    str("selected","Missing site (2, 2) in row "+(1+Math.floor(truth/3))+", column "+(1+truth%3)+". The ring marks the site.");
    const maximum=Math.max(...obs);
    el("guess").innerHTML=obs.map((v,j)=>{
      const k=Math.sqrt(v/maximum),a=(v===0?"0":v<5?"<0.1":fmt(v/81.92,v===8192?0:1))+"%";
      const label="Row "+(1+Math.floor(j/3))+", column "+(1+j%3)+(j===truth?", true location":"")+", "+v+" of 8,192 guesses";
      return '<div role="img" aria-label="'+label+'" class="wf-cell '+(j===truth?"real":"")+'" title="'+v+' guesses" style="background:rgba(49,178,160,'+(.053+.50*k)+')">'+a+'</div>';
    }).join("");
    el("summary").innerHTML='<strong>'+fmt(obs[truth],0)+' of 8,192 correct.</strong> Amber outlines the true copy. Each cell shows the share of guesses at that position.';
    let pupil='<circle cx="164" cy="120" r="111" fill="#0b1520" stroke="#63808e"/><path d="M53 120H275 M164 9V231" stroke="#354a5a" stroke-dasharray="4 5"/>';
    pupil+='<rect x="122.375" y="78.375" width="83.25" height="83.25" rx="2" fill="#1c2e3a" stroke="#41505d"/><text x="164" y="125" font-family="Segoe UI,sans-serif" text-anchor="middle" font-size="16" fill="#9db5c8">Stop</text>';
    const pitch=111*(632.8/144000)/.8;
    centers[layout].forEach(([a,b],i)=>{
      let color=i>=4||layout==="tilt"?"#ffb979":"#63e1cf";
      let x=164+a*pitch,y=120+b*pitch;
      pupil+='<rect x="'+(x-4.5*pitch)+'" y="'+(y-4.5*pitch)+'" width="'+9*pitch+'" height="'+9*pitch+'" fill="'+color+'" stroke="'+color+'"/>';
      pupil+='<circle cx="'+x+'" cy="'+y+'" r="6.1" stroke="'+color+'" fill="none" opacity=".7"/>';
    });
    el("lens").innerHTML=pupil;
    str("angles",{
      tilt:"One window near the exact tilt, centered on a red pixel.",
      grid:"Four windows on the period grid. Here the edges and the vector field can break the ideal tie.",
      tenths:"Two more windows at one tenth of a cycle per site along each axis.",
      designed:"The same four windows plus offsets (0, 156) and (84, 60) in sensor pixels."
    }[layout]);
    for(let b of el("options").children)b.setAttribute("aria-pressed",String(b.dataset.wf===layout));
    for(let b of el("rates").children){
      const k=b.dataset.wf,sum=lookup(k).reduce((a,row,j)=>a+row[j],0);
      b.setAttribute("aria-pressed",String(k===layout));
      b.innerHTML="<span>"+sizes[k]+"</span><strong>"+pct(sum,9*trials)+'</strong><i><b style="width:'+100*sum/(9*trials)+'%"></b></i>';
    }
    const prefix=profile==="plane"?"The decoder uses the coarser 10 nm library. ":"The decoder uses smooth, centered predictions. ";
    const note={
      "":"The decoder knows the simulated conditions.",
      "-absolute":prefix,
      "-paired":prefix+"It also gets an exact correction from a clean reference.",
      "-before":"Two noisy exposures use "+fmt(+n*2,0)+" photons in total. The library predicts changes in the smooth, centered case.",
      "-independent":"The clean reference is a different rough specimen. Two exposures use "+fmt(+n*2,0)+" photons in total.",
      "-area":"The library matches. This uses "+fmt(Math.round(+n/DB.wafer.pupil.fraction[profile]),0)+" photons in the full beam to deliver the selected dose through the panel."
    }[fit.value];
    str("explain","The bars average over all nine copies. Random guessing gives 11.11%. "+note+" The search chose two extra windows from 36,856 pairs on a thin screen, before scoring the Maxwell fields.");
  }
  let prints=null;
  function printView(){
    if(!prints){
      prints={};
      for(const [key,b64] of Object.entries(DB.wafer.prints)){
        const packed=atob(b64),arr=new Uint8Array(720*1020);
        for(let j=0;j<arr.length;j++)arr[j]=(packed.charCodeAt(j>>3)>>(7-(j&7)))&1;
        prints[key]=arr;
      }
    }
    const which=el("texture").value,scale=+el("scale").value,overlay=el("outline").value;
    const a=prints[which+"_cleanA"],b=prints[which+"_hole4"];
    let lost=0,inside=0,inview=0;
    const delta=new Uint8Array(a.length);
    for(let i=0;i<a.length;i++){
      if(a[i]===b[i])continue;
      if(b[i]>a[i])throw Error("Invalid print difference");
      delta[i]=1;
      const d=Math.max(Math.abs(i%720-309.5),Math.abs(Math.floor(i/720)-309.5));
      lost++;
      if(d<50)inside++;
      if(d<scale/2)inview++;
    }
    for(const [k,arr] of [["pre",a],["post",b],["lost",delta]]){
      const canvas=el(k),ctx=canvas.getContext("2d");
      const side=2*scale;
      canvas.width=canvas.height=side;
      const res=ctx.createImageData(side,side);
      const left=310-scale/2;
      const c=k==="lost"?[99,225,207]:[255,185,121];
      for(let y=0;y<side;y++)for(let x=0;x<side;x++){
        const i=4*(x+y*side),on=arr[left+(x>>1)+720*(left+(y>>1))];
        res.data[i]=on?c[0]:12;res.data[i+1]=on?c[1]:28;res.data[i+2]=on?c[2]:38;res.data[i+3]=255;
      }
      ctx.putImageData(res,0,0);
      if(overlay==="all"||(k==="lost"&&overlay==="lost")){
        ctx.lineWidth=side*.009;ctx.strokeStyle="#142330";
        ctx.strokeRect(scale-100,scale-100,200,200);
        ctx.setLineDash([side*.016,side*.012]);ctx.lineWidth=side*.0045;ctx.strokeStyle="#fff";
        ctx.strokeRect(scale-100,scale-100,200,200);
      }
    }
    str("area-lost",fmt(lost,0)+" nm²");
    str("on-target",fmt(inside,0)+" nm²");
    str("side",fmt(lost-inside,0)+" nm²");
    str("compare",(overlay==="none"?"":"The dashed line marks the 100 × 100 nm target. ")+
      "The edit removed "+pct(inside,10000)+" of that area. It also removed "+fmt(lost-inside,0)+" nm² outside it."+
      (lost!==inview?" The count includes "+fmt(lost-inview,0)+" nm² beyond the displayed region.":""));
  }

  let subject=0;
  const labels=[
    ["matched","Matched control"],["transfer","Fixed library"],["before","Same specimen"],
    ["drift-before","Earlier beam shifted"],["independent","Independent print"]
  ];
  function testControls(){
    for(let j=0;j<=8;j++){
      let b=document.createElement("button");
      b.type="button";b.textContent=j?String(j):"Mean";
      b.setAttribute("aria-label",j?"Stress setting "+j:"Mean of all eight settings");
      b.onclick=()=>{subject=j;transfer()};el("pick").append(b);
    }
    for(let id of ["texture","scale","outline"])el(id).onchange=printView;
    for(let id of ["dose","bin","exam","design","bank"])el(id).onchange=transfer;
  }
  function transfer(){
    const mode=el("exam").value,stress=mode==="stress",sub=stress?subject:0;
    const dose=el("dose").value;
    const beam=stress?"centered smooth":mode==="beam"?"smooth":"rough";
    const bank=el("bank").value;
    const pitch=bank?(stress?"6⅔":"5"):(stress?"10":"6⅔");
    const library=bank==="20/3"?"6⅔":"10";
    str("grid-info","Test grid "+pitch+" nm   ·   Fixed prediction grid "+library+" nm   ·   Matched control uses the test grid");
    const tests=stress?labels:labels.slice(0,2),report=bank?DB.wafer.refined:DB.wafer.challenge;
    const which=stress?sub?"Set "+sub:"Mean over 8 settings":mode==="beam"?"Smooth":"Rough";
    str("trials",which);
    const group=stress?Array.from({length:8},(_,j)=>"stress"+(j+1)):[mode];
    const rows=tests.map(([k,title])=>{
      const suffix=bank?"/"+(k==="matched"?"matched":bank):"";
      const counts=group.map(g=>report[[g+"-"+k,dose,el("bin").value,el("design").value].join("/")+suffix]);
      const raw=sub?[counts[sub-1]]:counts;
      const total=raw.reduce((a,b)=>a+b,0);
      const avg=100*total/(73728*raw.length);
      return {k,title,counts,total,avg};
    });
    const points=counts=>counts.map((n,i)=>'<i class="wf-datum" title="Setting '+(i+1)+' · '+pct(n,73728)+'" style="left:'+100*n/73728+'%"></i>').join("");
    el("scores").innerHTML=rows.map(({k,title,counts,total,avg},j)=>{
      const range=stress&&!sub?pct(Math.min(...counts),73728)+" to "+pct(Math.max(...counts),73728)
                  :fmt(total,0)+" of 73,728";
      return '<div class="wf-row"><div class="wf-barname"><strong>'+title+
        '</strong><b>'+fmt(avg,2)+'%</b></div><div class="wf-bar" aria-hidden="true"><div style="width:'+avg+
        '%"></div><i class="wf-blind"></i>'+(stress&&!sub?points(counts):"")+
        '</div><div class="wf-rowdesc"><span>'+(j<2?"One view":"Two views")+'</span><span>'+range+"</span></div></div>";
    }).join("");
    str("chance","The dashed line marks random guessing at 11.11%."+(stress&&!sub?" Dots show the eight individual settings.":""));
    el("pick").hidden=!stress;
    str("subject",stress?"Which specimen?":"Change grid spacing");
    for(let [i,b] of Array.from(el("pick").children).entries())b.setAttribute("aria-pressed",String(i===sub));
    let txt="";
    if(!stress){
      txt="<p>The simulated test uses a "+pitch+" nm mesh. The first library uses the same spacing. The second one uses a "+library+" nm mesh.</p>"+
          "<p>Both model a "+beam+" specimen under the same centered illumination. Only the mesh changes.</p>";
    }else if(!sub){
      txt="<p>Pick a number to inspect one setting. All eight use the same mask design, with different printed edges, optical constants, illumination and sensor position.</p>"+
          "<p>The matched control knows the expected image for the actual setting. The other four rows use a single smooth, centered model.</p>"+
          "<p>One image gets the full dose. A pair divides that same dose equally between a noisy reference and a noisy reading after the edit.</p>";
    }else{
      const v=DB.wafer.settings[sub-1],p=v.exposure;
      const pair=(a,d)=>a.map(x=>fmt(x,d)).join(", ");
      const fields=[["Nitride index",fmt(v.ridge,4)],["Edge bias",fmt(p.bias,2)+" nm"],
        ["Rounding σ",fmt(p.blur,2)+" nm"],["Roughness input",fmt(p.rms,3)+" nm"],
        ["Correlation length",fmt(p.correlation,2)+" nm"],["Beam radius",fmt(p.waist/1000,3)+" µm"],
        ["Defocus",fmt(p.defocus/1000,1)+" µm"],["Beam shift",pair(p.shift,2)+" nm"],
        ["Sensor shift",pair(v.offset,3)+" px"],["x polarization",fmt(v.x_fraction*100,3)+"%"]];
      txt="<dl>"+fields.map(([k,v])=>"<div><dt>"+k+"</dt><dd>"+v+"</dd></div>").join("")+"</dl>";
    }
    el("settings").innerHTML=txt;
    const change=v=>Math.abs(v)<.005?"within 0.005 percentage points of":fmt(Math.abs(v),2)+" percentage points "+(v>0?"higher than":"lower than");
    if(stress){
      const d=rows[2].avg-rows[1].avg,b=rows[2].counts.reduce((n,v,i)=>n+Number(v>rows[1].counts[i]),0);
      str("takeaway","At the same total dose, the same-specimen pair scored "+change(d)+" the fixed library with one view. "+
          (sub?"This comparison uses setting "+sub+" only.":"It scored higher in "+b+" of eight settings. ")+
          " These are stress tests on simulated specimens.");
    }else{
      str("takeaway","Using the coarser library changed the fraction correct by "+fmt(Math.abs(rows[1].avg-rows[0].avg),2)+" percentage points. This test compares approximations of one specimen. It cannot measure the error on a real wafer.");
    }
  }
  let guess=5,revealed=false;
  function oneFrame(){
    const shot=DB.wafer.shot,j=guess-1;
    str("example-caption","Copy "+guess+"  ·  summed electron counts");
    el("observed").innerHTML=shot.measured.map((v,k)=>'<tr><th scope="row">'+(k+1)+'</th><td>'+fmt(v,0)+'</td><td>'+fmt(shot.predicted[j][k],0)+'</td><td>'+fmt(shot.rows[j][k],3)+'</td></tr>').join("");
    el("makepick").querySelectorAll("button").forEach((b,i)=>{
      b.setAttribute("aria-pressed",String(i===j));
      b.classList.toggle("wf-right",revealed&&i+1===shot.actual);
      b.setAttribute("aria-label","Copy "+(i+1)+(revealed&&i+1===shot.actual?", correct answer":""));
    });
    const winner=shot.ranking[0],runner=shot.ranking[1];
    str("tried","Total loss for copy "+guess+" is "+fmt(shot.loss[j],3)+". "+
      (revealed?"Copy "+winner+" wins with "+fmt(shot.loss[winner-1],3)+". The runner-up is copy "+runner+
       " at "+fmt(shot.loss[runner-1],3)+". The true location is "+shot.actual+".":"Lower is better. Compare the fourth window for copies 5 and 6."));
    str("predict",revealed?"Hide the answer":"Reveal the answer");
  }
  function bar(value,text,col){
    return '<div class="wf-compare"><div><i style="width:'+value+'%;background:'+col+'"></i></div><b>'+text+'</b></div>';
  }
  function compareNoise(){
    const mode=el("retain").value,t=DB.wafer;
    const names=["Signal photons only","Add background","Add read noise"];
    const pct=(stage,layout)=>100*t.noise[stage+"/"+mode+"/"+layout]/73728;
    el("replays").innerHTML=["signal","background","readout"].map((stage,i)=>{
      let a=pct(stage,"designed"),b=pct(stage,"tenths");
      return '<div class="wf-noise-bar"><b>'+names[i]+"</b>"+
        bar(a,fmt(a,2)+"%","var(--warm)")+bar(b,fmt(b,2)+"%","var(--cool)")+"</div>";
    }).join("");
    const a=pct("signal","designed")-pct("readout","designed");
    const b=pct("signal","tenths")-pct("readout","tenths");
    str("paired-note","After both noise sources, accuracy fell by "+fmt(a,2)+
        " percentage points for the selected layout and "+fmt(b,2)+" for tenths. Each decoder uses matching predictions.");
    str("weak",fmt(t.photons.reduce((a,b)=>a+b[8],0)/9,0));
  }
  function conductorControls(){
    for(let k=1;k<=9;k++){
      let b=document.createElement("button");
      b.textContent=String(k);
      b.onclick=()=>{guess=k;oneFrame()};
      el("makepick").append(b);
    }
    el("predict").onclick=()=>{revealed=!revealed;oneFrame()};
    el("retain").onchange=compareNoise;
    for(let id of ["film-edge","electrode","ito-rule","ito-h","depth"])el(id).onchange=conductor;
  }
  const voltagePalette=["47d9d0","2a9caa","315982","715075","d3764d","ffcc6b"].map(c=>[0,2,4].map(t=>parseInt(c.slice(t,t+2),16)));
  function potential(v){
    const u=bounded(v,1)*5,k=Math.min(4,Math.floor(u));
    return voltagePalette[k].map((x,i)=>Math.round(x+(u-k)*(voltagePalette[k+1][i]-x)));
  }
  const volts=[[11,25,35],[135,145,160],...Array.from({length:254},(_,i)=>potential(i/253))];
  let painted="";
  function unpackLayer(source,ctx,h){
    const arr=ctx.createImageData(640,h),raw=atob(source);
    let p=0;
    for(let i=0;i<raw.length;i+=2){
      const n=raw.charCodeAt(i),r=volts[raw.charCodeAt(i+1)];
      for(let j=0;j<n;j++){
        arr.data[p++]=r[0];arr.data[p++]=r[1];arr.data[p++]=r[2];arr.data[p++]=255;
      }
    }
    if(p!==640*h*4)throw Error("Incomplete potential map");
    return arr;
  }
  function sectionView(form,c,section,arr){
    const z=el("profile").getContext("2d");
    z.clearRect(0,0,1280,202);
    z.imageSmoothingEnabled=false;
    const b=document.createElement("canvas");
    b.width=640;b.height=88;
    let bg=b.getContext("2d");
    if(section)bg.putImageData(unpackLayer(section.xz,bg,88),0,0);
    else for(let j=0;j<88;j++)bg.putImageData(arr,0,j-70,0,70,640,1);
    z.drawImage(b,0,26,1280,176);
    z.fillStyle="#ffffff";z.fillRect(60,0,40,26);z.fillRect(1180,0,40,26);
    const labels={ideal:"Original",minus:"Eroded",plus:"Enlarged",round:"Rounded",rough:"Rough"};
    str("cross-name",labels[form]+" A  /  "+el("electrode").selectedOptions[0].textContent);
    str("cross-note",c==="sheet"?
       "The two white pads extend through the film in the sheet calculation. At any given lateral position, the potential is the same at every depth. Try a contact on top to see how this changes.":
       "The two white pads touch only the upper face. The slice through the first row spans 640 nm across and 88 nm in depth. Voltage can now vary down through the film. The layer selector above changes the overhead views.");
  }
  function sheets(form,contact){
    const layer=el("depth"),top=contact!=="sheet";
    layer.disabled=!top;
    const id=[form,contact,layer.value].join("/");
    if(painted===id)return;
    for(let k of ["A","B"]){
      const c=el("film"+k),ctx=c.getContext("2d"),key=form+"_"+k;
      const section=DB.wafer.sections[key+"_"+contact];
      const arr=unpackLayer(section?section[layer.value]:DB.wafer.voltage[key],ctx,940);
      ctx.putImageData(arr,0,0);
      if(k==="B"){
        const lens=el("bridge").getContext("2d");lens.imageSmoothingEnabled=false;
        lens.drawImage(c,108,508,24,24,0,0,288,288);
        ctx.strokeStyle="#ffffff";ctx.lineWidth=5;ctx.strokeRect(94,494,52,52);
      }else{
        sectionView(form,contact,section,arr);
        const ix=["top","middle","base"].indexOf(layer.value);
        str("depth-label",top?"Voltage at "+section.depth[ix]+" nm below the surface":"Sheet voltage at every depth");
      }
      ctx.strokeStyle=ctx.fillStyle="#ffffff";ctx.lineWidth=3.5;
      const pad=(x,y)=>top?ctx.strokeRect(x,y,20,60):ctx.fillRect(x,y,20,60);
      for(let j of [0,2,4,6,8])pad(30,40+100*j);
      for(let j of [0,2,5,7])pad(590,40+100*j);
      str("cross"+k,DB.wafer.sheets[key]?"Conducting":"Open");
    }
    const notes={ideal:"The corners meet at one point. Current can cross only along a shared side.",
      minus:"Erosion opens a gap between these corners.",plus:"Growing each edge by 2 nm creates a narrow conducting bridge here.",
      round:"Rounding alone leaves these two pieces apart.",rough:"One realization of a correlated edge displacement. The table uses the entire pattern."};
    str("zoom",notes[form]);
    el("bridges").innerHTML=DB.wafer.paths.map((v,i)=>'<div class="wf-noise-bar"><b>'+["−2 nm","Zero shift","+2 nm"][i]+
       '</b>'+bar(100*v[1]/64,v[1]+" / 64","var(--cool)")+'</div>').join("");
    painted=id;
  }
  function conductor(){
    const d=DB.wafer,f=el("film-edge").value,contact=el("electrode"),cut=el("ito-h");
    const available=(f==="ideal"||f==="plus");
    if(!available){contact.value="sheet";if(cut.value==="15")cut.value="13"}
    contact.disabled=!available;cut.options[4].disabled=!available;
    const c=contact.value;
    const keys=["A","B"].map(k=>f+"_"+k);
    sheets(f,c);
    const light=keys.map(k=>d.optical[k+"_"+cut.value+"_"+el("ito-rule").value]);
    const resistance=keys.map(k=>c==="sheet"?d.sheets[k]:d.volume[k+"_"+c]?.[0]);
    const ohm=v=>!v?"Open":v>=1e6?fmt(v/1e6,2)+" MΩ":fmt(v,2)+" Ω";
    const results=[["Resistance",...resistance.map(ohm)],["Power (ppm)",...light.map(t=>fmt(t[0],1))],["Loss",...light.map(t=>fmt(t[1],3)+"%")]];
    if(c!=="sheet"){
      for(let [title,n]of [["Vertical heat",2],["Contact heat",3]])
        results.push([title,...keys.map(k=>d.volume[k+"_"+c]?fmt(d.volume[k+"_"+c][n]*100,2)+"%":"—")]);
    }
    el("filmstats").innerHTML=results.map(v=>'<tr><th scope="row">'+v[0]+'</th><td>'+v[1]+'</td><td>'+v[2]+'</td></tr>').join("");
    const msg={sheet:"The resistance uses a 0.5 nm grid, with the same physical boundaries as the 1 nm voltage maps.",
      uniform:"The current spreads through a uniform 88 nm film.",graded:"The top is 50% more resistive than the bottom. A 2 nm grid resolves the film.",
      fine:"Graded film with 1 nm spacing near the surface and edges, and 2 nm in the interior.",
      transfer100:"Additional resistance is assigned to each contact. The assumed transfer length is 100 nm.",
      resistive:"The interface now accounts for almost all of the voltage drop. The pad area matters more than the sheet resistance."};
    str("lead-in",msg[c]+(!available?" Top contacts and cutoff 15 are available for the original and enlarged masks.":"")+
         (c==="sheet"?"":" The last two rows give the fractions of power dissipated by vertical flow in the film and by the contact interfaces."));
  }

  function compareGrade(){
    const pair=el('interface'),which=el('ratio')
    const rows=DB.wafer.grades
    const allowed=rows.some(v=>v[0]===which.value && v[1]===100)
    pair.lastElementChild.disabled=!allowed
    if(!allowed)pair.value="0"
    const [g,t,r0,r1,s0,s1]=rows.find(v=>v[0]===which.value && v[1]===+pair.value)
    const spans=[[r0,s0,'Neck below'],[r1,s1,'Neck above']]
    const scale=400
    el('slide').innerHTML=spans.map(([r,s,n])=>'<div><strong>'+n+'</strong><span>'+
      fmt(r,2)+' Ω</span><b style="width:'+r*100/scale+'%"><i style="width:'+(1-s)*100+'%"></i></b></div>').join("")
    let note=(g==='1.0'?'The material is uniform. ':g==='2/3'?'The top is more conductive. ':'The base is more conductive. ')+
        'The '+(r0>r1?'upper':'deeper')+' connection reduces resistance by '+fmt(Math.abs(r1-r0),2)+' Ω.'
    if(t)note+=' The interfaces account for '+fmt(s0*100,1)+'% and '+fmt(s1*100,1)+'% of the electrical power loss, respectively.'
    str("closer",note)
  }

  function wallSetup(){
    el('interface').onchange=el('ratio').onchange=compareGrade
    compareGrade()
    el('layer').innerHTML=Array.from({length:16},(_,i)=>'<option value="'+i+'">'+(i+1)+' · '+(5.5*i)+'–'+(5.5*i+5.5)+' nm</option>').join('')
    el('slope').onchange=wall
    el('wallh').onchange=wall
    el('height').oninput=()=>{el('layer').value=el('height').value;wall()}
    el('layer').onchange=()=>{el('height').value=el('layer').value;wall()}
    el('bands').innerHTML=Array.from({length:16},(_,i)=>'<button type="button" data-depth="'+i+'"><span>'+(i+1)+'</span><b><i></i></b></button>').join('')
    for(const button of el('bands').children)button.onclick=()=>{
      el('layer').value=button.dataset.depth
      el('height').value=button.dataset.depth
      wall()
    }
  }
  function wall(){
    const n=el("slope").value,d=DB.wafer.walls[n],i=+el("layer").value
    const b=d.offsets[i],a=128+16*b,m=256-a
    const setRect=(k,x,r)=>{
      const q=el(k)
      for(let [tag,v]of Object.entries({x:x,y:x,width:r,height:r}))q.setAttribute(tag,v)
    }
    setRect("nw",0,a);setRect("se",m,a);setRect("overlap",m,Math.max(0,2*a-256))
    str("delta",(b>0?"+":"")+b+" nm")
    const local=b>0?"The pieces overlap by "+(2*b)+" nm in both directions.":b<0?"The corners are separated. Each edge has receded by "+(-b)+" nm.":"The corners meet at a single point. There is no connection in this layer."
    str("joint-note",local)
    el('height').setAttribute("aria-valuetext",el('layer').selectedOptions[0].textContent)
    el('joint').setAttribute('aria-label','16 nm view, slice '+(i+1)+'. '+local)
    const flow=d.electrical.B.profile
    const frac=j=>flow?100*(flow[2*j]+flow[2*j+1]):0
    for(const v of el('bands').children){
       const j=Number(v.dataset.depth)
       v.setAttribute("aria-pressed",j===i?"true":"false")
       v.setAttribute("aria-label","Slice "+(j+1)+". "+(flow?fmt(frac(j),2)+"% of current":"Open circuit"))
       v.querySelector("i").style.width=bounded(frac(j)*5,100)+"%"
    }
    str("portion",flow?"Slice "+(i+1)+" carries "+fmt(frac(i),2)+"% of the net current across the entire cut.":"The circuit is open. There is no current to divide between the slices.")
    const can=!!d.light.A_11_inverse
    el('wallh').lastElementChild.disabled=!can
    if(!can&&el('wallh').value==="11")el('wallh').value="9"
    const h=el("wallh").value
    const ohm=x=>x===null?"Open":fmt(x,2)+" Ω"
    const sum=f=>f?fmt(100*f.slice(16).reduce((a,b)=>a+b),1)+"%":"—"
    const labels=["A","B"]
    const results=[["Resistance",...labels.map(l=>ohm(d.electrical[l].ohms))],
      ["Below 44 nm",...labels.map(l=>sum(d.electrical[l].profile))],
      ...["direct","inverse"].map(r=>[(r==="direct"?"Direct":"Inverse"),...labels.map(l=>fmt(d.light[l+"_"+h+"_"+r],1))])]
    const row=v=>'<tr><th scope="row">'+v[0]+'</th>'+v.slice(1).map(x=>'<td>'+x+'</td>').join('')+'</tr>'
    el("powers").innerHTML=results.map(row).join("")
    str("below",(flow?sum(flow)+" of B’s current crosses in the lower half. ":"B stays open at every depth. ")+
      "The wave calculation uses "+(2*h+1)+" × "+(2*h+1)+" modes.")
    str("shape-result",({
      plain:"Start with the original outline. Switch to a wider base. The top slice is identical, but B now has a path underneath.",
      foot:"Compare the first and last slices. The top matches the open drawing. Lower down a bridge closes the circuit.",
      full:"Moving each edge outward by 2 nm at every depth makes a bridge through the whole film.",
      bottom:"The entire crossing in B is below the middle of the film. Reverse the slope to move that crossing toward the contacts.",
      cap:"This profile has the same volume as the neck below. Here the crossing is in the upper half, where the material is more resistive."
    })[n])
    el("variants").innerHTML=d.variants.map(([dx,nz,q,r,u])=>row([dx+" nm",nz,q+" nm",ohm(r),u===null?"—":fmt(100*(1-u),1)+"%"])).join("")
  }
  function setup(){
    fieldSetup();pupilSetup();cameraSetup();cases();testControls();conductorControls();wallSetup();
    el("panel").onchange=()=>{cases();camera()};
    el("mode").onchange=e=>{location.hash=e.target.value};
    for(let k of ["index","solver","order"])el(k).onchange=mesh;
    for(let k of ["fit","budget","readout"])el(k).onchange=camera;
    ready=true;
  }
  function show(which){
    if(!ready)setup();
    pause();
    str("question",titles[which][0]);str("lead",titles[which][1]);
    el("mode").value=which;
    el("field").hidden=which!=="wafer";el("mesh").hidden=which!=="mesh";el("camera").hidden=which!=="camera";el("pupil").hidden=which!=="pupil";
    if(which==="wafer")draw();
    if(which==="mesh")mesh();
    if(which==="pupil")renderPhoto();
    if(which==="camera")camera();
    for(let code of ["print","transfer","noise","conductor","wall"])el(code).hidden=which!==code;
    if(which==="print")printView();
    if(which==="transfer")transfer();
    if(which==="conductor")conductor();
    if(which==="wall")wall();
    if(which==="noise"){oneFrame();compareNoise()}
  }
  return {show,pause};
})();
