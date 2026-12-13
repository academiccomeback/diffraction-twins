"use strict";
const findEdits=(()=>{
  let library,source,rival,first,other,open=true,scene;
  const sideOf=s=>s.side?"B":"A";
  function sample(s){
    const bits=library.mask(s),cell=22;
    let out="";
    for(let i=0;i<bits.length;i++){
      const x=cell*(i%6),y=cell*Math.floor(i/6);
      out+=rect(x+1,y+1,cell-2,cell-2,bits[i]?colors[s.side]:"#253644",2.3);
      if(s.edits.includes(i))out+=circle(x+11,y+11,7,light)+circle(x+11,y+11,5,"#101b25");
    }
    return svg(132,198,out,"Circuit "+sideOf(s)+", changed cells "+(s.edits.join(", ")||"none"));
  }
  function title(s){return "Circuit "+sideOf(s)+" · "+s.edits.length+(s.edits.length===1?" edit":" edits")}
  function summary(s){return s.edits.length?(s.edits.length===1?"Cell ":"Cells ")+s.edits.join(" · "):"No cells changed"}
  function panel(i,s){
    $(i+"Title").textContent=title(s);$(i).innerHTML=sample(s);$(i+"Copy").textContent=summary(s);
  }
  function field(data){
    const zmax=Math.log1p(Math.max(...data)*2);
    let t="";
    data.forEach((v,j)=>{
      const x=(stops.length-1)*Math.log1p(Math.max(v,0)*2)/zmax;
      const k=Math.min(stops.length-2,Math.floor(x));
      const color=stops[k].map((ch,i)=>Math.round(ch+(stops[k+1][i]-ch)*(x-k)));
      t+=rect(14*(j%11)+.4,14*Math.floor(j/11)+.4,13.2,13.2,"rgb("+color.join(",")+")",1.2);
    });
    $("received").innerHTML=svg(154,238,t,"Power measurements on an 11 by 17 frequency grid");
  }
  function left(){
    if(open){panel("given",source);$("reveal").textContent="Hide";return}
    $("givenTitle").textContent="Source hidden";$("givenCopy").textContent="One to three changes";
    $("given").innerHTML='<div class="hiddenMask">?</div>';
    $("reveal").textContent="Reveal";
  }
  function update(){
    left();
    const tieExample=scene==="clean"||scene==="return";
    const t=tieExample?0:+$("adversary").value/100;
    const observed=Recovery.mix(first,other,t);
    field(observed);
    const {hits,error}=library.match(observed);
    $("mixControls").hidden=tieExample;$("sameStory").hidden=!tieExample;
    $("rightKey").textContent=tieExample?"Identical reading":"Closest match";
    if(tieExample){
      panel("guess",rival);
      $("sameStory").textContent=scene==="clean"?"One observation fits both circuits.":"Four edits can hide the difference again.";
      $("diagStory").textContent=scene==="clean"?
        "The decoder finds two exact matches, one for each clean circuit. Neither the 187 samples nor any extra intensity samples can distinguish them.":
        "The circuit on the left still conducts and the one on the right stays open. The contacts still match. Their new diffraction patterns coincide with each other at every frequency.";
      $("diagNote").textContent=scene==="clean"?
        "Try the closest rivals to see how two lost cells break the ambiguity.":
        "These two four-change inputs lie outside the decoder’s three-change limit. Even its best candidate misses this pattern by "+fmt(error,3)+" RMS units. The two masks shown above are the actual inputs.";
      return;
    }
    if(hits.length===1)panel("guess",hits[0]);
    else{
      const clean=hits.every(h=>!h.edits.length);
      $("guessTitle").textContent=clean?"Clean · side unknown":"Tied observations";
      $("guess").innerHTML='<div class="bothMasks">'+sample(hits[0])+sample(hits[1])+'</div>';
      $("guessCopy").textContent=clean?"Both pristine masks":hits.map(h=>sideOf(h)+" / "+(h.edits.join(", ")||"clean")).join("   or   ");
    }
    const half=Recovery.rms(first,other)/2;
    $("errorTitle").textContent=Math.round(100*t)+"% toward the nearest rival";
    $("errNorm").textContent=fmt(Recovery.rms(first,observed),3);
    $("rivalHalf").textContent=fmt(half,3);
    $("diagStory").textContent=t===.5?
      "Both spectra fit equally well. This exact midpoint demonstrates why a strict error bound matters.":
      (t<.5?"The decoder recovers the source and every edit.":"The nearest pattern now belongs to the rival. The underlying source has not changed.")+
      " The nearest fit is "+fmt(error,3)+" RMS units from the received data.";
    $("diagNote").textContent="The decoder gets only the 187 numbers. It compares their inverse Fourier coefficients with 52,580 possibilities, including both clean labels. "+(scene==="closest"?
      "These rivals have the smallest separation of any two distinct patterns in the set. Below √2 RMS error, the decoder is guaranteed to recover any allowed observation.":
      "The slider targets this sample’s closest rival. Its midpoint can be higher than the worst-case threshold of √2 RMS units.");
  }
  function choose(){
    scene=$("scene").value;open=scene!=="blind";
    $("blinder").hidden=open;
    if(scene==="blind"){
      do{source=library.get(Math.floor(Math.random()*library.size))}while(!source.edits.length);
      rival=library.nearestOther(source);
    }else if(scene==="return"){
      source={side:0,edits:[2,3,27,32]};rival={side:1,edits:[20,21,45,50]};
    }else{
      const edits=scene==="clean"?[]:[0,47];
      source={side:0,edits};rival={side:1,edits};
    }
    first=Recovery.measure(library.mask(source));other=Recovery.measure(library.mask(rival));
    $("adversary").value=0;update();
  }
  $("scene").onchange=choose;$("again").onclick=choose;
  $("reveal").onclick=()=>{open=!open;left()};
  let ticket=0;
  $("adversary").oninput=()=>{
    cancelAnimationFrame(ticket);ticket=requestAnimationFrame(update);
  };
  all("[data-go]").forEach(b=>b.onclick=()=>{$("adversary").value=b.dataset.go;update()});
  return ()=>{
    if(!library){library=Recovery.create(DB.lab.plane);choose()}else update();
  }
})();
