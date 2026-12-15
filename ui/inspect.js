"use strict";
/* The offline reader uses rounded display copies of the stored powers.
   The exact arithmetic and kernel results live in the companion source. */
const Inspection = (() => {
  const axes = ["Horizontal", "Vertical", "Diagonal +", "Diagonal −"];
  const offsets = ["(1, 0)", "(0, 1)", "(1, 1)", "(1, −1)", "(−1, 0)", "(0, −1)", "(−1, −1)", "(−1, 1)"];
  const controls = {
    panel: {title:"Which copy changed?", sub:"Move a fault between copies. Watch which measurements can tell them apart.",
      names:["One tilt","Four orders","Six spots"], channels:[[0],[1,2,3,4],[1,2,3,4,5,6]],
      budget:[1e6,1e7,1e8], foot:"Pages 29–30 · A finite array, one fault total. Full recovery requires the original mask, local site and copy."},
    motif: {title:"How few readings are enough?", sub:"Move the edit between adjacent squares and compare their signatures.",
      names:["One tilt","Two axes","Four spots"], channels:[[0],[1,2],[1,2,3,4]],
      budget:[1e6,1e7], foot:"Pages 27–28 · One isolated motif. Full recovery requires the original mask and the location of the change."},
    wave: {title:"Can the clean twins look different?", sub:"Compare the reflected light from two repeated patterns with finite thickness.",
      names:["Two spots","Four spots","Eight spots"], channels:[[0,1],[0,1,2,3],[0,1,2,3,4,5,6,7]],
      budget:[0,1e7,1e8,1e9], foot:"Page 31 · Numerical wave model. Every supercell carries the same change. No physical sample was measured."}
  };
  function label(mode,b,site,copy) {
    if(site<0) return mode==="wave" && b ? 109 : 0;
    const code=54*b+site;
    return mode==="panel" ? 1+9*code+copy : 1+code;
  }
  function recover(mode,index) {
    if(index===0 || mode==="wave" && index===109) return null;
    const base=mode==="panel" ? Math.floor((index-1)/9) : index-1;
    return {b:Math.floor(base/54),site:base%54,copy:mode==="panel"?(index-1)%9:0};
  }
  function cost(mode,x,model,cols) {
    if(mode==="wave") {
      // Negative Poisson log likelihood for expected input, up to a common term.
      let v=0;
      for(const j of cols) v+=model[j]-x[j]*Math.log(model[j]);
      return v;
    }
    let v=0;
    for(const j of cols) v=Math.max(v,Math.abs(model[j]-x[j]));
    return v;
  }
  function decode(db,mode,choice,height,index) {
    const wave=mode==="wave", cols=controls[mode].channels[choice];
    const lib=wave?db.reflected[80]:db[mode];
    const observation=wave?db.reflected[height][index]:lib[index];
    let best=Infinity,ties=[];
    for(let i=0;i<lib.length;i++){
      const v=cost(mode,observation,lib[i],cols);
      if(v<best){best=v;ties=[i]}
      else if(v===best)ties.push(i);
    }
    return {cols,observation,ties,best};
  }
  function trials(db,mode,budget,stress) {
    if(mode==="panel")return db.panelTrials.filter(r=>Number(r.expected_clean_count)===budget);
    if(mode==="motif"){
      const row=db.singleTrials.find(r=>r.clean_axial_count===budget&&r.edge_sigma_nm===stress);
      return [row.isolated_single,row.axes,row.four_equal_count];
    }
    const row=db.waveTrials.find(r=>Number(r.incident)===budget&&r.height_nm===stress);
    return [row.axes,row.four,row.eight];
  }
  const ids = {panel:1,motif:1,wave:0};
  const coords=(s,width)=>"("+s%width+", "+Math.floor(s/width)+")";
  const siteName=i=>coords(i,6), repeatName=i=>coords(i,3);
  const byId=id=>document.getElementById("ix-"+id);
  const one=(i,title,name)=>'<button type="button" data-'+name+'="'+i+'">'+title+'</button>';
  const format=(x,n=2)=>Number(x).toLocaleString('en-US',{maximumFractionDigits:n,minimumFractionDigits:n});
  const buttons=(a,i)=>Array.from(a).forEach((b,j)=>b.setAttribute("aria-pressed",String(i===j)));
  function init() {
    const data=DB.inspection;
    const masks=[DB.lab.plane.on,DB.lab.plane.off];
    let mode="panel",site=14,copy=0,source=0,choice=1;
    const here=()=>masks[source];
    const pos=()=>label(mode,source,site,copy);
    const budget=()=>+byId("budget").value;
    const height=()=>mode==="wave"?+byId("test").value:80;
    const small=()=>mode==="motif";
    const wave=()=>mode==="wave";
    function marker(){
      return source?"B":"A";
    }
    function target() {
      const mask=here();
      const mark=site<0?"Clean":mask[site]==="#"?"Remove":"Add";
      byId("status").textContent=marker()+"  ·  "+(site<0?"Pristine":mark+" "+siteName(site));
      byId("clear").disabled=site<0;
      byId("location").textContent=mode==="panel"?
        (site<0?"The nine copies are all pristine.":"Copy "+repeatName(copy)+"  ·  "+((site%6)+12*(copy%3))+" cells right and "+(Math.floor(site/6)+12*Math.floor(copy/3))+" down from the origin."):
        wave()?"12 × 12 supercell  ·  "+height()+" nm relief  ·  633 nm light":"6 × 9 sites  ·  100 nm pitch  ·  One isolated motif";
      byId("mask").classList.toggle("ix-b",!!source);
      for(const [i,b] of [...byId("mask").children].entries()){
        const filled=mask[i]==="#";
        b.classList.toggle("is-present",filled!==(site===i));
        b.setAttribute("aria-pressed",String(i===site));
        const text=(filled?"Remove":"Add")+" "+siteName(i);
        b.setAttribute("aria-label",text);
        b.title=text;
        b.tabIndex=i===(site<0?0:site)?0:-1;
      }
      buttons(document.querySelectorAll("[data-twin]"),source);
      buttons(byId("sensor").children,choice);
      byId("array").classList.toggle("ix-b",!!source);
      if(mode==="panel") {
        const swatch=source?"#63e1cf":"#ffb979";
        [...byId("array").children].forEach((b,r)=>{
          const current=r===copy&&site>=0;
          const g=[...mask].map((a,j)=>{
            const changed=current && site===j;
            const fill=(a==="#")!==changed?swatch:"#243541";
            return '<rect x="'+(j%6*5+1)+'" y="'+(Math.floor(j/6)*5+1)+'" width="4.2" height="4.2" rx=".5" fill="'+fill+'"/>';
          }).join("");
          const ring=current?'<circle cx="'+(site%6*5+3.1)+'" cy="'+(Math.floor(site/6)*5+3.1)+'" r="3.0" fill="none" stroke="white" stroke-width="1.4"/>':"";
          b.innerHTML='<svg viewBox="-2 -2 35 50" aria-hidden="true">'+g+ring+'</svg>';
          b.setAttribute("aria-pressed",String(current));
          b.disabled=site<0;
        });
      } else {
        const z=byId("info");
        if(wave()) {
          const [a,b]=[0,109].map(k=>data.reflected[height()][k][1]*1e6);
          z.innerHTML='<div class="ix-kicker">Unedited pair</div><div class="ix-compare">'+
            [a,b].map((v,j)=>'<div><span>'+("AB"[j])+'</span> '+format(v,1)+'<i style="width:'+100*v/Math.max(a,b)+'%"></i></div>').join("")+
            '</div><p>Reflected parts per million in order (0, 1). Even the clean patterns differ.</p>';
        } else {
          const margin=[Math.abs(data.motif[63][0]-data.motif[52][0]),9-5*Math.sqrt(3),Math.sqrt(3)-1][choice];
          z.innerHTML='<div class="ix-kicker">Minimum gap</div><strong>'+format(margin,5)+'</strong><p>Every reading can be wrong by less than <b>'+format(Math.floor(margin*5e4)/1e5,5)+'</b> units and still guarantee the right answer.</p>';
        }
      }
    }
    function sensor(){
      const {observation:obs,cols,ties}=decode(data,mode,choice,height(),pos());
      const initial=wave()?data.reflected[height()][source?109:0]:data[mode][0];
      const name=wave()?offsets:["Tilted",...axes,"Horizontal 1/10","Vertical 1/10"];
      const active=cols.map(j=>obs[j]);
      const max=Math.max(...active,...cols.map(j=>initial[j]));
      const scale=wave()?1e6:1;
      const decimals=wave()?2:choice===0?6:4;
      const rows=cols.map(j=>{
        const x=obs[j], base=initial[j], d=(x-base)*scale;
        return '<div class="ix-value"><strong>'+name[j]+'</strong><div class="ix-gauge" aria-hidden="true">'+
          '<span style="width:'+x/max*99+'%"></span><i style="left:'+base/max*99+'%"></i></div>'+
          '<span>'+format(x*scale,decimals)+'</span><span class="'+(d>0?"up":d<0?"down":"")+'">'+(d>0?"+":"")+format(d,decimals)+'</span></div>';
      });
      const unit=wave()?"ppm reflected":small()?"reduced power":"power ÷ 81";
      byId("values").innerHTML='<div class="ix-value ix-head"><span>'+(wave()?"Order":"Direction")+'</span><span></span><span>'+unit+'</span><span>Change</span></div>'+
        rows.join("")+'<p class="ix-fine">The white mark is the pristine value for this source. '+(wave()?"The library assumes 80 nm.":"Values are rounded for display.")+'</p>';
      const y=recover(mode,ties[0]);
      const answer=byId("answer"),why=byId("why");
      const sourceText=y?("AB"[y.b]+"  ·  "+siteName(y.site)):"Clean";
      const correct=site<0?y===null:!!y&&y.b===source&&y.site===site;
      answer.classList.toggle("ix-warn",!correct);
      if(wave()){
        answer.textContent=(correct?"Recovered ":"Predicted ")+sourceText;
        why.textContent="At the expected powers of this "+height()+" nm specimen, the 80 nm library gives the "+(correct?"correct":"wrong")+" answer. "+
          (correct?"Try the height test with two spots.":"Try adding the opposite diffraction orders.");
      } else if(site<0){
        answer.textContent="Clean  ·  Either mask";
        why.textContent="The two original designs give the same reduced power at every direction. A change can make the source identifiable.";
      } else if(ties.length>1) {
        answer.textContent=sourceText+"  ·  "+ties.length+" copies tied";
        why.textContent="Each 12-cell translation is a whole number of turns at every grid order. Change the copy, then switch to six spots to see two new readings move.";
      } else if(mode==="panel") {
        answer.textContent=sourceText+"  ·  Copy "+repeatName(y.copy);
        why.textContent=choice===0?
          "This exact reading distinguishes all 973 answers. For two possible faults, the expected signals differ by just 2.42 counts at ten million clean counts.":
          "The extra directions are at one tenth of a turn per cell. Each copy step adds 72° beyond a full turn, enough to distinguish all three positions on each axis.";
      } else {
        answer.textContent=sourceText+"  ·  Unique at exact power";
        why.textContent=["This direction lies off the 12 × 12 grid. Its phases are specified exactly in the paper.",
          "These two directions maximize the minimum gap over all grid pairs. No one grid point distinguishes every change.",
          "The diagonals more than double the minimum gap. Compare the two neighboring deletions in the presets."][choice];
      }
    }
    function stats(){
      const c=controls[mode];
      const record=trials(data,mode,budget(),+byId("test").value);
      const panel=mode==="panel";
      const r=record[choice];
      const labelCount=panel?972:108;
      const n=r.edits/labelCount;
      byId("bars").innerHTML=record.map((z,j)=>{
        const v=100*(panel?z.joint_correct:z.edit_correct)/z.edits;
        return '<button class="ix-bar" data-layout="'+j+'" aria-pressed="'+(choice===j)+'"><span>'+c.names[j]+'</span>'+
          '<i><span style="width:'+v+'%"></span></i><strong>'+(v>99.995&&v<100?"&gt;99.99":format(v))+'%</strong></button>';
      }).join("");
      const fa=panel?r.false_alarms:r.clean_false_alarms;
      const nt=panel?r.clean:r.clean_count;
      const line=panel?"Source and local site alone were correct in "+format(100*r.local_correct/r.edits)+"% of edited trials. ":
        wave()?"The decoder used the 80 nm library at every height. ":"The template always has perfect edges. ";
      const lead=n===1?"One noiseless prediction per change. ":
        format(n,0)+" trials per change. ";
      byId("notes").innerHTML="<b>"+c.names[choice]+" · "+format(panel?r.joint_correct:r.edit_correct,0)+" of "+format(r.edits,0)+"</b><p>"+
        lead+line+"The decoder reported a fault in "+format(fa,0)+" of "+format(nt,0)+" clean trials.</p>";
      byId("limit").textContent=c.foot+" "+(wave()?
        "Trials use the height selected above. Incident photons and photons detected in a spot are different quantities.":
        "These are averages for all faults at the indicated expected clean count. The instrument above shows ideal powers before noise.");
    }
    function update(){target();sensor();stats()}
    function selectLayout(id){choice=id;ids[mode]=id;update()}
    function preset(id){
      const p=small()?[[0,14,0,1],[0,20,0,1],[0,15,0,2]]:
        wave()?[[0,51,0,0],[0,-1,0,0],[1,-1,0,0]]:
        [[0,14,0,1],[0,14,4,2],[1,3,8,0],[1,28,8,0]];
      [source,site,copy,choice]=p[id];
      if(wave())byId("test").value=id===0?79:80;
      if(!wave()&&!small()&&id>=2)byId("budget").value=1e7;
      selectLayout(choice);
    }
    function changeMode(){
      mode=byId("mode").value;
      const c=controls[mode];
      choice=ids[mode];
      site=wave()?51:14;
      source=0;copy=0;
      byId("question").textContent=c.title;
      byId("lede").textContent=c.sub;
      byId("sensor").innerHTML=c.names.map((name,i)=>one(i,name,"layout")).join("");
      byId("test-label").hidden=mode==="panel";
      byId("test-name").textContent=wave()?"Height (nm)":"Edge spread (nm)";
      byId("test").innerHTML=(wave()?[79,80,81]:[0,.25,.5,1,2,4]).map(z=>'<option>'+z+'</option>').join("");
      byId("budget-name").textContent=wave()?"Incident photons":"Expected clean counts";
      byId("budget").innerHTML=c.budget.map(z=>'<option value="'+z+'">'+(z===0?"No noise":z===1e9?"1 billion":z/1e6+" million")+'</option>').join("");
      byId("budget").value=wave()?0:small()?1e6:1e7;
      byId("copies").hidden=mode!=="panel";
      byId("info").hidden=mode==="panel";
      const presets=small()?["Remove X","Remove Z","Remove Y"]:wave()?["Height test","Clean A","Clean B"]:["Copy tie","Identify copy","Close pair 1","Close pair 2"];
      byId("presets").innerHTML=presets.map((text,i)=>one(i,text,"preset")).join("");
      const explain=mode==="panel"?
        "The nine motifs have origins (12i, 12j) for i and j from zero to two. The four exact orders are (1, 0), (0, 1), (1, 1) and (1, −1), divided by twelve. They see the local edit but every copy has the same phase. The two extra points are (1/10, 0) and (0, 1/10). For the six-point layout the exact minimum gap is (√3 − 1)/9. The single tilted point uses approximately (0.0011582154, 0.0822332923). Its closest pair is shown in the presets. Trials with only the four orders always resolve a copy tie by choosing the first copy.":
        small()?"The tilted point uses the phase steps (1292 + 1155i)/1733 and (2115 − 92i)/2117. The two axes are sampled at one twelfth of a cycle per cell. The two diagonals add (1, ±1)/12. X, Y and Z refer to the three examples in Figure 12. Edge displacement moves the middle 80% of each exposed segment by an independent centered Gaussian draw, clipped to ±9 nm for 100 nm pitch. The standard deviation is set before clipping.":
        "These are simulated vector wave reflections from a periodic grating. A 100 nm square pitch, 633 nm wavelength and lossless refractive indices 1.60 and 1.46 define the ridges and substrate in air. At normal incidence the reflected powers average two orthogonal incident polarizations. The retained modes run from −13 to 13 on each axis. A Poisson likelihood compares 110 predictions, including the two distinct clean reflections, to templates computed at 80 nm. Either clean prediction is scored as clean. The opposite orders can add information in this model.";
      const more=wave()?"The table of detector readings comes from a numerical calculation. It does not have a rigorous truncation bound.":
        "Scalar powers divide out the square-cell form factor. The photon simulation restores that factor, assumes unit collection weights, equalizes the sum of expected clean counts, then decodes the calibrated powers by maximum absolute difference. A single exact angle is sufficient in these examples, with no promise about precision in a real sensor.";
      byId("assumptions").innerHTML="<p>"+explain+"</p><p>"+more+" Coordinates start at zero at the upper left. Each direction or order is measured separately. The trial data are saved simulation results, with the same number of trials for each possible change.</p>";
      update();
    }
    byId("mask").innerHTML=Array.from({length:54},(_,i)=>one(i,"","pixel")).join("");
    byId("array").innerHTML=Array.from({length:9},(_,i)=>'<button data-repeat="'+i+'" aria-label="Copy '+repeatName(i)+'" title="Copy '+repeatName(i)+'"></button>').join("");
    byId("mode").onchange=changeMode;
    byId("test").onchange=update;
    byId("budget").onchange=stats;
    byId("mask").onkeydown=e=>{
      const i=+e.target.dataset.pixel;
      const key=e.key;
      const n={ArrowLeft:i%6?i-1:i,ArrowRight:i%6<5?i+1:i,ArrowUp:i>=6?i-6:i,ArrowDown:i<48?i+6:i,Home:0,End:53}[key];
      if(n===undefined)return;
      e.preventDefault();
      const next=byId("mask").children[n];
      e.target.tabIndex=-1;
      next.tabIndex=0;
      next.focus();
    };
    document.getElementById("inspect").addEventListener("click",e=>{
      const b=e.target.closest("button");
      if(!b)return;
      const d=b.dataset;
      if(d.layout!=null){
        const wasBar=b.matches(".ix-bar");
        selectLayout(+d.layout);
        if(wasBar)byId("bars").children[choice].focus({preventScroll:true});
        return;
      }
      if(d.preset!=null){preset(+d.preset);return}
      if(d.twin!=null)source=+d.twin;
      if(d.repeat!=null)copy=+d.repeat;
      if(d.pixel!=null)site=site===+d.pixel?-1:+d.pixel;
      if(b===byId("clear"))site=-1;
      update();
    });
    changeMode();
  }
  let ready=false;
  function show(){if(!ready){init();ready=true}}
  return {label,recover,decode,trials,show};
})();
if(typeof module!=="undefined"&&module.exports)module.exports=Inspection;
