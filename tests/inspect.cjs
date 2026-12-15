"use strict";
/* Repeat the offline readout over every mask, site and copy, independent of the DOM. */
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const base=path.join(__dirname,"..");
const app=require("../ui/inspect.js");
const engine=require("../ui/engine.js");
const html=fs.readFileSync(path.join(base,"output","experiment.html"),"utf8");
const db=JSON.parse(html.match(/<script type="application\/json" id="dataset">([^<]*)<\/script>/)[1]);
const source=fs.readFileSync(path.join(base,"ui","inspect.js"),"utf8");
assert(html.includes(source.trim()));
assert(!html.includes("/*INSPECT*/"));
const data=db.inspection;
const load=name=>JSON.parse(fs.readFileSync(path.join(base,"results","coupon",name+".json"),"utf8"));
assert.deepEqual(data.panelTrials,load("panel").rows);
assert.deepEqual(data.singleTrials,load("scalar").rows.filter(x=>[1e6,1e7].includes(x.clean_axial_count)));
assert.deepEqual(data.waveTrials,load("vector").rows.filter(x=>x.train_h===13&&x.test_h===13));
const t=25*Math.acos(1/16)/(2*Math.PI)-6;
const points=[[1/12,0,0],[0,1/12,0],[1/12,1/12,0],[1/12,-1/12,0]];
const off=[Math.atan2(1155,1292)/(2*Math.PI),Math.atan2(-92,2115)/(2*Math.PI),0];
const phases={motif:[off,...points],panel:[[t,71*t,0],...points,[.1,0,0],[0,.1,0]]};
const masks=[db.lab.plane.on,db.lab.plane.off];
for(const mode of ["motif","panel"]){
  const n=mode==="panel"?9:1;
  assert.equal(data[mode].length,1+108*n);
  for(const [b,s] of masks.entries()){
    for(let i=-1;i<54;i++)for(let r=0;r<(i<0?1:n);r++){
      const j=app.label(mode,b,i,r);
      assert.deepEqual(app.recover(mode,j),i<0?null:{b,site:i,copy:r});
      const coords=[];
      for(let l=0;l<n;l++)for(let k=0;k<54;k++){
        if((s[k]==="#")!==(k===i&&l===r))coords.push([k%6+12*(l%3),Math.floor(k/6)+12*Math.floor(l/3),0]);
      }
      phases[mode].forEach((p,m)=>{
        const val=engine.power(coords,p)/(n*n);
        assert(Math.abs(val-data[mode][j][m])<1e-9,[mode,j,m,val].join(" "));
      });
      for(let q=0;q<3;q++){
        const got=app.decode(data,mode,q,80,j);
        assert.equal(got.best,0);
        const expect=(mode==="panel"&&q===1&&j)?Array.from({length:9},(_,k)=>j-r+k):[j];
        assert.deepEqual(got.ties,expect);
      }
    }
  }
}
for(const h of [79,80,81]){
  const counts=app.trials(data,"wave",0,h);
  for(let q=0;q<3;q++){
    let good=0,fa=0;
    for(let i=0;i<110;i++){
      const row=app.decode(data,"wave",q,h,i);
      assert.equal(row.ties.length,1);
      if(i>0&&i<109)good+=Number(row.ties[0]===i);
      else fa+=Number(![0,109].includes(row.ties[0]));
    }
    assert.equal(good,counts[q].edit_correct);
    assert.equal(fa,counts[q].clean_false_alarms);
  }
}
for(const [mode,budgets,stresses] of [
  ["panel",[1e6,1e7,1e8],[0]],["motif",[1e6,1e7],[0,.25,.5,1,2,4]],["wave",[0,1e7,1e8,1e9],[79,80,81]]]){
  for(const v of budgets)for(const e of stresses) {
    const a=app.trials(data,mode,v,e);
    assert.equal(a.length,3);
    for(const entry of a)assert.equal(entry.edits,(mode==="panel"?972:108)*(v?2048:1));
  }
}
console.log("Checked offline scalar readouts for 109 and 973 outcomes, nine wave decodes over 110 inputs and all trial selectors.");
