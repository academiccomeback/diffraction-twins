"use strict";
/* Check the numerical displays against the archived raw tables. */
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const base=path.join(__dirname,".."),root=path.join(base,"results","wafer");
const read=f=>fs.readFileSync(path.join(root,f));
const html=fs.readFileSync(path.join(base,"output","experiment.html"),"utf8");
const db=JSON.parse(html.match(/<script type="application\/json" id="dataset">([^<]*)<\/script>/)[1]);
const wafer=db.wafer;
for(const file of ["wafer.js","wafer.html","wafer.css"]){
  const ui=fs.readFileSync(path.join(base,"ui",file),"utf8").replaceAll("\r\n","\n").trim();
  assert(html.includes(ui));
}
assert(!/TEST UI ONLY|NOT DATA|\/\*WAFER\*\//.test(html));
const complex=Buffer.from(wafer.layers,"base64");
assert.equal(complex.length,1440000);
assert.deepEqual(complex,read("fields.bin"));
for(let i=0;i<complex.length;i+=8)assert(Math.hypot(complex.readFloatLE(i),complex.readFloatLE(i+4))<3.2);
const sensor=Buffer.from(wafer.pupil.light,"base64"),pupil=read("pupil.bin");
assert.equal(sensor.length,365*365*4);
const ctrl=JSON.parse(read("controls.json"));
assert.equal(wafer.pupil.peak,ctrl.central.coherent_fraction);
assert.deepEqual(wafer.pupil.fraction,ctrl.fractions);
let full=0,blocked=0;
for(let y=0;y<365;y++)for(let x=0;x<365;x++){
  const i=8*(730*y+x),p=sensor.readFloatLE(4*(365*y+x));
  const m=[0,4,2920,2924].reduce((s,j)=>s+pupil.readFloatLE(i+j),0)*.25;
  assert.equal(Math.fround(m*(632.8/144000)**2),p);
  if(x%2===0&&y%2===0&&p*1e9*.6*.4412>=11121){
    full++;if(Math.max(Math.abs(x-182),Math.abs(y-182))*632.8/144000>=.30)blocked++;
  }
}
assert.equal(full,146);assert.equal(blocked,0);
const yee=JSON.parse(read("periodic.json"));
function csv(file){
  const [header,...body]=read(file).toString().trim().split(/\r?\n/);
  const keys=header.split(",");
  return body.map(row=>{
    const loc=row.indexOf(',"');
    const values=loc>=0?[...row.slice(0,loc).split(","),row.slice(loc+2,-1)]:row.split(",");
    assert.equal(values.length,keys.length);
    return Object.fromEntries(keys.map((k,i)=>[k,values[i]]));
  });
}
const sets={direct:csv("wafer.csv"),inverse:csv("wafer_li.csv")};
const rows=new Set();
for(const [m,method,n,A,B] of wafer.waves){
  rows.add([m,method,n].join("/"));
  for(const [i,v] of [A,B].entries()){
    let outputs;
    if(method==="yee"){
      const dx=n===6.667?20/3:n;
      outputs=yee[m+"AB"[i]+"_"+dx.toFixed(5)].outputs.map(a=>a.at(-1).monitor);
    }else{
      outputs=sets[method].filter(r=>+r.h===n&&+r.label===109*i&&
        r.condition===(m==='n'?'nominal':'silica')).map(r=>Array.from({length:8},(_,j)=>+r['R'+(1+j)]));
    }
    assert.equal(v.length,8);
    assert.equal(outputs.length,2);
    for(let j=0;j<8;j++)assert(Math.abs(v[j]-(outputs[0][j]+outputs[1][j])*5e5)<5.1e-6);
  }
}
assert.equal(rows.size,34);
const cases=new Set();
for(const r of csv("camera.csv")){
  let n=+r.photons;
  if(r.test.endsWith("-area"))n=Math.round(n*ctrl.fractions[r.profile]);
  const k=[r.test,n,r.readout,r.layout].join("/");
  if(!Object.hasOwn(wafer.camera,k))continue;
  const mat=JSON.parse(r.confusion);
  assert.equal(mat.length,9);
  assert.deepEqual(wafer.camera[k],mat);
  for(const row of mat)assert.equal(row.reduce((a,b)=>a+b,0),8192);
  assert.equal(mat.reduce((s,row,i)=>s+row[i],0),+r.correct);
  cases.add(k);
}
assert.equal(cases.size,1088);
assert.equal(Object.keys(wafer.camera).length,cases.size);
const edge=JSON.parse(read("edges.json"));
assert.deepEqual(wafer.prints,Object.fromEntries(Object.entries(edge).map(([k,v])=>[k,v.data])));
const bank=JSON.parse(read("challenge.json"));
assert.deepEqual(wafer.settings,Array.from({length:8},(_,i)=>bank["stress"+(i+1)+"_cleanA"].setting));
assert.equal(Object.keys(wafer.challenge).length,704);
const checked=new Set();
for(const r of csv("challenge.csv")){
  const k=[r.test,r.incident_total,r.readout,r.layout].join("/");
  const a=JSON.parse(r.confusion);
  assert.equal(a.length,9);
  assert.equal(+r.total,73728);
  const hit=a.reduce((s,b,i)=>s+b[i],0);
  assert.equal(hit,+r.correct);
  assert.equal(wafer.challenge[k],hit);
  checked.add(k);
}
assert.equal(checked.size,704);
const extra=new Set();
for(const r of csv("refine.csv")){
  const k=[r.test,r.incident_total,r.readout,r.layout,r.library].join("/");
  const a=JSON.parse(r.confusion);
  assert.equal(a.length,9);
  assert.equal(+r.total,73728);
  const hit=a.reduce((s,b,i)=>s+b[i],0);
  assert.equal(hit,+r.correct);
  assert.equal(wafer.refined[k],hit);
  extra.add(k);
}
assert.equal(extra.size,1248);
assert.equal(Object.keys(wafer.refined).length,1248);
console.log("Verified field and pupil maps, 34 wave rows, 1,088 camera matrices, four print rasters and 1,952 transfer scores.");

const shot=JSON.parse(read("one.json"));
assert.deepEqual(wafer.shot,shot);
const diag=JSON.parse(read("trace.json"));
assert.deepEqual(wafer.photons,diag.beam10.signal.means);
for(const r of csv("ablation.csv"))assert.equal(wafer.noise[[r.test,r.readout,r.layout].join("/")],+r.correct);
const voltage=JSON.parse(read("voltage.json")),zlib=require("node:zlib");
for(const [k,v]of Object.entries(voltage)){
  const map=zlib.inflateSync(Buffer.from(v.voltage,"base64"));
  const pack=Buffer.from(wafer.voltage[k],"base64");
  let j=0;
  for(let i=0;i<pack.length;i+=2){
    assert(pack[i]>0);
    for(let n=0;n<pack[i];n++){
      let value=map.readFloatLE(j*4);
      if(value<0)assert.equal(pack[i+1],-value-1)
      else assert(Math.abs(253*value+2-pack[i+1])<=.50001);
      j++;
    }
  }
  assert.equal(j,640*940)
}
assert.deepEqual(wafer.paths,[[64,25],[64,54],[64,64]]);
const sections=JSON.parse(read("planes.json"));
assert.equal(Object.keys(wafer.sections).length,15);
for(const [k,v]of Object.entries(sections)){
  const frames=wafer.sections[k];
  assert.deepEqual(frames.depth,v.depth_nm);
  for(const name of ["top","middle","base","xz"]){
    const map=zlib.inflateSync(Buffer.from(v[name],"base64"));
    const pack=Buffer.from(frames[name],"base64");
    let j=0;
    for(let i=0;i<pack.length;i+=2){
      assert(pack[i]>0);
      for(let n=0;n<pack[i];n++){
        const q=map.readUInt16LE(2*j++);
        assert.equal(pack[i+1],q<2?q:2+Math.round((q-2)*253/65533));
      }
    }
    assert.equal(j,640*(name==="xz"?88:940));
  }
}
for(const row of JSON.parse(read("sheet.json"))){
  if(row.spacing_nm===.5)assert.equal(wafer.sheets[row.form+"_"+row.label],row.ohms)
}
for(const row of csv("volume.csv")){
  if(+row.level_nm>2)continue;
  const tag=[row.form,row.label,+row.level_nm===1?"fine":row.contact].join("_");
  assert.deepEqual(wafer.volume[tag],[+row.ohms,+row.horizontal,+row.vertical,+row.contacts]);
}
const raw=csv("conductor.csv");
assert.equal(Object.keys(wafer.optical).length,88);
for(const [tag,values]of Object.entries(wafer.optical)){
  const group=raw.filter(r=>r.form===r.name&&tag===[r.form,r.label,r.h,r.rule].join("_"));
  assert.equal(group.length,2);
  const [x,y]=group;
  assert(Math.abs(values[0]-(+x.R2 + +y.R2)*5e5)<1e-9);
  assert(Math.abs(values[1]-(+x.absorbed + +y.absorbed)*50)<1e-9);
}
console.log("Verified the exposed frame, replay stages, ten sheet maps, sixty voltage sections, top contacts and 88 optical settings.");

assert.equal(Object.keys(wafer.walls).length,5);
let totals=[0,0];
for(const {inputs:p,results:r}of JSON.parse(read("sidewall_electrical.json"))){
   const u=wafer.walls[p.name];
   if(p.layers===16&&p.dx===2&&p.nz===32){
     assert.deepEqual(u.offsets,r.offsets);
     assert.deepEqual(u.electrical[p.label],{ohms:r.ohms,profile:r.cut||null});
     if(r.cut){
       for(let j=0;j<32;j+=2)assert(r.cut[j]+r.cut[j+1]>=0&&r.cut[j]+r.cut[j+1]<.2)
     }
     totals[0]++;
   }
   if(p.label==="B"){
     let m=u.variants.filter(a=>a[0]===p.dx&&a[1]===p.nz&&a[2]===p.quantum)
     assert.deepEqual(m,[[p.dx,p.nz,p.quantum,r.ohms,r.upper??null]]);
   }
}
for(const {inputs:p,results:r}of JSON.parse(read("sidewall_light.json"))){
   if(!p.quantum)continue;
   const u=wafer.walls[p.name],v=u.light[p.label+"_"+p.h+"_"+p.rule];
   assert.deepEqual(u.offsets,r.offsets);
   assert(Math.abs((r.orders[0][1]+r.orders[1][1])*5.e5-v)<1.e-8);
   totals[1]++;
}
assert.deepEqual(totals,[10,48]);
console.log("Current by depth, wall refinements and simulated readings for five wall profiles match the tables.");
const gset=JSON.parse(read("sidewall_grade.json")).concat(JSON.parse(read("sidewall_electrical.json")));
assert.equal(wafer.grades.length,10);
assert(wafer.grades.every(r=>r[2]<=400&&r[3]<=400));
for(const [q,t,a,b,x,y]of wafer.grades){
 const g=q==="2/3"?-1/3:+q-1;
 for(const [name,res,s] of [["bottom",a,x],["cap",b,y]]){
   const ref=gset.filter(({inputs:p})=>p.name===name&&p.label==="B"&&p.layers===16&&p.nz===32&&p.dx===2&&
                     (p.transfer_nm||0)===t&&Math.abs((p.grade??.5)-g)<1e-8);
   assert.equal(ref.length,1);
   assert.equal(ref[0].results.ohms,res);
   assert.equal(ref[0].results.interface??null,s);
 }
}
assert.equal(new Set(wafer.grades.map(v=>v.slice(0,2).join('/'))).size,10);
console.log("Verified all ten pairs with matched conductor volumes.");
