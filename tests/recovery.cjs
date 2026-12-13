"use strict";
// The browser decoder gets a simulated measurement, never an edit vector.
const assert=require("node:assert/strict");
const path=require("node:path"),fs=require("node:fs");
const base=path.join(__dirname,"..");
const core=require("../ui/engine.js"),wave=require("../ui/recover.js");
const html=fs.readFileSync(path.join(base,"output/experiment.html"),"utf8");
for(const file of ["recover.js","find.js"])assert(html.includes(fs.readFileSync(path.join(base,"ui",file),"utf8").trim()));
const {plane}=JSON.parse(html.match(/<script type="application\/json" id="dataset">([^<]*)<\/script>/)[1]).lab;
const test=wave.create(plane),full=process.argv.includes("--full");
const hs=new Set();
let classified=0;
for(let i=0;i<test.size;i++){
  const label=test.get(i),bits=test.mask(label);
  const independent=core.histogram(core.optical(plane.shape,bits,"normal",false)).slice(93);
  assert.deepEqual(Array.from(test.histogram(i)),Array.from(independent));
  const key=String.fromCharCode(...independent);
  if(label.edits.length)assert(!hs.has(key));
  hs.add(key);
  if(full||!label.edits.length||i%379===0){
    const spectrum=wave.measure(bits);
    const {hits,error}=test.match(spectrum);
    assert(hits.some(u=>JSON.stringify(u)===JSON.stringify(label)));
    assert.equal(hits.length,label.edits.length?1:2);assert(error<1e-8);classified++;
  }
  if(i&&i%10000===0)console.log("Checked",i,"catalog entries.");
}
assert.equal(hs.size,52579);
const a=wave.measure(test.mask({side:0,edits:[0,47]}));
const b=wave.measure(test.mask({side:1,edits:[0,47]}));
assert(Math.abs(wave.rms(a,b)-Math.sqrt(8))<1e-9);
for(let i=0;i<=100;i++){
  const m=wave.mix(a,b,i/100);
  const result=test.match(m);
  assert.deepEqual(result.hits.map(h=>h.side),i===50?[0,1]:[+(i>50)]);
  assert(result.hits.every(h=>String(h.edits)==="0,47"));
  assert(Math.abs(result.error-Math.min(i,100-i)/100*Math.sqrt(8))<1e-8);
}
const aa=test.mask({side:0,edits:[2,3,27,32]}),bb=test.mask({side:1,edits:[20,21,45,50]});
assert.notEqual(core.trace(plane.shape,aa).length,0);
assert.equal(core.trace(plane.shape,bb).length,0);
assert(wave.rms(wave.measure(aa),wave.measure(bb))<1e-9);
assert(test.match(wave.measure(aa)).error>7);
console.log("52,580 labeled inputs, 52,579 distinct outcomes,",classified,"blind classifications, 101 mixtures, four-edit return verified.");
