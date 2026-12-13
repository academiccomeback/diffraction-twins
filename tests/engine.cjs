"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path");
const base=path.join(__dirname,"..");
const lab=require(path.join(base,"ui","engine.js"));
const html=fs.readFileSync(path.join(base,"output","experiment.html"),"utf8");
const db=JSON.parse(html.match(/<script type="application\/json" id="dataset">([^<]*)<\/script>/)[1]);
assert(html.includes(fs.readFileSync(path.join(base,"ui","engine.js"),"utf8").trim()));
assert(!html.includes("/*APP*/")&&!html.includes("/*PAGES*/"));
assert.equal(db.atlas.length,262);
let tests=0;
for(const [label,item] of [...Object.entries(db.lab),...db.atlas.map((it,j)=>["atlas"+j,it])]){
  const d=item.shape,mask=[lab.read(item.on),lab.read(item.off)];
  assert(lab.trace(d,mask[0]).length>0);
  assert.equal(lab.trace(d,mask[1]).length,0);
  if("corners" in item)assert.equal(!!lab.trace(d,mask[1],true).length,item.corners);
  const signatures=(kind,arms)=>mask.map(b=>lab.histogram(lab.optical(d,b,kind,arms)));
  assert.equal(lab.compare(...signatures("normal",false)).changed,0);
  assert.notEqual(lab.compare(...signatures("invert",false)).changed,0);
  assert.notEqual(lab.compare(...signatures("pin",false)).changed,0);
  const probe=db.detectors[label];
  for(const [j,b] of mask.entries()){
    if(probe){
      const answer=lab.codes(d,b,probe),freq={};
      const expected=probe[j?"B":"A"];
      assert.equal(answer.value,expected.power);
      for(const v of answer.flips)freq[v]=(freq[v]||0)+1;
      assert.deepEqual(freq,expected.one);
    }
    if(item.kappa>1&&item.lam>1){
      for(let i=0;i<b.length;i++){
        const m=b.slice();m[i]^=1;
        assert.equal(!!lab.trace(d,m).length,!j);
        if(j&&item.corner_robust)assert(!lab.trace(d,m,true).length);
        if(!j&&item.xy_cost>1&&item.xz_cost>1){
          assert(!lab.trace(d,m,false,"xy").length);
          assert(!lab.trace(d,m,false,"xz").length);
        }
        tests++;
      }
    }
    if(label.startsWith("atlas"))continue;
    const field=lab.optical(d,b,"normal",false);
    for(const z of [0,.125]){
      const n=42,image=lab.raster(field,z,n);
      for(const [x,y] of [[6,7],[0,6],[18,25],[11,5],[21,21],[37,28]]){
        const direct=lab.power(field.pts,[x/n-.5,y/n-.5,z]);
        assert(Math.abs(image[y*n+x]-direct)<1.e-6);
      }
    }
    const [fine,lift]=lab.tiled(d,b);
    assert.equal(!!lab.trace(fine,lift,true).length,!j);
    const r=lab.readBits(b,b.length);assert.equal(r.remainder,0n);assert.deepEqual(r.recovered,b);
  }
  if(!label.startsWith("atlas")&&label!=="long")
    assert.equal(lab.compare(...signatures("normal",true)).changed,0);
}
console.log("All",db.atlas.length,"atlas pairs and",tests,"single flips verified in the offline engine.");
