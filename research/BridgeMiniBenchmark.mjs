// Artificial corpus; Lean 4.19.0, no mathlib required.
// Run with lean on PATH: node research/BridgeMiniBenchmark.mjs
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {join} from "node:path";
import {tmpdir} from "node:os";
import {spawnSync} from "node:child_process";

const check=(x,m)=>{if(!x)throw Error(m);};
// Ground Horn rules: [sequence of required atoms, resulting atom].
// Labels are computed separately; neither arm is given the label or proof.
const base=[
 [[0],1],[[1],2],[[2],3],[[3],8],[[5,6],8],[[12],8],
 [[4],5],[[6,7],9],[[8],9],[[9,13],14],
 [[10],11],[[11],10],[[11],12],[[15],13],
 [[16],17],[[17,18],14],[[19],6],[[6],19]
];
const noise=[
 ...Array.from({length:10},(_,i)=>[[20+i],30+i]),
 ...Array.from({length:8},(_,i)=>[[40+i],41+i]),
 ...Array.from({length:6},(_,i)=>[[30+i,50+i],i%2?8:9])
];
const cards=[...base,...noise].map(([pre,out],i)=>({pre,out,id:"r"+i}));
// Frozen inputs: cycles, conjunctions, missing middle facts, distractors,
// and harmless zero-step goals. No annotations say which are provable.
const tasks=[
 [[0],8],[[1],9],[[2],8],[[3],9],[[4,6],8],[[6,7],9],
 [[10],8],[[11,15],14],[[16,18],14],[[0,13],14],[[8],8],[[19,5],9],
 [[4],8],[[6],8],[[7],9],[[],8],[[16],14],[[18],14],
 [[0],14],[[15],14],[[20,30],9],[[41,19],9],[[6,50],9],[[3],5]
];
function oracle(seed,goal){
  // Exact conjunction semantics. The resulting least model is a countermodel
  // if the desired atom is absent; confirm the model satisfies every clause.
  const model=new Set(seed);
  for(let n=-1;n!==model.size;){
    n=model.size;
    for(const r of cards)if(r.pre.every(p=>model.has(p)))model.add(r.out);
  }
  check(seed.every(x=>model.has(x))&&cards.every(r=>!r.pre.every(x=>model.has(x))||model.has(r.out)),"Oracle model invalid");
  return {possible:model.has(goal),countermodel:model.has(goal)?null:[...model].sort((a,b)=>a-b)};
}
function retrieve(seed,goal){
  // Deliberately over-approximate: one reachable input is sufficient for the
  // filter, not for a proof. Do not compute the true Horn closure here.
  const may=new Set(seed);
  for(let n=-1;n!==may.size;){
    n=may.size;
    for(const r of cards)if(r.pre.some(p=>may.has(p)))may.add(r.out);
  }
  const need=new Set([goal]);
  const available=cards.filter(r=>r.pre.every(p=>may.has(p)));
  for(let n=-1;n!==need.size;){
    n=need.size;
    for(const r of available)if(need.has(r.out))r.pre.forEach(p=>need.add(p));
  }
  return available.filter(r=>need.has(r.out));
}
const ver=spawnSync("lean",["--version"],{encoding:"utf8",timeout:10000});
check(ver.status===0&&ver.stdout.includes("commit 6caaee842e94"),"Expected Lean 4.19.0 on PATH");
const dir=mkdtempSync(join(tmpdir(),"bridge-mini-"));
const modes=["full","goalHead","filtered"];
const rows=tasks.map(([seed,goal],i)=>({id:"Q"+i,seed,goal,...oracle(seed,goal),proofs:{},candidates:{}}));
try{
  for(const mode of modes){
    const lines=["import Lean","set_option maxHeartbeats 250000","set_option linter.unusedVariables false"];
    const proofLine=new Map();
    for(const [i,row] of rows.entries()){
      const chosen=mode==="full"?cards:mode==="goalHead"?cards.filter(c=>c.out===row.goal):retrieve(row.seed,row.goal);
      row.candidates[mode]=chosen.map(c=>c.id);
      const {seed,goal}=row;
      const ids=[...seed.map((_,j)=>"h"+j),...row.candidates[mode]];
      const name="case"+i;
      // Every theorem in both arms has the identical context, including every
      // library rule. Only the tactic's explicit candidate whitelist differs.
      lines.push("theorem "+name+" (A : Nat → Prop)");
      for(const c of cards)lines.push("    ("+c.id+" : "+[...c.pre,c.out].map(n=>"A "+n).join(" → ")+")");
      for(const [j,p] of seed.entries())lines.push("    (h"+j+" : A "+p+")");
      lines.push("    : A "+goal+" := by");
      lines.push("  solve_by_elim (config := { maxDepth := 10 }) only ["+ids.join(", ")+"]");
      proofLine.set(lines.length,i);
      lines.push("#print axioms "+name);
    }
    const path=join(dir,mode+".lean");writeFileSync(path,lines.join("\n")+"\n");
    const r=spawnSync("lean",[path],{encoding:"utf8",timeout:120000,maxBuffer:4000000});
    check([0,1].includes(r.status),"Lean process failed: "+(r.error||""));
    const out=r.stdout+"\n"+r.stderr;
    const fail=new Set();
    for(const line of out.split("\n")){
      if(!line.includes(": error:"))continue;
      const m=/:(\d+):\d+: error: (failed|solve_by_elim failed|.*maximum heartbeats.*)$/.exec(line);
      check(m&&proofLine.has(+m[1]),"Unexpected Lean diagnostic: "+line);
      fail.add(proofLine.get(+m[1]));
    }
    for(const [i,row] of rows.entries()){
      if(fail.has(i)){row.proofs[mode]=false;continue;}
      check(out.includes("'case"+i+"' does not depend on any axioms"),"No trusted Lean proof for "+row.id+" ("+mode+")\n"+out);
      row.proofs[mode]=true;
    }
  }
}finally{rmSync(dir,{recursive:true,force:true});}
const results=Object.fromEntries(modes.map(m=>[m,{
  proofs:rows.filter(r=>r.proofs[m]).length,
  falseApprovals:rows.filter(r=>r.proofs[m]&&!r.possible).length,
  unprovedPositive:rows.filter(r=>!r.proofs[m]&&r.possible).length,
  meanCandidates:rows.reduce((s,r)=>s+r.candidates[m].length,0)/rows.length
}]));
console.log(JSON.stringify({rules:cards.length,queries:rows.length,oraclePositive:rows.filter(r=>r.possible).length,results,rows},null,2));
