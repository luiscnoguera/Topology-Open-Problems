// Run from a Lake workspace with pinned Mathlib and cached .olean files.
// node research/BridgeLeanSearch.mjs /path/to/historical/lean-modules/
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdtempSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {spawnSync} from "node:child_process";

const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const dir=process.argv[2]||".";
const root=dirname(fileURLToPath(import.meta.url));
const cfg=JSON.parse(readFileSync(join(root,"BridgeLeanCases.json"),"utf8"));
const ver=spawnSync("lake",["env","lean","--version"],{encoding:"utf8",timeout:15000});
check(ver.status===0&&ver.stdout.includes("commit 6caaee842e94"),"Expected Lean 4.19.0");
const rev=JSON.parse(readFileSync("lake-manifest.json","utf8")).packages.find(p=>p.name==="mathlib")?.rev;
check(rev==="c44e0c8ee63ca166450922a373c7409c5d26b00b","Expected mathlib v4.19.0");
const modules=cfg.modules.map(({file,blob})=>{
  const b=readFileSync(join(dir,file));
  check(createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")===blob,"Module changed: "+file);
  const s=b.toString("utf8");check(s.startsWith("import Mathlib\n"),"Unexpected import: "+file);
  return s.slice("import Mathlib\n".length);
});
const prefix=["import Mathlib",...modules,"namespace GenericBridge","open Set Filter Topology"].join("\n")+"\n";
const dirTmp=mkdtempSync(join(tmpdir(),"bridge-search-"));
const allow=new Set(["propext","Classical.choice","Quot.sound"]);
const nameOk=n=>/^[A-Za-z_][A-Za-z_0-9]*$/.test(n);
const qualified=n=>n.split(".").length>1&&n.split(".").every(nameOk);
const results=[];
function run(c){
  check(nameOk(c.id)&&c.rules.every(qualified),"Invalid Lean identifier");
  const src=prefix+"def "+c.id+" "+c.signature+
    " := by\n  show_term\n    solve_by_elim (config := { maxDepth := 12 }) only [*, "+c.rules.join(", ")+"]\n"+
    (c.accepted?"#print axioms "+c.id+"\n":"")+"end GenericBridge\n";
  const path=join(dirTmp,c.id+".lean");
  writeFileSync(path,src);
  const r=spawnSync("lake",["env","lean","-DwarningAsError=true",path],
    {encoding:"utf8",timeout:120000,maxBuffer:1024*1024});
  const output=(r.stdout||"")+(r.stderr||"");
  if(!c.accepted){
    const n=src.slice(0,src.indexOf("    solve_by_elim")).split("\n").length;
    check(r.status===1&&output.split("\n").some(line=>line.endsWith(":"+n+":4: error: failed")||line.endsWith(":"+n+":4: error: solve_by_elim failed")),"Expected search failure for "+c.id+"\n"+output);
    return {id:c.id,status:"no-proof-found"};
  }
  check(r.status===0,"Compile failed for "+c.id+"\n"+output);
  const ax=output.split("\n").find(x=>x.startsWith("'GenericBridge."+c.id+"' "));
  check(ax,"No axiom report");
  const m=/depends on axioms: \[([^\]]*)\]$/.exec(ax);
  check(m&&m[1].split(",").every(a=>allow.has(a.trim())),"Unexpected axioms: "+ax);
  check(output.includes("Try this:"),"No emitted term for "+c.id);
  return {id:c.id,status:"kernel-checked",term:output.split("Try this:").at(-1).split(ax)[0].trim(),axioms:m[1].split(",").map(s=>s.trim())};
}
try{
  for(const c of cfg.cases)results.push(run(c));
  // Recompile the extracted terms in a fresh module without the search tactic.
  const proofCases=results.filter(r=>r.status==="kernel-checked");
  const replay=join(dirTmp,"Replay.lean");
  const defs=proofCases.map(r=>{
    check(r.term.startsWith("exact "), "Expected an explicit proof term");
    const c=cfg.cases.find(c=>c.id===r.id);
    return "def replay_"+c.id+" "+c.signature+" := by\n  "+r.term+"\n#print axioms replay_"+c.id+"\n";
  });
  writeFileSync(replay,prefix+defs.join("\n")+"end GenericBridge\n");
  const checked=spawnSync("lake",["env","lean","-DwarningAsError=true",replay],{encoding:"utf8",timeout:120000});
  check(checked.status===0,"Term-only replay failed\n"+checked.stdout+"\n"+checked.stderr);
  for(const r of proofCases){
    const report=checked.stdout.split("\n").find(x=>x.startsWith("'GenericBridge.replay_"+r.id+"' "));
    const m=/depends on axioms: \[([^\]]*)\]$/.exec(report||"");
    check(m&&m[1].split(",").every(a=>allow.has(a.trim())),"Failed replay audit for "+r.id);
    r.replayed=true;
  }
}
finally{rmSync(dirTmp,{recursive:true,force:true});}
console.log(JSON.stringify(results,null,2));
