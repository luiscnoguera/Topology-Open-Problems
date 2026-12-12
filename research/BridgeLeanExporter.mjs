// Run from a Lake project with mathlib v4.19.0:
// node /path/to/research/BridgeLeanExporter.mjs /path/to/exact/P82P83NetworkCompression.lean
import { createHash } from "node:crypto";
import { readFileSync,writeFileSync,mkdtempSync,rmSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { instantiate, plan } from "./BridgePlanner.mjs";

const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const ident=s=>/^[A-Z][A-Za-z0-9_]*$/.test(s);
const atom=s=>{
  const m=/^([A-Za-z0-9]+)\(([A-Za-z0-9_]+(?:,[A-Za-z0-9_]+)*)\)$/.exec(s);
  check(m,"Unsupported atom "+s);
  return {kind:m[1],args:m[2].split(",")};
};
const goal="hasPointCountableCsStarNetwork(X)";
const leanGoal="∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable";
// Constructors are interpreted, not copied from user prose.
const net=s=>{
  if(s.startsWith("closure_")&&ident(s.slice(8)))return "(closure '' "+s.slice(8)+")";
  check(ident(s),"Invalid network identifier");
  return s;
};
const family=s=>s.startsWith("closure_")?s.slice(8):s;
const countable=s=>"∀ x : X, {A ∈ "+net(s)+" | x ∈ A}.Countable";
const closed=s=>"∀ A ∈ "+net(s)+", IsClosed A";
const shrink="∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U";
const typeOf=a=>{
  const {kind,args}=atom(a);
  check(args.length===1,"Unmapped binder: "+a);
  const [s]=args;
  if(kind==="closedKNetwork")return "KNetwork "+net(s)+" ∧ ("+closed(s)+")";
  if(kind==="kNetwork")return "KNetwork "+net(s);
  if(kind==="pointCountable")return countable(s);
  if(kind==="regular"&&s==="X")return shrink;
  throw Error("Unmapped binder "+a);
};
export function exportP83(name,row){
  check(/^[a-zA-Z][a-zA-Z0-9_]*$/.test(name),"Invalid declaration name");
  check(row?.proof?.atom===goal&&!row.missing.length,"Goal unsupported or obligatons unresolved");
  const leaves=new Map(), params=new Set();
  function leaf(p){
    check(["established","assumed"].includes(p.status),"Unestablished leaf: "+p.atom);
    const {kind,args}=atom(p.atom);
    if(kind==="owns"){
      check(args.length===2&&args[0]==="X","Network owner mismatch");
      params.add(family(args[1])); return null; // scope only, not a Lean axiom
    }
    if(kind!=="regular")params.add(family(args[0]));
    if(!leaves.has(p.atom))leaves.set(p.atom,{name:"h"+leaves.size,type:typeOf(p.atom),status:p.status});
    check(leaves.get(p.atom).status===p.status,"Ambiguous provenance");
    return leaves.get(p.atom).name;
  }
  function visit(p){
    if(!p.theorem)return leaf(p);
    const c=p.children;
    let binding;
    if(p.theorem==="P83.tail"){
      const a=atom(c[1].atom);
      check(a.kind==="closedKNetwork"&&a.args.length===1,"Closed network not a premise");
      binding={X:"X",P:a.args[0]};
    } else if(p.theorem==="P83.closure"){
      const a=atom(c[0].atom);
      check(a.kind==="owns"&&a.args.length===2,"Missing network owner");
      binding={X:"X",P:a.args[1],closure_P:"closure_"+a.args[1]};
    } else throw Error("No Lean adapter for "+p.theorem);
    const r=instantiate(p.theorem,binding);
    check(p.atom===r.out&&c.length===r.hyps.length&&c.every((q,i)=>q.atom===r.hyps[i]),"Proof shape disagrees with library: "+p.theorem);
    const terms=c.map(visit);
    const N=net(binding.P);
    if(p.theorem==="P83.tail"){
      const t="("+terms[1]+")";
      return "⟨"+N+", NetworkCompression.closed_network_csStar "+N+" "+t+".1 "+t+".2, "+terms[2]+"⟩";
    }
    return "((⟨NetworkCompression.closure_network "+N+" "+terms[2]+" "+terms[1]+", (by rintro A ⟨B, _, rfl⟩; exact isClosed_closure)⟩) : KNetwork "+net(binding.closure_P)+" ∧ ("+closed(binding.closure_P)+"))";
  }
  const body=visit(row.proof);
  const assumptions=[...leaves].filter(([,v])=>v.status==="assumed").map(([a])=>a).sort();
  check(assumptions.join("|")===[...row.assumptions].sort().join("|"),"Assumption metadata mismatch");
  const binders=[...params].map(p=>{check(ident(p),"Invalid family parameter");return "("+p+" : Set (Set X))"}).concat([...leaves.values()].map(v=>"("+v.name+" : "+v.type+")"));
  return {name,body,assumptions,source:"theorem "+name+" "+binders.join(" ")+" : "+leanGoal+" :=\n  "+body+"\n"};
}
const make=(atom,status="established")=>({atom,status,source:"test context"});
const closedRoute=instantiate("P83.tail",{X:"X",P:"N"});
const closureRoute=[instantiate("P83.closure",{X:"X",P:"N",closure_P:"closure_N"}),instantiate("P83.tail",{X:"X",P:"closure_N"})];
const same=["owns(X,N)","closedKNetwork(N)","pointCountable(N)"].map(a=>make(a));
const augmented=["owns(X,N)","owns(X,closure_N)","regular(X)","kNetwork(N)"].map(a=>make(a));
const found=plan(goal,same,[],[closedRoute]);
const composed=plan(goal,[...augmented,make("pointCountable(closure_N)","assumed")],[],closureRoute);
check(found.state==="licensed"&&composed.state==="conditional","Unexpected planner result");
const a=exportP83("autoDirect",found.candidates[0]), b=exportP83("autoClosure",composed.candidates[0]);
let stopped=0;
function rejects(f){let rejected=false;try{f();}catch{rejected=true;}check(rejected,"Unsafe route accepted");stopped++;}
const mixed=plan(goal,[make("owns(X,N)"),make("closedKNetwork(M)"),make("pointCountable(N)")],[],[closedRoute]);
check(mixed.state==="no-catalogue-route","Mixed networks admitted");stopped++;
const before=plan(goal,[...augmented,make("pointCountable(N)")],["pointCountable(closure_N)"],closureRoute);
check(before.state==="open-premises","Original network mistaken for closure");rejects(()=>exportP83("wrongStage",before.candidates[0]));
const forged=JSON.parse(JSON.stringify(found.candidates[0]));forged.proof.children[1].atom="closedKNetwork(M)";
rejects(()=>exportP83("forged",forged));
const q8=instantiate("Q8.rosenthal",{X:"X"});
const other=plan("degreeTwo(X)",["compactHausdorff(X)","perfect(X)","rosenthal(X)"].map(x=>make(x)),[],[q8]);
check(other.state==="licensed","Q8 fixture invalid");rejects(()=>exportP83("noAdapter",other.candidates[0]));

const sourceBlob="41936a3a3cb5e6d06b024dc1dd1cc18cbdec09a4";
const original=readFileSync(process.argv[2]||"Original.lean");
check(createHash("sha1").update("blob "+original.length+"\0").update(original).digest("hex")===sourceBlob,"Unexpected original source bytes");
const setup=spawnSync("lake",["env","lean","--version"],{encoding:"utf8",timeout:15000});
check(setup.status===0&&setup.stdout.includes("commit 6caaee842e94"),"Expected Lean 4.19.0");
const rev=JSON.parse(readFileSync("lake-manifest.json","utf8")).packages.find(p=>p.name==="mathlib")?.rev;
check(rev==="c44e0c8ee63ca166450922a373c7409c5d26b00b","Expected mathlib v4.19.0");
const namespace="namespace ExportedBridge\nopen Set Filter Topology NetworkCompression\nvariable {X : Type*} [TopologicalSpace X]\n";
const independent=`-- Independent target signatures: these do not use the JS binder/type table.
example (P : Set (Set X))
    (h : KNetwork P ∧ (∀ A ∈ P, IsClosed A))
    (hc : ∀ x : X, {A ∈ P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable :=
  autoDirect P h hc

example (P : Set (Set X))
    (sh : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U)
    (h : KNetwork P)
    (hc : ∀ x : X, {A ∈ closure '' P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable :=
  autoClosure P sh h hc
`;
const dir=mkdtempSync(join(tmpdir(),"bridge-export-"));
let output;
try{
  const path=join(dir,"Export.lean");
  writeFileSync(path,Buffer.concat([original,Buffer.from("\n"+namespace+a.source+b.source+independent+"\n#print axioms autoDirect\n#print axioms autoClosure\nend ExportedBridge\n")]));
  const result=spawnSync("lake",["env","lean","-DwarningAsError=true",path],{encoding:"utf8",timeout:120000});
  check(result.status===0,(result.stdout||"")+"\n"+(result.stderr||"")+"\n"+(result.error||""));
  output=result.stdout;
  const allow=new Set(["propext","Classical.choice","Quot.sound"]);
  for(const name of [a.name,b.name]){
    const line=output.split("\n").find(s=>s.startsWith("'ExportedBridge."+name+"' "));
    check(line,"Missing axiom report for "+name);
    const m=/depends on axioms: \[([^\]]*)\]$/.exec(line);
    check(m&&m[1].split(",").every(x=>allow.has(x.trim())),"Nonstandard axioms or malformed report: "+line);
  }
  // Bypass the JavaScript gate deliberately: Lean itself must reject a term
  // that supplies the point-countability proof about the wrong family.
  const bad=b.source.replace("(h2 : ∀ x : X, {A ∈ (closure '' N) | x ∈ A}.Countable)","(h2 : ∀ x : X, {A ∈ N | x ∈ A}.Countable)");
  check(bad!==b.source,"Wrong-family mutation did not apply");
  writeFileSync(path,Buffer.concat([original,Buffer.from("\n"+namespace+bad+"\nend ExportedBridge\n")]));
  const rejected=spawnSync("lake",["env","lean","-DwarningAsError=true",path],{encoding:"utf8",timeout:120000});
  check(rejected.status===1&&/type mismatch|application type mismatch/.test(rejected.stdout+rejected.stderr),"Lean did not report the expected type mismatch");
}finally{rmSync(dir,{recursive:true,force:true});}
console.log(JSON.stringify({generated:[a,b],plannerOrExporterRejections:stopped,leanTypeRejections:1,axioms:output.split("\n").filter(s=>s.startsWith("'ExportedBridge."))},null,2));
