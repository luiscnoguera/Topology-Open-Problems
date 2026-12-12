import { pathToFileURL } from 'node:url';
// Auditable bridge planner over an explicit finite grounding.
// Run: node research/BridgePlanner.mjs
// An established input is trusted upstream (its provenance is retained), not
// proved automatically. No natural-language statement receives that status.
const specs = [
  [
    "Q8.triples",
    "compactHausdorff(X),metricProjection(q,X,M),tripleSeparation(q)",
    "degreeTwo(X)",
    "Ch16-Q8-FiberRecovery.md"
  ],
  [
    "Q8.lindelof",
    "lindelofTripleSpace(q)",
    "tripleSeparation(q)",
    "Ch16-Q8-FiberRecovery.md"
  ],
  [
    "Q8.countable",
    "compactHausdorff(X),metricProjection(q,X,M),metricFibers(q),countablyManyLargeFibers(q)",
    "degreeTwo(X)",
    "Ch16-Q8-FiberRecovery.md"
  ],
  [
    "Q8.rosenthal",
    "compactHausdorff(X),perfect(X),rosenthal(X)",
    "degreeTwo(X)",
    "https://pi.math.cornell.edu/~justin/Ftp/basisprob.pdf#page=6"
  ],
  [
    "Q8.weight",
    "compactHausdorff(X),perfect(X),metricProjection(q,X,M),metricFibers(q),notDegreeTwo(X)",
    "weightAlephOneCounterexample(X)",
    "Ch16-Q8-WeightReflection.md"
  ],
  [
    "P83.closure",
    "owns(X,P),regular(X),kNetwork(P)",
    "closedKNetwork(closure_P)",
    "https://github.com/luiscnoguera/Topology-Open-Problems/blob/ee8f664a0aaac80271c99b7ebd55967357be7bfa/research/P83-closure-compression.md"
  ],
  [
    "P83.tail",
    "owns(X,P),closedKNetwork(P),pointCountable(P)",
    "hasPointCountableCsStarNetwork(X)",
    "https://github.com/luiscnoguera/Topology-Open-Problems/blob/ee8f664a0aaac80271c99b7ebd55967357be7bfa/research/P83-closure-compression.md"
  ],
  [
    "P92.boundaries",
    "quotient(q,X,Y),weakFirstCountable(X),T1(Y),finiteFiberBoundaries(q)",
    "weakFirstCountable(Y)",
    "https://github.com/luiscnoguera/Topology-Open-Problems/blob/ee8f664a0aaac80271c99b7ebd55967357be7bfa/research/P92-finite-lifting.md"
  ],
  [
    "P92.lifting",
    "quotient(q,X,Y),weakFirstCountable(X),hausdorff(X),onePointLiftsEverySequence(q)",
    "weakFirstCountable(Y)",
    "https://github.com/luiscnoguera/Topology-Open-Problems/blob/ee8f664a0aaac80271c99b7ebd55967357be7bfa/research/P92-finite-lifting.md"
  ]
];
export const library = new Map(specs.map(([id,hyps,out,source])=>
  [id,{id,hyps:hyps.match(/[a-zA-Z][a-zA-Z0-9]*\([^()]+\)/g),out,source}]));
const variables = new Set(["X","Y","M","P","q","closure_P"]);
export function instantiate(id, env){
  const rule=library.get(id);
  if(!rule)throw Error("Unknown theorem card "+id);
  const bind=atom=>atom.replace(/\(([^()]*)\)/g,(_,args)=>"("+args.split(",").map(v=>{
    if(!variables.has(v)||!Object.hasOwn(env,v)||!/^[-a-zA-Z0-9_]+$/.test(env[v]))throw Error("Unbound or invalid term "+v);
    return env[v];
  }).join(",")+")");
  if(id==="P83.closure"&&env.closure_P!=="closure_"+env.P)throw Error("Closure term must denote the given network's closure");
  return {...rule,hyps:rule.hyps.map(bind),out:bind(rule.out)};
}
const subset=(a,b)=>[...a].every(x=>b.has(x));
const merge=(a,b)=>new Set([...a,...b]);
const dominates=(a,b)=>subset(a.missing,b.missing)&&subset(a.assumptions,b.assumptions);
const negations=[["degreeTwo","notDegreeTwo"]];
export function plan(goal, inputs, askable, instances){
  const db=new Map(),refuted=new Set(),conflicts=new Set(), reported=new Map();
  const knownStatuses=["established","assumed","reported","refuted"];
  for(const x of inputs){
    if(!knownStatuses.includes(x.status)||!x.source)throw Error("Every input needs status and provenance");
    if(x.status==="refuted")refuted.add(x.atom);
    if(x.status==="reported")reported.set(x.atom,x.source);
  }
  // A solid route that conflicts with an independently refuted atom is surfaced
  // rather than used. A purely hypothetical conflicting route is discarded.
  const solid=x=>x.missing.size===0&&x.assumptions.size===0;
  function put(atom,row){
    if(refuted.has(atom)){
      if(solid(row))conflicts.add(atom);
      return false;
    }
    const old=db.get(atom)||[];
    if(old.some(other=>dominates(other,row))) return false;
    db.set(atom,[...old.filter(other=>!dominates(row,other)),row]);
    return true;
  }
  for(const x of inputs)if(x.status==="established"||x.status==="assumed"){
    put(x.atom,{missing:new Set(),assumptions:new Set(x.status==="assumed"?[x.atom]:[]),proof:{...x}});
  }
  for(const atom of new Set(askable)){
    if(refuted.has(atom))continue;
    put(atom,{missing:new Set([atom]),assumptions:new Set(),proof:{atom,status:"unestablished",source:reported.get(atom)||null}});
  }
  let changed=true;
  while(changed){
    changed=false;
    for(const r of instances){
      let partial=[{missing:new Set(),assumptions:new Set(),children:[]}];
      for(const premise of r.hyps){
        partial=partial.flatMap(p=>(db.get(premise)||[]).map(row=>({
          missing:merge(p.missing,row.missing),assumptions:merge(p.assumptions,row.assumptions),children:[...p.children,row.proof]
        })));
      }
      for(const p of partial)if(put(r.out,{missing:p.missing,assumptions:p.assumptions,proof:{atom:r.out,theorem:r.id,source:r.source,children:p.children}}))changed=true;
    }
  }
  for(const [p,n] of negations) for(const atom of db.keys()) if(atom.startsWith(p+"(")){
    let other=n+atom.slice(p.length);
    if(db.get(atom).some(solid)&&db.get(other)?.some(solid))conflicts.add(atom+" / "+other);
  }
  if(conflicts.size)return {goal,state:"inconsistent",conflicts:[...conflicts].sort()};
  function opposite(atom){
    for(const [a,b] of negations){
      if(atom.startsWith(a+"("))return b+atom.slice(a.length);
      if(atom.startsWith(b+"("))return a+atom.slice(b.length);
    }
    return null;
  }
  function consistent(row){
    const seen=new Set();
    function visit(p){seen.add(p.atom);(p.children||[]).forEach(visit);}
    visit(row.proof);
    return [...seen].every(a=>{
      const b=opposite(a);
      return b===null||(!seen.has(b)&&!db.get(b)?.some(solid));
    });
  }
  const candidates=(db.get(goal)||[]).filter(row=>!row.missing.has(goal)&&consistent(row)).map(row=>({missing:[...row.missing].sort(),assumptions:[...row.assumptions].sort(),proof:row.proof}));
  const state=candidates.some(x=>x.missing.length===0&&x.assumptions.length===0)?"licensed":
    candidates.some(x=>x.missing.length===0)?"conditional":
    candidates.length?"open-premises":"no-catalogue-route";
  return {goal,state,candidates};
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const fact=(atom,status="established")=>({atom,status,source:"fixture: "+status});
const assert=(ok,label)=>{if(!ok)throw Error(label);};
let runs=0;
const q8=["Q8.triples","Q8.lindelof","Q8.countable","Q8.rosenthal","Q8.weight"].map(id=>instantiate(id,{X:"K",q:"r",M:"Base"}));
const base=["compactHausdorff(K)","perfect(K)","metricProjection(r,K,Base)","metricFibers(r)"].map(x=>fact(x));
const obligations=["lindelofTripleSpace(r)","countablyManyLargeFibers(r)","rosenthal(K)"];
const scenarios=[
  {facts:[fact("WoodinStar")],state:"open-premises"},
  {facts:[fact("lindelofTripleSpace(r)","reported")],state:"open-premises"},
  {facts:[fact("lindelofTripleSpace(s)")],state:"open-premises"},
  {facts:[fact("lindelofTripleSpace(r)","assumed")],state:"conditional"},
  {facts:[fact("lindelofTripleSpace(r)","refuted")],state:"open-premises",count:2},
  {facts:[fact("lindelofTripleSpace(r)"),fact("tripleSeparation(r)","refuted")],state:"inconsistent"},
  {facts:[fact("lindelofTripleSpace(r)"),fact("notDegreeTwo(K)")],state:"inconsistent"},
  {facts:[fact("lindelofTripleSpace(r)","assumed"),fact("notDegreeTwo(K)")],state:"no-catalogue-route"},
  {facts:[fact("lindelofTripleSpace(r)")],state:"licensed",count:1}
];
for(const x of scenarios){
  const got=plan("degreeTwo(K)",[...base,...x.facts],obligations,q8);
  assert(got.state===x.state&& (x.count===undefined||x.count===got.candidates.length),"Q8 "+JSON.stringify(got));
  runs++;
}
const g=plan("degreeTwo(K)",base,obligations,q8);
assert(g.candidates.map(s=>s.missing.join()).sort().join("|")===obligations.sort().join("|"),"Q8 minimized routes");
runs++;
const p83=[
  instantiate("P83.closure",{X:"Z",P:"N",closure_P:"closure_N"}),
  ...["N","closure_N","Other"].map(P=>instantiate("P83.tail",{X:"Z",P}))
];
// Independent direct oracle over every combination of two scoped networks and
// closure point-countability. No generic proof-search in the oracle.
for(let mask=0;mask<128;mask++){
  const hit=i=>!!(mask&(1<<i));
  const bits=["closedKNetwork(N)","pointCountable(N)","closedKNetwork(Other)","pointCountable(Other)","pointCountable(closure_N)","regular(Z)","kNetwork(N)"];
  const evidence=["owns(Z,N)","owns(Z,Other)","owns(Z,closure_N)",...bits.filter((_,i)=>hit(i))].map(x=>fact(x));
  const want=(hit(0)&&hit(1))||(hit(2)&&hit(3))||(hit(4)&&hit(5)&&hit(6));
  const got=plan("hasPointCountableCsStarNetwork(Z)",evidence,[],p83);
  assert((got.state==="licensed")===want,"P83 pattern "+mask);
  runs++;
}
const p92=["P92.boundaries","P92.lifting"].map(id=>instantiate(id,{X:"A",Y:"B",q:"f"}));
const qfacts=["quotient(f,A,B)","weakFirstCountable(A)","T1(B)","hausdorff(A)","open(f)","closed(f)"].map(x=>fact(x));
const qgoal="weakFirstCountable(B)";
const qask=["finiteFiberBoundaries(f)","onePointLiftsEverySequence(f)"];
const out=plan(qgoal,qfacts,qask,p92);
assert(out.state==="open-premises"&&out.candidates.length===2,"P92 exact alternatives");
assert(plan(qgoal,[...qfacts,fact("finiteFiberBoundaries(g)")],[],p92).state==="no-catalogue-route","P92 wrong map");
assert(plan(qgoal,[...qfacts,fact("onePointLiftsEverySequence(f)")],[],p92).state==="licensed","P92 second route");
runs+=3;
// Compare the anti-chain to brute force over subsets on 256 small Horn graphs.
// These are generic solver tests, not topological examples.
let seed=31097;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
const a=["a","b","c","d"];
for(let trial=0;trial<256;trial++){
  const symbols=[...a,"x","y","z","goal"];
  const rs=Array.from({length:10},(_,i)=>({
    id:"oracle."+i,source:"synthetic",out:symbols[4+rand(4)],
    hyps:Array.from({length:1+rand(3)},()=>symbols[rand(symbols.length)])
  }));
  const works=[];
  for(let mask=0;mask<16;mask++){
    const facts=new Set(a.filter((_,i)=>mask&(1<<i)));
    for(let size=-1;size!==facts.size;){
      size=facts.size;
      for(const r of rs)if(r.hyps.every(x=>facts.has(x)))facts.add(r.out);
    }
    if(facts.has("goal"))works.push(mask);
  }
  const want=works.filter(m=>!works.some(n=>n!==m&&(n&m)===n)).sort((x,y)=>x-y);
  const got=plan("goal",[],a,rs).candidates.map(r=>r.missing.reduce((mask,x)=>mask|(1<<a.indexOf(x)),0)).sort((x,y)=>x-y);
  assert(want.join()===got.join(),"minimal premise oracle "+trial+": "+want+" versus "+got);
  runs++;
}
console.log(JSON.stringify({checks:runs,Q8:g.candidates.map(c=>c.missing),P92:out.candidates.map(c=>c.missing)},null,2));
}
