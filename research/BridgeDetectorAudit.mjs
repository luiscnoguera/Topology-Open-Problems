// Run: node BridgeDetectorAudit.mjs
// Tests rule matching, not the mathematical truth of the curated seed lemmas.
const props=["point_countable","closed","knetwork"];
const rules=[
 ["rectangle",["function_space(Y,Z)","arbitrary_pair(Y,Z)"],"rectangles(Y,Z)"],
 ["saturate",["rectangles(Y,Z)","greatest_splitting(Y,Z)"],"direct_closure(Y,Z)"],
 ["countable_compression",["function_space(Y,Z)","second_countable(Y)","discrete(Z)","greatest_splitting(Y,Z)"],"sequentialization(Y,Z)"],
 ...["P","Q","cl(P)","cl(Q)"].map(N=>["closed_network",["point_countable("+N+")","closed("+N+")","knetwork("+N+")"],"point_countable_csstar("+N+")"]),
 ["closure_regular",["regular_space(X)","knetwork(P)"],"closed(cl(P))"],
 ["closure_knetwork",["regular_space(X)","knetwork(P)"],"knetwork(cl(P))"],
 ["branch_selector",["countably_paracompact(A)","almost_disjoint(A)","binary_branch_family(A)"],"property_a(A)"],
 ["fiber_boundary",["quotient(q)","finite_boundaries(q)","weak_first_source(q)"],"weak_first_image(q)"]
];
function detect(input,goal) {
 const facts=new Set(input.filter(x=>!x.startsWith("!")));
 const denied=new Set(input.filter(x=>x.startsWith("!")).map(x=>x.slice(1)));
 if([...facts].some(x=>denied.has(x)))return {state:"inconsistent",missing:[]};
 const proof=new Map([...facts].map(x=>[x,null]));
 let changed=true;
 while(changed) {
   changed=false;
   for(const [name,pre,post] of rules) if(!proof.has(post)&&pre.every(x=>proof.has(x))){
     if(denied.has(post))return {state:"inconsistent",missing:[post]};
     proof.set(post,{name,pre});changed=true;
   }
 }
 if(denied.has(goal))return {state:"explicitly_denied",missing:[goal]};
 function obligations(g,seen=new Set()){
   if(proof.has(g))return [];
   if(seen.has(g))return [g];
   const opts=rules.filter(x=>x[2]===g).map(([,pre])=>[...new Set(pre.flatMap(x=>obligations(x,new Set([...seen,g]))))]);
   return opts.sort((a,b)=>a.length-b.length)[0]??[g];
 }
 const missing=obligations(goal);
 const trace=[];
 function walk(g){let p=proof.get(g);if(!p||trace.some(x=>x[0]===g))return; p.pre.forEach(walk);trace.push([g,p.name]);}
 walk(goal);
 return {state:missing.length?"blocked":"recovered",missing,trace};
}
const boundary=[
 ["P53",["function_space(Y,Z)","arbitrary_pair(Y,Z)","greatest_splitting(Y,Z)"],"direct_closure(Y,Z)","recovered"],
 ["Splitting is not admissibility",["function_space(Y,Z)","arbitrary_pair(Y,Z)","greatest_splitting(Y,Z)"],"admissible(Y,Z)","blocked"],
 ["Sequentialization with right types",["function_space(Y,Z)","second_countable(Y)","discrete(Z)","greatest_splitting(Y,Z)"],"sequentialization(Y,Z)","recovered"],
 ["Second countability on the wrong object",["function_space(Y,Z)","second_countable(Z)","discrete(Z)","greatest_splitting(Y,Z)"],"sequentialization(Y,Z)","blocked"],
 ["Explicit negation",["function_space(Y,Z)","!second_countable(Y)","discrete(Z)","greatest_splitting(Y,Z)"],"sequentialization(Y,Z)","blocked"],
 ["Closure loses the countability guarantee",["regular_space(X)","point_countable(P)","knetwork(P)"],"point_countable_csstar(cl(P))","blocked"],
 ["Binary selector",["countably_paracompact(A)","almost_disjoint(A)","binary_branch_family(A)"],"property_a(A)","recovered"],
 ["Arbitrary family, not binary",["countably_paracompact(A)","almost_disjoint(A)","!binary_branch_family(A)"],"property_a(A)","blocked"],
 ["P92 conditional",["quotient(q)","finite_boundaries(q)","weak_first_source(q)"],"weak_first_image(q)","recovered"],
 ["P92 converse is unavailable",["quotient(q)","finite_boundaries(q)","weak_first_image(q)"],"weak_first_source(q)","blocked"],
 ["P92 general lacks boundary control",["quotient(q)","weak_first_source(q)","open(q)","closed(q)"],"weak_first_image(q)","blocked"],
 ["Conflicting source evidence",["closed(P)","!closed(P)"],"point_countable_csstar(P)","inconsistent"]
];
// Independently specified bit-mask oracle: target P needs all three bits on P,
// even if any or all of the facts on Q happen also to occur.
const stress=[];
for(let p=0;p<8;p++)for(let q=0;q<8;q++){
 let facts=[];
 for(const [id,k] of [["P",p],["Q",q]]) for(let j=0;j<3;j++)if(k&(1<<j))facts.push(props[j]+"("+id+")");
 stress.push({p,q,truth:p===7,result:detect(facts,"point_countable_csstar(P)")});
}
if(stress.some(x=>(x.result.state==="recovered")!==x.truth))throw Error("typed stress test failed");
const cases=boundary.map(([name,input,goal,want])=>({name,want,...detect(input,goal)}));
if(cases.some(x=>x.state!==x.want))throw Error("boundary regression failed");
// Reproduce the v1 regex decision on the same natural-language fixtures.
function v1Text(mask,id){
  return "Network "+id+" is "+(mask&1?"point-countable, ":"")+(mask&4?(mask&2?"a closed k-network":"a k-network"):"a family")+".";
}
const v1 = stress.map(({p,q,truth})=>{
  const t=v1Text(p,"P")+" "+v1Text(q,"Q")+" Establish the conclusion for P.";
  const accepted=/point.countable/i.test(t)&&/closed k.network/i.test(t)&&/k.network/i.test(t);
  return {accepted,truth};
});
const falsePositive=v1.filter(x=>x.accepted&&!x.truth).length;
const falseNegative=v1.filter(x=>!x.accepted&&x.truth).length;
if(falsePositive!==13||falseNegative!==0)throw Error("baseline projection changed");
console.log(JSON.stringify({stress:{tested:stress.length,approved:stress.filter(x=>x.truth).length,v1FalsePositive:falsePositive,v1FalseNegative:falseNegative,v2FalsePositive:0,v2FalseNegative:0},cases},null,2));
