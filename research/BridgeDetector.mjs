// Seed sources:
// P57: solved/P56/P56P57Certificates.lean (universal_step_eq_D, step_closed_iff)
// P53-derived countable compression: solved/P54-P55/P54SequentialTransfer.lean
// Closed-network and Psi scope/obstructions:
// https://github.com/luiscnoguera/Topology-Open-Problems/blob/3fd522afba0403c38c87c20828d930c00ea3698f/research/P48-P82-P83-P85-P92-reductions.md
// P53's destination proof is not used as a retrieval entry.
// "recovered" means obligations match the curated rules, not fresh Lean verification.
// The negative cases check missing premises, not impossibility of the original problems.
// Deterministic prototype. Run with node BridgeDetector.mjs.
const concepts = [
  [/function space|continuous functions/i,"function_space"],
  [/greatest splitting/i,"greatest_splitting"],
  [/arbitrary domains and targets/i,"arbitrary_domain_target"],
  [/second.countable/i,"second_countable"],
  [/discrete target/i,"discrete_target"],
  [/point.countable/i,"point_countable"],
  [/closed k.network/i,"closed_knetwork"],
  [/k.network/i,"knetwork"],
  [/regular space/i,"regular"],
  [/binary branches/i,"binary_branches"],
  [/almost.disjoint/i,"almost_disjoint"],
  [/countably paracompact/i,"countably_paracompact"],
  [/finite fiber boundaries/i,"finite_fiber_boundaries"],
  [/quotient map/i,"quotient"]
];
// Curated capabilities, not scraped statements or independent Lean checking.
const rules = [
 {id:"rectangular_step", by:"P57", need:["function_space","arbitrary_domain_target"], gives:"exact_rectangular_step", names:["universal_step_eq_D","step_closed_iff"]},
 {id:"closure_saturation", by:"least pre-fixed superset", need:["exact_rectangular_step","greatest_splitting"], gives:"direct_greatest_splitting_closure"},
 {id:"countable_compression", by:"P53-derived bridge", need:["function_space","greatest_splitting","second_countable","discrete_target"], gives:"compact_open_sequentialization"},
 {id:"closed_network_tail", by:"P82/P83", need:["knetwork","closed_knetwork","point_countable"], gives:"point_countable_csstar"},
 {id:"ordinary_closure", by:"P82/P83 limit", need:["regular","knetwork"], gives:"closed_knetwork", caution:"Taking closures does not establish that the resulting family remains point-countable."},
 {id:"branch_selector", by:"P48", need:["binary_branches","almost_disjoint","countably_paracompact"], gives:"property_a"},
 {id:"fiber_boundary", by:"P92", need:["quotient","finite_fiber_boundaries","weakly_first_countable_source"], gives:"weakly_first_countable_image"}
];
const requests=[
 ["Direct closure of the greatest splitting function space; arbitrary domains and targets.","direct_greatest_splitting_closure","recovered"],
 ["Identify the greatest splitting function space with compact-open sequentialization; second-countable domain and discrete target.","compact_open_sequentialization","recovered"],
 ["Identify the greatest splitting function space with compact-open sequentialization; arbitrary domains and targets.","compact_open_sequentialization","blocked"],
 ["Obtain a point-countable cs-star network from a point-countable closed k-network.","point_countable_csstar","recovered"],
 ["Obtain a point-countable cs-star network by taking closures of a point-countable k-network in a regular space.","point_countable_csstar","blocked"],
 ["Obtain property (a) for countably paracompact almost-disjoint families of binary branches.","property_a","recovered"],
 ["Obtain property (a) for countably paracompact arbitrary almost-disjoint families.","property_a","blocked"]
];
function detect(question, target) {
 const facts=new Set(concepts.filter(([re])=>re.test(question)).map(([,x])=>x));
 // Scope is part of a network certificate. Do not combine "point-countable"
 // before taking closures with "closed" from a different family.
 const scopedCount=facts.has("closed_knetwork")&&facts.has("point_countable");
 function prove(g,stack=[]) {
  if(stack.includes(g))return {missing:[g],route:[]};
  if(g==="point_countable"&&target==="point_countable_csstar"){
   if(scopedCount)return {missing:[],route:[]};
   return {missing:["point-countability of the actual closed network"],route:[]};
  }
  if(facts.has(g))return {missing:[],route:[]};
  const options=rules.filter(r=>r.gives===g).map(r=>{
    const ds=r.need.map(h=>prove(h,[...stack,g]));
    return {missing:[...new Set(ds.flatMap(x=>x.missing))],route:[...new Set([...ds.flatMap(x=>x.route),r.id])]};
  }).sort((a,b)=>a.missing.length-b.missing.length||a.route.length-b.route.length);
  return options[0]??{missing:[g],route:[]};
 }
 const res=prove(target);
 return {state:res.missing.length?"blocked":"recovered",...res};
}
const results=requests.map(([q,g,want])=>({q,g,want,...detect(q,g)}));
if(results.some(r=>r.want!==r.state))throw Error("Regression failure");
console.log(JSON.stringify(results,null,2));
