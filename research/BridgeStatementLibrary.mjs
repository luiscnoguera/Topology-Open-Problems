// Typed statement catalogue for the Chapter 16 test. Run via:
// node research/BridgeStatementLibrary.mjs
// This consumes independently established facts, not hypotheses mined from prose.
export const cards = [
  {
    "id": "Q8/triples-to-map",
    "needs": [
      "compactHausdorff(X)",
      "metricProjection(q,X,M)",
      "countableTripleSeparation(q)"
    ],
    "gives": "degreeAtMostTwo(X)",
    "recovers": "Append the countable continuous observables to q.",
    "evidence": "Ch16-Q8-FiberRecovery.md"
  },
  {
    "id": "Q8/map-to-triples",
    "needs": [
      "compactHausdorff(X)",
      "metricProjection(q,X,M)",
      "degreeAtMostTwo(X)"
    ],
    "gives": "countableTripleSeparation(q)",
    "recovers": "Pull back countably many separating observables through the degree-two map.",
    "evidence": "Ch16-Q8-FiberRecovery.md"
  },
  {
    "id": "Q8/lindelof-triples",
    "needs": [
      "compactHausdorff(X)",
      "metricProjection(q,X,M)",
      "lindelofTripleSpace(q)"
    ],
    "gives": "countableTripleSeparation(q)",
    "recovers": "Take a countable subcover of the continuous-observable opens of the triple space.",
    "evidence": "Ch16-Q8-FiberRecovery.md"
  },
  {
    "id": "Q8/repair-countably-many",
    "needs": [
      "compactHausdorff(X)",
      "metricProjection(q,X,M)",
      "metrizableFibers(q)",
      "countablyManyFibersAboveTwo(q)"
    ],
    "gives": "degreeAtMostTwo(X)",
    "recovers": "Extend Hilbert cube coordinates on the exceptional fibers and append them to q.",
    "evidence": "Ch16-Q8-FiberRecovery.md"
  },
  {
    "id": "Q8/sparse-obstructions",
    "needs": [
      "compactHausdorff(X)",
      "metricProjection(q,X,M)",
      "realObservablesVaryOnCountablyManyFibers(q)",
      "uncountablyManyFibersAboveTwo(q)"
    ],
    "gives": "notDegreeAtMostTwo(X)",
    "recovers": "Any compact metric image is detected by countably many real observables, leaving a full large fiber collapsed.",
    "evidence": "Ch16-Q8-FiberRecovery.md"
  },
  {
    "id": "Q8/weight-reflection",
    "needs": [
      "compactHausdorff(X)",
      "perfect(X)",
      "metricProjection(q,X,M)",
      "metrizableFibers(q)",
      "notDegreeAtMostTwo(X)"
    ],
    "gives": "weightAlephOneCounterexample",
    "recovers": "Record fresh triples at successive countable stages and retain the given base in the final quotient.",
    "evidence": "Ch16-Q8-WeightReflection.md"
  },
  {
    "id": "Q8/rosenthal-class",
    "needs": [
      "compactHausdorff(X)",
      "perfect(X)",
      "rosenthal(X)"
    ],
    "gives": "degreeAtMostTwo(X)",
    "recovers": "Apply Todorcevic's positive theorem; perfectness rules out uncountable discrete subsets.",
    "evidence": "https://pi.math.cornell.edu/~justin/Ftp/basisprob.pdf#page=6"
  }
];

export function collide(goal, established){
  const known = new Map(established.map(fact=>[fact,null]));
  let changed;
  do {
    changed=false;
    for(const card of cards) if(!known.has(card.gives) && card.needs.every(p=>known.has(p))){
      known.set(card.gives,card);
      changed=true;
    }
  } while(changed);
  const incompatible = [...known.keys()].filter(p=>p.startsWith("notDegree") && known.has(p.slice(3,4).toLowerCase()+p.slice(4)));
  if(incompatible.length) return {goal,state:"inconsistent-input",incompatible};
  const proof = new Set();
  function trace(key){
    const rule = known.get(key);
    if(rule){rule.needs.forEach(trace);proof.add(rule.id);}
  }
  if(known.has(goal)) trace(goal);
  return {goal,state:known.has(goal)?"licensed-by-catalogue":"not-established",
    trace:[...proof], direct:cards.filter(c=>c.gives===goal).map(c=>({id:c.id,stillNeeded:c.needs.filter(p=>!known.has(p))}))};
}
const base=["compactHausdorff(X)","perfect(X)","metricProjection(q,X,M)","metrizableFibers(q)"];
const goal="degreeAtMostTwo(X)";
const checks=[
  [collide(goal,[...base,"WoodinStar"]), "not-established"],
  [collide(goal,[...base,"lindelofTripleSpace(q)"]), "licensed-by-catalogue"],
  [collide(goal,[...base,"lindelofTripleSpace(r)"]), "not-established"],
  [collide(goal,[...base,"countablyManyFibersAboveTwo(q)"]), "licensed-by-catalogue"],
  [collide(goal,[...base,"rosenthal(X)"]), "licensed-by-catalogue"],
  [collide(goal,[...base,"rosenthal(Y)"]), "not-established"],
  [collide("weightAlephOneCounterexample",[...base,"notDegreeAtMostTwo(X)"]), "licensed-by-catalogue"],
  [collide(goal,[...base, "lindelofTripleSpace(q)","notDegreeAtMostTwo(X)"]), "inconsistent-input"],
  [collide("notDegreeAtMostTwo(X)",[...base,"realObservablesVaryOnCountablyManyFibers(q)","uncountablyManyFibersAboveTwo(q)"]), "licensed-by-catalogue"],
  [collide("notDegreeAtMostTwo(X)",[...base,"realObservablesVaryOnCountablyManyFibers(q)","uncountablyManyFibersAboveTwo(r)"]), "not-established"]
];
if(checks.some(([got,want])=>got.state!==want)) throw Error(JSON.stringify(checks));
if(checks[1][0].trace.join()!=="Q8/lindelof-triples,Q8/triples-to-map") throw Error("lost proof order");
console.log(JSON.stringify(checks.map(([got])=>got),null,2));
