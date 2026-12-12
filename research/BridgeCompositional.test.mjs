import assert from 'node:assert/strict';
import { test } from 'node:test';
import { analyze,parseQuestion,searchCases,defaultKnowledge } from './BridgeCompositional.mjs';

const k=await defaultKnowledge();
const is=(text,...want)=>{
  const out=analyze(text,k);
  assert.deepEqual(out.cases?.map(x=>x.state)??[out.state],want,JSON.stringify(out));
  return out;
};
const controls = [
 ['If V owns N and N is a closed k-network and N is point-countable, must V have a point-countable cs*-network?', 'conditional'],
 ['If B owns D and D is a k-network and D is a family of closed sets and D is point-countable, then B has a point-countable cs*-network.', 'conditional'],
 ['If C owns E and E is a closed k-network and F is point-countable, must C have a point-countable cs*-network?', 'open-premises'],
 ['Given owns(H,M); kNetwork(M); pointCountable(M); prove hasPointCountableCsStarNetwork(H)', 'open-premises'],
 ['Given owns(H,M); closedKNetwork(M); pointCountable(M); not closedKNetwork(M); prove hasPointCountableCsStarNetwork(H)', 'inconsistent'],
 ['If B owns D and D is a k-network and D is point-countable and not closedMembers(D), then B has a point-countable cs*-network.', 'no-catalogue-route'],
 ['If R owns N and N is compact-finite and N is a family of closed sets and R is a k-space, must N be closure-preserving?', 'conditional'],
 ['If Q owns G and G is compact-finite and G is a family of closed sets and L is a k-space, must G be HCP?', 'open-premises'],
 ['Does W is HCP imply W is closure-preserving?', 'conditional'],
 ['closurePreserving(B) iff hcp(B)', 'no-catalogue-route','conditional'],
 ['regular(D) iff hausdorff(D)', 'no-catalogue-route','no-catalogue-route'],
 ['If K is regular or K is Hausdorff, must K be first-countable?', 'no-catalogue-route','no-catalogue-route'],
 ['If K is regular and K is compact or K is Hausdorff, must K be first-countable?', 'unsupported-intake'],
 ['If K is regular, then K is Hausdorff or K is compact.', 'unsupported-intake'],
 ['If K happens to be extremely disconnected, must K be countable?', 'unsupported-intake'],
 ['If K is not regular, must K be Hausdorff?', 'unsupported-intake'],
 ['If regular(K) and hcp(K), then closurePreserving(K).', 'unsupported-intake'],
 ['If p is an open and closed surjection from A to B and A is weakly first-countable and B is T1 and p has finite fibre boundaries, must B be weakly first-countable?', 'conditional'],
 ['If p is an open and closed surjection from A to B and A is weakly first-countable and B is T1 and r has finite fiber boundaries, must B be weakly first-countable?', 'open-premises'],
 ['If q is a quotient map from V onto U and V is weakly first-countable and V is Hausdorff and onePointLiftsEverySequence(q), must U be weakly first-countable?', 'conditional'],
 ['If q is a quotient map from V onto U and V is weakly first-countable and V is Hausdorff and onePointLiftsEverySequence(q), must W be weakly first-countable?', 'no-catalogue-route'],
 ['If T is regular and R admits a local Scott pair-shrink, then the Isbell topology on C(R,T) is regular.', 'conditional'],
 ['If T is regular and U admits a local Scott pair-shrink, then the Isbell topology on C(R,T) is regular.', 'open-premises'],
 ['If K is S-harmonic and completelyRegularT1Reflection(K) and S has a path with observable endpoints, must K be consonant?', 'conditional'],
 ['If K is S-harmonic and completelyRegularT1Reflection(S) and S has a path with observable endpoints, must K be consonant?', 'open-premises'],
 ['Does every k-semi-stratifiable space have a sigma-closure-preserving k-network?', 'no-catalogue-route'],
 ['Is a k-space with a sigma-HCP k-network exactly a closed image of a g-metrizable space?', 'no-catalogue-route','no-catalogue-route','no-catalogue-route'],
 ['If owns(BridgeWitness1,A), then hasPointCountableCsStarNetwork(BridgeWitness1).', 'unsupported-intake'],
 ['Let W be an open and closed image of a weakly first-countable space N; also consider the case where W is compact. Must W be weakly first-countable?', 'unsupported-intake'],
 ['For arbitrary U and regular V, must the Isbell topology on C(U,V) be regular?', 'open-premises'],
];
for(const [text,...want] of controls)test(text,()=>is(text,...want));
test('a topology query composes two quotients with new names and a declared explicit witness',()=>{
  const c=is('Given quotient(f,C,D); quotient(g,D,E); weakFirstCountable(C); T1(D); T1(E); finiteFiberBoundaries(f); finiteFiberBoundaries(g); prove weakFirstCountable(E)','conditional').cases[0];
  const trace=JSON.stringify(c.candidates[0].proof);
  assert.match(trace,/finiteFiberBoundaries\(f\)/);assert.match(trace,/finiteFiberBoundaries\(g\)/);
  assert.equal(c.candidates[0].missing.length,0);
});
test('an unrelated map cannot be substituted when the intermediate target is given',()=>{
  const c=is('Given quotient(f,C,D); quotient(g,D,E); weakFirstCountable(C); T1(D); T1(E); finiteFiberBoundaries(f); finiteFiberBoundaries(r); prove weakFirstCountable(E)','open-premises').cases[0];
  assert.ok(c.candidates.some(x=>x.missing.includes('finiteFiberBoundaries(g)')));
});
test('an independent non-topology library plugs in without changing the reader or planner',()=>{
  const knowledge={vocabulary:{divides:['integer','integer']},templates:[{id:'div.trans',hyps:['divides($a,$b)','divides($b,$c)'],out:'divides($a,$c)',source:'If b=am and c=bn, then c=a(mn).',evidence:'elementary proof'}]};
  const r=analyze('divides(A,B) and divides(B,C) => divides(A,C)',knowledge);
  assert.equal(r.cases[0].state,'conditional');
  const bad=analyze('divides(A,B) and divides(D,C) => divides(A,C)',knowledge);
  assert.notEqual(bad.cases[0].state,'conditional');
});
test('grounding bound is neither abstention nor a missing hypothesis',()=>{
 const knowledge={vocabulary:{p:['o'],q:['o','o','o']},templates:[{id:'many',hyps:['q($x,$y,$z)'],out:'p($x)',source:'synthetic',evidence:'test only'}]};
 const given=Array.from({length:10},(_,i)=>'q(A,O'+i+',A)').join('; ');
 const c=analyze('Given '+given+'; prove p(A)',knowledge).cases[0];
 assert.equal(c.state,'search-limit');
});
test('a trusted rule with an unbound output is rejected, not reported as a verified step',()=>{
  const knowledge={vocabulary:{p:['o'],q:['o']},templates:[{id:'bad',hyps:['p($x)'],out:'q($y)',source:'test',evidence:'test'}]};
  assert.throws(()=>searchCases(parseQuestion('p(X) => q(Y)',knowledge.vocabulary),knowledge),/Unbound output/);
});

test('one map cannot silently change its endpoints within a case',()=>{
  is('Given quotient(f,A,B); openClosedSurjection(f,A,C); prove weakFirstCountable(C)','unsupported-intake');
});
test('the same engine composes geometric/relational rules from a separate registry',()=>{
  const knowledge={vocabulary:{edge:['vertex','vertex'],reachable:['vertex','vertex']},templates:[
    {id:'walk.edge',anchors:[{premise:0,alternates:[]}],hyps:['edge($a,$b)'],out:'reachable($a,$b)',source:'Length-one path',evidence:'definition'},
    {id:'walk.join',anchors:[{premise:1,alternates:[]}],hyps:['reachable($a,$b)','edge($b,$c)'],out:'reachable($a,$c)',source:'Append the last edge',evidence:'elementary proof'}
  ]};
  const c=analyze('edge(A,B) and edge(B,C) and edge(C,D) => reachable(A,D)',knowledge).cases[0];
  assert.equal(c.state,'conditional');
  const missing=analyze('edge(A,B) and edge(C,D) => reachable(A,D)',knowledge).cases[0];
  assert.notEqual(missing.state,'conditional');
});
