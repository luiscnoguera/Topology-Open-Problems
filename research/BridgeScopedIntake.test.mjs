import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cards,scopes } from './BridgeFiftyScopes.mjs';
import { runScoped,runRegister,fingerprint } from './BridgeScopedIntake.mjs';
const facts = (...atoms) => atoms.map(atom=>({atom,status:'assumed',source:'test premise'}));
const at = (id,index=0) => structuredClone(scopes[id].cases[index]);
const run = q => runScoped({cases:[q]},cards)[0];
const missing = q => run(q).candidates.map(x=>x.missing.join(',')).sort();
test('P48 keeps normality and countable paracompactness in separate branches',()=>{
  assert.deepEqual(missing(at('P48')),['universalOneHitUnderCP(Psi)']);
  assert.deepEqual(missing(at('P48',1)),['universalOneHitUnderNormal(Psi)']);
});
test('P83 counts the actual closure family, not the original or an unrelated one',()=>{
  const q=at('P83');
  q.facts.push(...facts('pointCountable(other)','closedKNetwork(other)'));
  assert.deepEqual(missing(q),['closedKNetwork(P)','pointCountable(closure_P)'].sort());
  q.facts.push(...facts('pointCountable(closure_P)'));
  assert.equal(run(q).state,'conditional');
  assert.equal(run(q).candidates.some(c=>c.missing.length===0 && c.proof.theorem==='P83.tail.afterClosure'),true);
});
test('P92 neither a wrong map nor compact source discharges the map-specific premises',()=>{
  for (let i=0;i<2;i++){
    const q=at('P92',i);
    q.facts.push(...facts('finiteFiberBoundaries(g)'));
    assert.deepEqual(missing(q),['finiteFiberBoundaries(f)','onePointLiftsEverySequence(f)']);
    q.facts.push(...facts('finiteFiberBoundaries(f)'));
    assert.equal(run(q).state,'conditional');
  }
});
test('P87 chains two audited layers but never promotes a component to the whole theorem',()=>{
  const c=run(at('P87'));
  assert.equal(c.scope,'component');
  assert.equal(c.candidates[0].proof.theorem,'Network.closurePreserving');
  assert.equal(c.candidates[0].proof.children[0].theorem,'Network.compactFinite');
});
test('unsupported or changed statement refuses the typed fixture, even with same ID',()=>{
  const sample=at('P60');
  const source={id:'P60',statement:'Original fixture'};
  const lookup={P60:{cases:[sample],statementSHA256:fingerprint(source.statement)}};
  assert.equal(runRegister([source],lookup,cards)[0].state,'scoped-search');
  assert.equal(runRegister([{...source,statement:'Negation or altered quantifier'}],lookup,cards)[0].state,'unsupported-intake');
  assert.equal(runRegister([{...source,id:'other'}],lookup,cards)[0].state,'unsupported-intake');
});
test('intake distinguishes supported syntax without any route from an open-premise route',()=>{
  const q={...at('P87'),goal:'unrelated(X)'};
  assert.equal(run(q).state,'no-catalogue-route');
  assert.throws(()=>run({...q,askable:['unrelated(X)']}),/goal itself/);
});
