import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { auditIncidence } from './BridgeIncidence.mjs';

function packet(rows, fields = {}) {
  return {schema:'bridge-incidence.v1', points:['a','b','c'], rows, ...fields};
}
test('closure proxy invents a common witness', () => {
  const r = auditIncidence(packet([
    {id:'even', actual:['a'], proxy:['a','c']},
    {id:'odd', actual:['b'], proxy:['b','c']}
  ]));
  assert.deepEqual(r.actual.witness, ['a','b']);
  assert.deepEqual(r.proxy.witness, ['c']);
  assert.deepEqual(r.proxyWitnessMissesActual, ['even','odd']);
});
test('sampled ranks allow witnesses to switch inside a row', () => {
  const r = auditIncidence(packet([
    {id:'sequence', actual:[], steps:[{id:'1',hits:['a']},{id:'2',hits:['b']}]}
  ]));
  assert.equal(r.sampled.perStep.minimumSize, 2);
  assert.equal(r.sampled.consistentWithinRow.status, 'impossible');
  assert.deepEqual(r.rows[0].firstNonNestedPair, ['1','2']);
});
test('nested finite truncations can still invent an actual witness', () => {
  const r = auditIncidence(packet([
    {id:'g', actual:['c'], steps:[{id:'1',hits:['a','b','c']},{id:'2',hits:['a','c']}]},
    {id:'h', actual:['b'], steps:[{id:'1',hits:['a','b']}]}
  ]));
  assert.equal(r.actual.minimumSize, 2);
  assert.deepEqual(r.sampled.consistentWithinRow.witness, ['a']);
  assert.deepEqual(r.consistentWitnessMissesActual, ['g','h']);
  assert.deepEqual(r.rows[0].sampledOnly, ['a']);
  assert.equal(r.rows[0].firstNonNestedPair, null);
});
test('budget cutoff never certifies optimality or infeasibility', () => {
  const r = auditIncidence(packet([{id:'g',actual:['a']}], {maxStates:0}));
  assert.equal(r.actual.status,'budget-exhausted');
  assert.equal(r.actual.minimumSize,null);
  assert.deepEqual(r.actual.witness,['a']);
});
test('partial samples are not reported as a global audit', () => {
  const r = auditIncidence(packet([{id:'g',actual:['a'],steps:[{id:'1',hits:['a']}]},{id:'h',actual:['b']}]));
  assert.equal(r.sampled,null);
});
test('reject duplicate labels, unknown points and partial or invalid proxies', () => {
  assert.throws(() => auditIncidence(packet([{id:'x',actual:['z']}])), /unknown/);
  assert.throws(() => auditIncidence(packet([{id:'x',actual:[]},{id:'x',actual:[]}])), /distinct/);
  assert.throws(() => auditIncidence(packet([{id:'x',actual:['a'],proxy:['b']}])), /contain actual/);
  assert.throws(() => auditIncidence(packet([{id:'x',actual:[],proxy:[]},{id:'y',actual:[]}])), /y.proxy/);
});
test('P92 and m460 controls reproduce via the standalone CLI', () => {
  for (const filename of ['P92','M460']) {
    const file = new URL('./BridgeIncidenceExamples/' + filename + '.json', import.meta.url);
    const input = readFileSync(file,'utf8');
    const cli = new URL('./BridgeIncidence.mjs', import.meta.url);
    const run = spawnSync(process.execPath,[cli.pathname],{input,encoding:'utf8'});
    assert.equal(run.status,0,run.stderr);
    const result = JSON.parse(run.stdout);
    assert.deepEqual(result,auditIncidence(JSON.parse(input)));
    assert.deepEqual(result,JSON.parse(readFileSync(new URL('./BridgeIncidenceExamples/' + filename + '.result.json',import.meta.url),'utf8')));
  }
});
test('600 seeded finite families agree with exhaustive subset oracle', () => {
  let state = 68129;
  const random = n => {
    state = (Math.imul(state,1664525) + 1013904223) >>> 0;
    return (state >>> 12) % n;
  };
  const points = ['a','b','c','d','e','f','g'];
  for (let trial=0; trial<600; trial++) {
    const rows = Array.from({length:1+random(10)},(_,i)=>({id:String(i),actual:points.filter(()=>random(4)!==0)}));
    let best = Infinity;
    for (let mask=0;mask<(1<<points.length);mask++) {
      const chosen = points.filter((_,i)=>mask & (1<<i));
      if (rows.every(row=>row.actual.some(x=>chosen.includes(x)))) best=Math.min(best,chosen.length);
    }
    const {actual:r} = auditIncidence(packet(rows,{points}));
    assert.equal(r.minimumSize,Number.isFinite(best) ? best : null);
    if (r.witness) assert.ok(rows.every(row=>row.actual.some(x=>r.witness.includes(x))));
  }
});
