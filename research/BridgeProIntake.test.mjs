import assert from 'node:assert/strict';
import { test } from 'node:test';
import { readFileSync } from 'node:fs';
import { validateCohort,runProCohort } from './BridgeProIntake.mjs';
const rows=JSON.parse(readFileSync(new URL('./BridgeProRegister.json',import.meta.url)));
const requests=[];
const out=await runProCohort(rows,{search:q=>{requests.push(q);return ['untrusted lexical test hit'];}});
const at=id=>out.rows.find(x=>x.id===id);
test('all fifty exact rows are accepted; both catalogue directions are invoked per row',()=>{
  assert.equal(out.summary.accepted,50);
  assert.equal(out.summary.reviewedGoalUnits,60);
  assert.deepEqual(requests,rows.flatMap(r=>[r.premiseQuery,r.goalQuery]));
  assert.ok(out.rows.every((o,i)=>o.statement===rows[i].statement));
});
test('wrong cohort, repeated ID or negated statement cannot use a reviewed scope',()=>{
  assert.throws(()=>validateCohort(rows.slice(1)),/exact fifty/);
  assert.throws(()=>validateCohort([rows[0],...rows.slice(0,-1)]),/duplicate/);
  assert.throws(()=>validateCohort([{...rows[0],statement:'Not: '+rows[0].statement},...rows.slice(1)]),/does not match/);
  assert.throws(()=>validateCohort([{...rows[0],id:'P49'},...rows.slice(1)]),/Unexpected/);
});
test('P48 alternatives stay separate and P92 compactness belongs only to the source subcase',()=>{
  const p=at('P48').intake.reviewedGoalUnits;
  assert.deepEqual(p.map(x=>x.label),['normal','countably paracompact']);
  assert.ok(!p[0].premises.some(x=>x.includes('countably paracompact')));
  const q=at('P92').intake.reviewedGoalUnits;
  assert.ok(!q[0].premises.some(x=>x.includes('compact')));
  assert.ok(q[1].premises.includes('the source X is compact'));
});
test('equivalence and prescribed proof require both directions',()=>{
  for(const id of ['P86','P25']){
    assert.deepEqual(at(id).intake.reviewedGoalUnits.map(x=>x.direction),['forward','reverse']);
  }
  assert.ok(at('P25').intake.reviewedGoalUnits.every(x=>x.method==='elementary submodels'));
  assert.deepEqual(at('P86').automaticReader.cases.map(x=>x.state),['no-catalogue-route','conditional','conditional']);
});
test('quantifiers, stronger conditions and research regimes are not collapsed',()=>{
  assert.equal(at('P70').intake.reviewedGoalUnits.length,3);
  assert.match(at('P68').intake.reviewedGoalUnits[0].goal,/one target Z.*every Y/);
  assert.match(at('P1').intake.reviewedGoalUnits[0].regime,/relative consistency/);
  assert.equal(at('P37').intake.reviewedGoalUnits.length,2);
  assert.match(at('P36').intake.reviewedGoalUnits[1].goal,/supremum/);
  assert.match(at('P1001').intake.reviewedGoalUnits[0].sourceCaveat,/not draft marginal 1001/);
  for(const id of ['P88','P89']){
    const route=at(id).reviewedBridgeSearch[0];
    assert.equal(route.scope,'special-case');
    assert.equal(route.state,'open-premises');
    assert.equal(route.candidates[0].missing.length,1);
  }
});
test('lexical hits and previously known derivations are never counted as new executable proofs',()=>{
  assert.equal(at('P2').flags.route,false);
  assert.equal(at('P2').lexicalRetrieval.state,'search-hits-not-proof-evidence');
  assert.equal(at('P58').scopeOfResult,'prior-evidence-only');
  assert.equal(at('P59').scopeOfResult,'prior-evidence-only');
  assert.equal(out.summary.distinctRowsWithRoutes,20);
  assert.equal(out.summary.rowsWithoutExecutableRoutes,30);
  assert.equal(out.summary.newProblemClosures,0);
  assert.equal(out.summary.leanReplays,0);
});
