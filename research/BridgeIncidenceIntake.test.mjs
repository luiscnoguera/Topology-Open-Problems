import assert from 'node:assert/strict';
import { test } from 'node:test';
import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { analyze, defaultKnowledge } from './BridgeCompositional.mjs';
import { runProCohort } from './BridgeProIntake.mjs';

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const knowledge = await defaultKnowledge();
const p92 = 'Let Y be an open and closed image of a weakly first-countable space X. Must Y be weakly first-countable?';
test('the unchanged prose command replays the reviewed P92 diagnostic',()=>{
  const r=analyze(p92,knowledge);
  assert.equal(r.state,'scoped-search');
  assert.equal(r.incidenceAudit.state,'finite-control-only');
  assert.equal(r.incidenceAudit.control.actual.minimumSize,2);
  assert.deepEqual(r.incidenceAudit.control.proxy.missesActual,['g','h']);
  assert.ok(r.cases.every(c=>c.state!=='licensed'));
});
test('typed matching does not mix a wrong source or map, infer openness, or reverse the goal',()=>{
  for(const s of [
    'Given openClosedSurjection(f,X,Y); weakFirstCountable(Z); prove weakFirstCountable(Y)',
    'Given openClosedSurjection(f,X,Z); weakFirstCountable(X); prove weakFirstCountable(Y)',
    'Given quotient(f,X,Y); weakFirstCountable(X); prove weakFirstCountable(Y)',
    'Given openClosedSurjection(f,X,Y); weakFirstCountable(Y); prove weakFirstCountable(X)'
  ]){
    const r=analyze(s,knowledge);
    assert.equal(r.state,'scoped-search',s);
    assert.equal(r.incidenceAudit,undefined,s);
  }
});
test('m460 guidance runs on the regular prose path without changing abstention',()=>{
  const s='Must a separable Hausdorff ω₁-Lindelöf space of countable tightness and countable pseudocharacter have cardinality at most the continuum?';
  const r=analyze(s,knowledge);
  assert.equal(r.state,'unsupported-intake');
  assert.equal(r.incidenceAudit.pattern,'m460');
  assert.equal(r.incidenceAudit.control.eachSample,'optimal');
  assert.equal(r.incidenceAudit.control.sameWitnessInRow,'impossible');
  assert.equal(analyze('Does a separable Hausdorff space have cardinality at most the continuum?',knowledge).incidenceAudit,undefined);
});
test('both existing commands can run new finite data without a separate module command',()=>{
  const fixture = new URL('./BridgeIncidenceExamples/M460.json',import.meta.url);
  const packet = readFileSync(fixture,'utf8');
  const expected=read('./BridgeIncidenceExamples/M460.result.json');
  const run = (file,arg)=>{
    const r=spawnSync(process.execPath,[new URL(file,import.meta.url).pathname,arg],{encoding:'utf8'});
    assert.equal(r.status,0,r.stderr);
    return JSON.parse(r.stdout);
  };
  assert.deepEqual(run('./BridgeProIntake.mjs',fixture.pathname),expected);
  assert.deepEqual(run('./BridgeCompositional.mjs',packet),expected);
});
test('cohort runs the diagnostic by default and keeps caller data distinct from the reviewed control',async()=>{
  const rows=read('./BridgeProRegister.json');
  rows.find(row=>row.id==='P92').incidence=read('./BridgeIncidenceExamples/M460.json');
  const r=await runProCohort(rows,{knowledge,search:()=>[]});
  const q=r.rows.find(row=>row.id==='P92');
  assert.equal(q.incidenceAudit.pattern,'P92');
  assert.equal(q.automaticReader.incidenceAudit,undefined);
  assert.equal(q.providedIncidenceAudit.actual.status,'impossible');
  assert.equal(r.rows.filter(row=>row.incidenceAudit).length,1);
  assert.equal(r.summary.catalogueQueries,100);
  assert.equal(r.summary.distinctRowsWithRoutes,20);
  assert.equal(r.summary.newProblemClosures,0);
});
