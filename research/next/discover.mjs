import {runBridgeGoalFile} from '../BridgeGoalSearch.mjs';
import {report} from './report.mjs';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';
for(const [name,expected] of [['Discover',null],['DiscoverMissing','closure A ≤ U']]){
  const file='research/next/'+name+'.lean';
  const input=readFileSync(file,'utf8');
  assert(!/Disjoint\.mono|closure_minimal|bridge_frontier/.test(input));
  const t=performance.now();
  const run=report(runBridgeGoalFile(file,{frontier:true}),performance.now()-t);
  console.log(JSON.stringify(run.routes));
  assert.equal(run.status,expected?1:0,run.stdout);
  assert.equal(run.routes.length,1);
  assert.equal(run.routes[0].first,expected);
  if(!expected)assert.match(run.stdout,/Try this: exact Disjoint\.mono hp \(closure_minimal ht hD\) hd/);
}
const replay=spawnSync('lake',['env','lean','-DwarningAsError=true','research/next/SharedReplay.lean'],
  {encoding:'utf8',timeout:180000});
assert.equal(replay.status,0,replay.stdout+replay.stderr);
assert.match(replay.stdout,/'separatedTails' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
console.log(replay.stdout);
