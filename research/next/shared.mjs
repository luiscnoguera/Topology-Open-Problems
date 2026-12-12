import {runBridgeGoalFile} from '../BridgeGoalSearch.mjs';
import {report} from './report.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync} from 'node:fs';
const results={};
for(const [name,first] of [['Shared',null],['Missing','closure A ≤ U'],['Weak','IsClosed U']]){
  const start=performance.now();
  const result=runBridgeGoalFile('research/next/'+name+'.lean',{frontier:true});
  const r=report(result,performance.now()-start);
  assert.equal(r.status,first===null?0:1,r.stdout+r.stderr);
  assert.equal(r.routes.length,1);
  assert.equal(r.routes[0].first,first);
  if(!first)assert.match(result.stdout,/Try this: exact Disjoint.mono hp \(closure_minimal ht hD\) hd/);
  results[name]={status:r.status,route:r.routes[0],elapsedMs:r.elapsedMs};
}
const replay=spawnSync('lake',['env','lean','-DwarningAsError=true','research/next/SharedReplay.lean'],
  {encoding:'utf8',timeout:180000});
assert.equal(replay.status,0,replay.stdout+replay.stderr);
assert.match(replay.stdout,/'separatedTails' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
results.replay=replay.stdout;
writeFileSync(new URL('shared-results.json',import.meta.url),JSON.stringify(results,null,2)+'\n');
