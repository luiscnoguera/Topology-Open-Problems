// Only reviewed source files in this directory. Never interpret catalogue or request text.
import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {runBridgeGoalFile} from '../BridgeGoalSearch.mjs';
import assert from 'node:assert/strict';
const dir=mkdtempSync(join(tmpdir(),'bridge-eval-'));
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8');
const rules=read('Frontier.lean').split(/let names := if [^\n]+then\s*(?=#\[)/)[1].split('else names')[0].trim().slice(1).replaceAll('``','').replace(/\s+/g,' ');
const sources=['Probe','Reserved','Negative'].map(n=>read(n+'.lean'));
const methods={frontier:'bridge_frontier []',baseline:'bridge_search',standard:'solve_by_elim (config := {maxDepth := 6}) '+rules};
const clean=s=>s.replaceAll(dir,'<temporary>');
const data={rules,hidden:'No project imports, final declarations, or specialized endpoint lemmas supplied. Standard and frontier receive the same pool. Baseline uses native Mathlib retrieval.',runs:{}};
try{
  for(const [method,tactic] of Object.entries(methods)){
    const file=join(dir,'Cases.lean');
    writeFileSync(file,sources.join('\n').replaceAll('bridge_frontier []',tactic));
    const start=performance.now();
    const r=runBridgeGoalFile(file,{frontier:method==='frontier'});
    const out=clean(r.stdout+r.stderr);
    const run=data.runs[method]={ms:performance.now()-start,status:r.status,out,replays:[]};
    console.log(method,run.ms,out.split('\n').filter(l=>l.includes('error:')).map(x=>x.slice(0,110)));
    // Unsolved examples intentionally make the discovery batch nonzero.
    // Extract only complete terms and replay in a new, tactic-free process.
    const terms=[...out.matchAll(/Try this: exact\s+([\s\S]*?)\n'([A-Za-z]+)' depends on axioms: (\[[^\n]*\])/g)];
    const blocks=[];
    for(const [,term,name,axs] of terms){
      if(axs.includes('sorryAx')||term.includes('error:'))continue;
      const block=sources.join('\n').match(new RegExp('theorem '+name+' [\\s\\S]*? := by\\n'));
      assert(block);
      blocks.push(block[0]+'  exact '+term.replaceAll('\n','\n  ')+'\n#print axioms '+name+'\n');
      run.replays.push(name);
    }
    if(blocks.length){
      const source='import Mathlib\nopen Set\n'+blocks.join('\n');
      assert(!/\b(sorry|admit|axiom|bridge_search|bridge_frontier)\b/.test(source));
      const replay=join(dir,'Replay.lean');
      writeFileSync(replay,source);
      const t=performance.now();
      const test=spawnSync('lake',['env','lean','-DwarningAsError=true',replay],{timeout:180000,encoding:'utf8'});
      run.replayMs=performance.now()-t;
      run.replay=clean(test.stdout+test.stderr);
      assert.equal(test.status,0,run.replay);
      for(const name of run.replays)assert.match(run.replay,new RegExp("'"+name+"' depends on axioms: \\[(?:(?:propext|Classical.choice|Quot.sound)(?:, )?)*\\]"));
      if(method==='frontier')writeFileSync(new URL('Replay.lean',import.meta.url),source);
    }
    writeFileSync(new URL('lean-results.json',import.meta.url),JSON.stringify(data,null,2)+'\n');
  }
  const f=data.runs.frontier;
  const reports=f.out.split('\n').filter(l=>l.includes('BRIDGE_JSON ')).map(l=>JSON.parse(l.split('BRIDGE_JSON ')[1]));
  assert.equal(reports.at(-1).first,"IsClosed (f '' A)");
  assert.deepEqual(f.replays,['returnImage','patchUnion','sampleProduct']);
  assert.equal(f.status,1);
  assert.equal(f.out.match(/error:/g)?.length,1);
}finally{rmSync(dir,{recursive:true,force:true});}
