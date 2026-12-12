// Run only the reviewed file alongside this script. No external proof inputs.
import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {runBridgeGoalFile} from '../BridgeGoalSearch.mjs';
const source=readFileSync(new URL('Holdout.lean',import.meta.url),'utf8');
const sha256=createHash('sha256').update(source).digest('hex');
assert.equal(sha256,'4500004c4fcb114413be9d3d0e72a3972702a73bbd6c2780c37d44fdeea6c4c9');
const dir=mkdtempSync(join(tmpdir(),'general-'));
const data={sha256,runs:{}};
try{
  for(const mode of ['discover','search']){
    const file=join(dir,mode+'.lean');
    writeFileSync(file,source.replaceAll('bridge_discover','bridge_'+mode));
    const r=runBridgeGoalFile(file,{frontier:true});
    const log=(r.stdout+r.stderr).replaceAll(dir,'<temporary>');
    const blocks=[],replayed=[];
    for(const [,term,name,axs] of log.matchAll(/Try this: exact\s+([\s\S]*?)\n'([A-Za-z]+)' depends on axioms: (\[[^\n]*\])/g)){
      if(axs.includes('sorryAx')||term.includes('error:'))continue;
      const header=source.match(new RegExp('theorem '+name+' [\\s\\S]*? := by\\n'))[0];
      blocks.push(header+'  exact '+term.replaceAll('\n','\n  ')+'\n#print axioms '+name);
      replayed.push(name);
    }
    const proof='import Mathlib\nopen Set\n'+blocks.join('\n\n')+'\n';
    assert(!/\b(sorry|admit|axiom|bridge_discover|bridge_search)\b/.test(proof));
    const path=join(dir,'Replay.lean');
    writeFileSync(path,proof);
    const check=spawnSync('lake',['env','lean','-DwarningAsError=true',path],{encoding:'utf8',timeout:180000});
    assert.equal(check.status,0,check.stdout+check.stderr);
    for(const name of replayed)assert.match(check.stdout,new RegExp("'"+name+"' (does not depend on any axioms|depends on axioms: \\[(?:(?:propext|Classical.choice|Quot.sound)(?:, )?)*\\])"));
    const negative=source.split('\n').findLastIndex(l=>l.trim()==='bridge_discover')+1;
    assert(log.includes('.lean:'+negative+':2: error:'),log.slice(-400));
    data.runs[mode]={status:r.status,log,replayed,proof,axioms:check.stdout};
    console.log(mode,replayed);
  }
  writeFileSync(new URL('holdout-results.json',import.meta.url),JSON.stringify(data,null,2)+'\n');
}finally{rmSync(dir,{recursive:true,force:true});}
