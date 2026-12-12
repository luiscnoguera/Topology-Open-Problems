import { readFileSync, writeFileSync, mkdtempSync, rmSync, statSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';

const MATHLIB='c44e0c8ee63ca166450922a373c7409c5d26b00b';
const settings={encoding:'utf8',maxBuffer:4*1024*1024};

/**
 * Execute a trusted local Lean source file in the user's Lake workspace.
 * Never pass remote manuscripts, chat inputs, or catalogue hits as Lean code.
 */
export function runBridgeGoalFile(file,{cwd=process.cwd(),frontier=false}={}){
  if(typeof file!=='string'||!file.endsWith('.lean')) throw Error('Expected a trusted local .lean file');
  const absolute=resolve(cwd,file);
  const info=statSync(absolute);
  if(!info.isFile()||info.size>256*1024) throw Error('Expected a regular .lean file of at most 256 KiB');
  const lakeManifest=JSON.parse(readFileSync(join(cwd,'lake-manifest.json'),'utf8'));
  if(lakeManifest.packages?.find(p=>p.name==='mathlib')?.rev!==MATHLIB)
    throw Error('Use a Lake workspace with cached Mathlib 4.19.0 at '+MATHLIB);
  const v=spawnSync('lake',['env','lean','--version'],{...settings,cwd,timeout:15000});
  if(v.status!==0||!v.stdout?.includes('commit 6caaee842e94'))
    throw Error('Expected Lean 4.19.0 in the Lake workspace'+(v.error?': '+v.error.message:''));
  const body=readFileSync(absolute,'utf8').replace(/^import Mathlib[ \t]*\r?\n/,'');
  if(/^[ \t]*import\b/m.test(body))
    throw Error('Goal file is appended to an existing Mathlib module; omit additional imports');
  const prefix=readFileSync(new URL('./BridgeGoalKernel.lean',import.meta.url),'utf8')+
    (frontier?'\n'+readFileSync(new URL('./next/Frontier.lean',import.meta.url),'utf8'):'');
  const dir=mkdtempSync(join(tmpdir(),'bridge-goal-'));
  try{
    const combined=join(dir,'BridgeGoalRun.lean');
    writeFileSync(combined,prefix+'\n'+body);
    const r=spawnSync('lake',['env','lean','-DwarningAsError=true',combined],{...settings,cwd,timeout:180000});
    const offset=prefix.split('\n').length;
    const diagnostic=out=>(out??'').split('\n').map(line=>{
      if(!line.startsWith(combined+':')) return line;
      return line.replace(/^[^:]+:(\d+):(\d+):/,(_all,row,col)=>{
        const n=Number(row)-offset;
        return n>0?absolute+':'+n+':'+col+':':'BridgeGoalKernel.lean:'+row+':'+col+':';
      });
    }).join('\n');
    return {status:r.status??1,stdout:diagnostic(r.stdout),
      stderr:diagnostic(r.stderr)+(r.error?'\n'+r.error.message+'\n':'')};
  }finally{
    rmSync(dir,{recursive:true,force:true});
  }
}
