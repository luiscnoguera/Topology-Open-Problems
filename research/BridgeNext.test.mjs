import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {explain} from './next/explain.mjs';
import {check,loss} from './next/loss.mjs';

const ask=async spec=>(await explain({schema:'bridge-request.v1',...spec})).cases[0];
const load=name=>JSON.parse(readFileSync(new URL('./next/'+name+'.json',import.meta.url)));
test('legacy stdout including register and summary',()=>{
  for(const [args,hash] of [[[],'a199dd56dd86362dd50e1ee19e96f65192a54f2e01cb560a39067416725a2342'],
    [['--summary'],'18359ecfeb3f09932a79eefb11e5ad4cc73866c4830aa0727209170f702eec63']]){
    const r=spawnSync(process.execPath,['research/BridgeProIntake.mjs',...args]);
    assert.equal(r.status,0,r.stderr.toString());
    assert.equal(createHash('sha256').update(r.stdout).digest('hex'),hash);
  }
});
test('wrong family and conditional return',async()=>{
  const [r]=(await ask(load('network'))).routes;
  assert.equal(r.first.atom,'pointCountable(E)');
  assert.equal(r.steps[0].substitution.$p,'E');
  assert.equal(r.repairs[0].kind,'identity');
  assert.deepEqual(r.afterFirst,[r.returnsTo]);
  assert.equal(r.steps[0].revision.length,40);
});
test('closed label missing then supplied, extra premise never assumed',async()=>{
  const base=load('label');
  const c=await ask({...base,translatedPremises:['closedLabel(L)']});
  assert.equal(c.extra[0].atom,c.routes[0].first.atom);
  assert.equal(c.routes[0].repairs[0].minimumUniverse,2);
  const ok=await ask({...base,premises:[...base.premises,'closedLabel(L)']});
  assert.equal(ok.routes[0].first,null);
  assert.deepEqual(ok.observations,[]);
});
test('unsupported direction, incidence, topology, external objects and ranks',async()=>{
  for(const [goal,proxy,kind] of [['equivalent','implies','reverse'],['subset','meets','containment'],
    ['commonSubsequence','eachSubsequence','subsequence'],['inModel','external','context'],
    ['commonWitness','eachWitness','common'],['originalOpen','weakOpen','context'],
    ['avoidsClosure','avoidsPoints','avoid']]){
    const c=await ask({goal:goal+'(A,B)',premises:[proxy+'(A,B)']});
    assert.equal(c.observations[0].kind,kind);
    assert(!c.routes.some(r=>!r.pending.length));
  }
});
test('bounded absence and corrupted model',()=>{
  assert.equal(loss('common',1).status,'not-found');
  const p=loss('common').packet;
  p.rows[1].actual.push('0');
  assert(!check('common',p));
});
test('inconsistent data and budget exhaustion abstain',async()=>{
  assert.equal((await ask({...load('network'),budget:1})).reason,'budget');
  assert.equal((await ask({text:'Given kSpace(A); not kSpace(A); prove kSpace(A)'})).state,'inconsistent');
});
test('shared variables, cycle, and alternative binding',async()=>{
  const k={vocabulary:{target:['space'],has:['space','set'],good:['set']},
    templates:[{id:'pair',source:'local',evidence:'unverified',hyps:['has($x,$s)','good($s)'],out:'target($x)'},
      {id:'loop',source:'local',evidence:'unverified',hyps:['target($x)'],out:'target($x)'}]};
  const spec={knowledge:k,premises:['has(X,A)','has(X,B)','good(B)'],goal:'target(X)'};
  for(const opts of [{},{index:false},{forward:false}]){
    const [r]=(await ask({...spec,...opts})).routes;
    assert.equal(r.steps[0].substitution.$s,'B');
    assert.equal(r.first,null);
  }
});
import {report} from './next/report.mjs';
test('failed instance is distinct from the actual remaining theorem',()=>{
  const raw=load('lean-results').runs.frontier;
  const r=report({status:raw.status,stdout:raw.out,stderr:''},raw.ms);
  assert.equal(r.routes.length,4);
  assert.equal(r.routes[3].first,"IsClosed (f '' A)");
  assert(r.routes[3].applicationDiagnostics.some(d=>d.category==='instance'));
  assert.equal(r.routes[3].classification,'research-hypothesis');
  assert.equal(report({status:1,stdout:'',stderr:'Error: spawnSync lake ETIMEDOUT'},5).diagnostics[0].category,'budget');
});
test('direction of topology comparison and use of same support',async()=>{
  const route=(await ask({goal:'originalOpen(U,C)',premises:['weakOpen(U,C)']})).routes[0];
  assert.equal(route.first.atom,'originalFiner(C)');
  const ok=await ask({goal:'commonWitness(A,B)',premises:['eachWitness(A,B)','subset(A,B)']});
  assert.equal(ok.routes[0].first,null);
});
test('500 seeded cyclic Horn graphs agree with independent least-model closure',async()=>{
  let seed=959;
  function int(n){seed=(seed*16807)%2147483647;return seed%n;}
  const a=i=>'a'+i+'(X)';
  const vocabulary=Object.fromEntries(Array.from({length:8},(_,i)=>['a'+i,['space']]));
  for(let i=0;i<500;i++){
    const templates=Array.from({length:10},(_,j)=>({id:'r'+j,source:'test',evidence:'synthetic',
      hyps:Array.from({length:1+int(3)},()=>a(int(8))),out:a(int(8))}));
    const premises=[a(int(7)),a(int(7))],goal=a(7);
    function saturate(start){
      const facts=new Set(start);
      for(let k=0;k<8;k++)for(const r of templates)if(r.hyps.every(h=>facts.has(h)))facts.add(r.out);
      return facts.has(goal);
    }
    const c=await ask({knowledge:{vocabulary,templates},goal,premises});
    assert.notEqual(c.reason,'budget');
    assert.equal(c.routes.some(r=>!r.first),saturate(premises));
    for(const r of c.routes)assert(saturate([...premises,...r.pending.map(x=>x.atom)]));
  }
});
