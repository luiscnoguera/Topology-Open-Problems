import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {analyzeReformulations} from './BridgeReformulation.mjs';
const schema='bridge-reformulation.v1';
const cli=fileURLToPath(new URL('./BridgeReformulation.mjs',import.meta.url));
const fixture=JSON.parse(readFileSync(new URL('./BridgeReformulationExamples.json',import.meta.url),'utf8'));
const one=q=>analyzeReformulations({schema,cases:[{id:'test',...q}]}).cases[0];
const row=(id,base,v,color,decision)=>({id,values:{base,v,color},decision});
const quotient=(rows, candidates=[{feature:'v',cost:1},{feature:'color',cost:3}])=>(
  one({mode:'quotient',objective:'decision',keep:['base'],rows,candidates}));
test('P20 finite control exhibits the collapsed fiber, then recovers all original identifiers',()=>{
  const r=analyzeReformulations(fixture).cases[0];
  assert.equal(r.status,'recovered-after-repair');
  assert.deepEqual(r.firstCollision.witnesses,['x0','x1']);
  assert.deepEqual(r.repair.addObservations,['integer-level']);
  assert.equal(r.repair.cost,1);
  assert.equal(r.recoveryTable.length,4);
});
test('fixed-point recovery is distinguished from a single pass',()=>{
  const r=analyzeReformulations(fixture).cases[1];
  assert.deepEqual(r.results.map(g=>g.firstRound),[1,2]);
  assert(!r.onePass.includes('corner is reached'));
  assert.deepEqual(r.results[1].certificate.map(x=>x.atom),r.fixedPoint);
});
test('a pair indistinguishable under all permitted features blocks recovery',()=>{
  const r=quotient([row('a',0,1,0,true),row('b',0,1,0,false)]);
  assert.equal(r.status,'insufficient-candidate-observations');
  assert.deepEqual(r.blockingPair.witnesses,['a','b']);
  assert.deepEqual(r.blockingPair.distinguishableBy,[]);
  assert.equal(r.repair,null);
});
test('consistent decision on a fiber needs no extra information',()=>{
  const r=quotient([row('a',0,1,0,true),row('b',0,2,1,true),row('c',1,1,0,false)]);
  assert.equal(r.status,'already-recoverable');
  assert.equal(r.repair.cost,0);
  assert.equal(r.recoveryTable.length,2);
});
test('cannot silently accept absent labels, duplicate IDs or duplicate features',()=>{
  assert.throws(()=>quotient([row('a',0,1,0,true),row('a',0,2,1,false)]),/Duplicate witness/);
  assert.throws(()=>quotient([{id:'a',decision:0,values:{base:0,v:1}}]),/Missing or invalid/);
  assert.throws(()=>quotient([row('a',0,1,0,true)],[{feature:'base',cost:1}]),/must be distinct/);
  assert.throws(()=>quotient([{id:'a',values:{base:0,color:1,v:1}}]),/needs a decision/);
});
test('multi-premise rules cannot use newly derived facts in the same round',()=>{
  const r=one({mode:'saturation',initial:['a','b'],goals:['e','z'],rules:[
    {name:'3',if:['c','d'],then:'e'},
    {name:'2',if:['b','c'],then:'d'},
    {name:'1',if:['a'],then:'c'},
    {name:'cycle-1',if:['z'],then:'q'},
    {name:'cycle-2',if:['q'],then:'z'},
  ]});
  assert.equal(r.results[0].firstRound,3);
  assert.equal(r.results[1].status,'not-derived-in-supplied-rules');
});
test('a rule with no premises enters at round one, not among initial facts',()=>{
  const r=one({mode:'saturation',initial:[],goals:['a'],rules:[{name:'zero',if:[],then:'a'}]});
  assert.equal(r.results[0].firstRound,1);
});
test('suggestions require every reviewed cue and never certify a theorem',()=>{
  const a=analyzeReformulations(fixture);
  assert.deepEqual(a.cases[2].suggestions.map(s=>[s.id,s.status]),[['essential-incidences','proposed-not-proved']]);
  assert.equal(a.cases[3].suggestions[0].id,'preserve-premises-break-target');
  assert.equal(one({mode:'suggest',statement:'P82 words alone: point-countability and finite covers',signals:[]}).status,'abstained');
  assert.throws(()=>one({mode:'suggest',statement:'example',signals:[{tag:'finite-covers'}]}),/provenance/);
});
test('stdin and file CLI are deterministic, with failures only on stderr',()=>{
  const a=spawnSync(process.execPath,[cli,'-'],{input:JSON.stringify(fixture),encoding:'utf8'});
  const b=spawnSync(process.execPath,[cli,fileURLToPath(new URL('./BridgeReformulationExamples.json',import.meta.url))],{encoding:'utf8'});
  assert.equal(a.status,0); assert.equal(b.status,0); assert.equal(a.stdout,b.stdout);
  assert.equal(a.stderr,''); assert.equal(JSON.parse(a.stdout).cases.length,4);
  const bad=spawnSync(process.execPath,[cli,'-'],{input:'{}',encoding:'utf8'});
  assert.equal(bad.status,1); assert.equal(bad.stdout,''); assert.match(bad.stderr,/v1 packet/);
});
test('weighted repair agrees with an independent exhaustive pair oracle on 200 generated packets',()=>{
  let state=327633;
  const rng=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>10)%n;};
  const candidates=Array.from({length:6},(_,i)=>({feature:'f'+i,cost:i%3+1}));
  let impossible=0, noRepair=0, repaired=0;
  for(let k=0;k<200;k++) {
    const rows=Array.from({length:5+rng(9)},(_,i)=>({id:'w'+i,decision:k%10===0?true:rng(3),
      values:Object.fromEntries(['base',...candidates.map(c=>c.feature)].map(name=>[name,rng(2)]))}));
    const r=one({mode:'quotient',objective:'decision',keep:['base'],rows,candidates});
    const options=[];
    for(let m=0;m<(1<<candidates.length);m++){
      const pick=candidates.filter((_,i)=>m&(1<<i));
      const ok=rows.every((a,i)=>rows.slice(i+1).every(b=>a.decision===b.decision ||
        a.values.base!==b.values.base || pick.some(c=>a.values[c.feature]!==b.values[c.feature])));
      if(ok) options.push({features:pick.map(c=>c.feature),cost:pick.reduce((s,c)=>s+c.cost,0)});
    }
    options.sort((a,b)=>a.cost-b.cost||a.features.length-b.features.length||a.features.join().localeCompare(b.features.join()));
    if(!options.length){impossible++;assert.equal(r.repair,null);assert(r.blockingPair);continue;}
    if(options[0].cost===0)noRepair++; else repaired++;
    assert.equal(r.repair.cost,options[0].cost);
    assert.deepEqual(r.repair.addObservations,options[0].features);
  }
  assert(impossible>0&&noRepair>0&&repaired>0);
});
