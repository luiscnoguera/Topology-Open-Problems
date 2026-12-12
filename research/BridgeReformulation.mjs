import { openSync, readSync, closeSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const SCHEMA = 'bridge-reformulation.v1';
const BASE = 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/5a02ee4bb98924b40ab39d4e8680b7d4ec3f015d/';
const maxBytes = 1024 * 1024;
const fail = message => { throw new Error(message); };
const obj = x => x && typeof x === 'object' && !Array.isArray(x);
const word = x => typeof x === 'string' && x.length > 0 && x.length <= 160;
const str = x => typeof x === 'string' && x.trim().length > 0 && x.length <= 12000;
const scalar = x => x === null || typeof x === 'boolean' ||
  (typeof x === 'string' && x.length <= 1024) || Number.isSafeInteger(x);
const own = (x, key) => Object.hasOwn(x, key);
const uniq = xs => new Set(xs).size === xs.length;
function check(condition, message) { if (!condition) fail(message); }
function tokens(xs, max, label) {
  check(Array.isArray(xs) && xs.length <= max && xs.every(word) && uniq(xs), 'Invalid '+label);
  return xs;
}
const scope = 'finite-input-only';
const sampleObligation = 'Prove the finite encoding covers all allowed original witnesses, and give a lifting or reconstruction argument in the stated direction. No such transfer is inferred here.';

function compareArray(a, b) {
  for (let i = 0; i < Math.min(a.length, b.length); i++) {
    if (a[i] < b[i]) return -1;
    if (a[i] > b[i]) return 1;
  }
  return a.length - b.length;
}

function quotient(q) {
  check(Array.isArray(q.rows) && q.rows.length >= 1 && q.rows.length <= 256, 'Expected 1–256 witness rows');
  check(q.objective === 'decision' || q.objective === 'separate', 'Invalid recovery objective');
  const keep = tokens(q.keep,24,'initial observations');
  check(Array.isArray(q.candidates) && q.candidates.length <= 16 &&
    q.candidates.every(c=>obj(c) && word(c.feature) && Number.isSafeInteger(c.cost) && c.cost >= 1 && c.cost <= 1000000),
    'Expected at most 16 candidate observations with positive integer cost');
  const cs = [...q.candidates].sort((a,b)=>compareArray([a.feature],[b.feature]));
  const names = [...keep,...cs.map(c=>c.feature)];
  check(uniq(names),'Initial and candidate observations must be distinct');
  for (const r of q.rows) {
    check(obj(r) && word(r.id) && obj(r.values) && names.every(n=>own(r.values,n) && scalar(r.values[n])),
      'Missing or invalid witness observation');
    check(q.objective === 'separate' || (own(r,'decision') && scalar(r.decision)), 'Every row needs a decision');
  }
  check(uniq(q.rows.map(r=>r.id)),'Duplicate witness ID');
  const key = (r, fs) => JSON.stringify(fs.map(f=>r.values[f]));
  const outcome = r => q.objective === 'separate' ? r.id : r.decision;
  const buckets = new Map();
  for (const r of q.rows) {
    const k = key(r,keep);
    if (!buckets.has(k)) buckets.set(k,[]);
    buckets.get(k).push(r);
  }
  const constraints = new Map();
  let collisions = 0;
  let first = null;
  for (const bucket of buckets.values()) {
    for(let i=0;i<bucket.length;i++) for(let j=i+1;j<bucket.length;j++) {
      const [a,b]=[bucket[i],bucket[j]];
      if(outcome(a)===outcome(b)) continue;
      let mask=0;
      for(let k=0;k<cs.length;k++) if(a.values[cs[k].feature]!==b.values[cs[k].feature]) mask|=1<<k;
      const pair = {witnesses:[a.id,b.id], sameObservations:keep.map(f=>[f,a.values[f]]),
        incompatibleOutcomes:[outcome(a),outcome(b)], distinguishableBy:cs.filter((_,k)=>mask&(1<<k)).map(c=>c.feature)};
      collisions++;
      first ??= pair;
      if(!constraints.has(mask)) constraints.set(mask,pair);
    }
  }
  const common = {scope, objective:q.objective, observations:keep, checkedRows:q.rows.length,
    collisionCount:collisions, firstCollision:first, remainingObligation:sampleObligation};
  if(constraints.has(0)) return {...common,status:'insufficient-candidate-observations',blockingPair:constraints.get(0),repair:null};
  // Candidates are refinements: a pair already distinguished stays distinguished.
  // Branch on a still-unhit collision constraint, memoizing selected masks.
  // Positive costs justify not extending an already feasible solution.
  let best=null;
  const seen=new Set();
  const masks=[...constraints.keys()];
  const pop = m => { let n=0; for(;m;m&=m-1)n++; return n; };
  masks.sort((a,b)=>pop(a)-pop(b)||a-b);
  function search(mask,cost) {
    if(seen.has(mask) || (best && cost>best.cost))return;
    seen.add(mask);
    const pending=masks.find(m=>!(m&mask));
    if(pending===undefined) {
      const addObservations=cs.filter((_,i)=>mask&(1<<i)).map(c=>c.feature);
      if(!best || cost<best.cost || (cost===best.cost &&
        (addObservations.length<best.addObservations.length || (addObservations.length===best.addObservations.length &&
          compareArray(addObservations,best.addObservations)<0)))) best={addObservations,cost};
      return;
    }
    if(best && cost===best.cost) return;
    for(let i=0;i<cs.length;i++) if(pending&(1<<i)) search(mask|(1<<i),cost+cs[i].cost);
  }
  search(0,0);
  const fs=[...keep,...best.addObservations];
  const dec=new Map();
  for(const r of q.rows) {
    const k=key(r,fs);
    if(!dec.has(k))dec.set(k,{observations:fs.map(f=>[f,r.values[f]]),outcome:outcome(r)});
    check(dec.get(k).outcome===outcome(r),'Internal recovery check failed');
  }
  return {...common,status:collisions?'recovered-after-repair':'already-recoverable',
    repair:{...best,minimalAmongSuppliedObservations:true,masksExamined:seen.size},recoveryTable:[...dec.values()]};
}

function saturation(q) {
  const initial=tokens(q.initial,128,'initial facts');
  const goals=tokens(q.goals,128,'goals');
  check(goals.length>0,'At least one goal is required');
  check(Array.isArray(q.rules) && q.rules.length<=256 &&
    q.rules.every(r=>obj(r)&&word(r.name)&&word(r.then)&&Array.isArray(r.if)), 'Invalid finite rules');
  check(uniq(q.rules.map(r=>r.name)),'Duplicate rule names');
  q.rules.forEach(r=>tokens(r.if,40,'rule premises'));
  const known=new Map(initial.map(atom=>[atom,{atom,round:0}]));
  let round=1;
  for(;;round++){
    const next=new Map();
    for(const r of q.rules) if(!known.has(r.then)&&!next.has(r.then)&&r.if.every(p=>known.has(p))) {
      next.set(r.then,{atom:r.then,round,rule:r.name,premises:[...r.if]});
    }
    if(next.size===0)break;
    for(const [k,v] of next)known.set(k,v);
  }
  const results=goals.map(atom=>{
    if(!known.has(atom))return {atom,status:'not-derived-in-supplied-rules',firstRound:null};
    const n=known.get(atom).round;
    const proof=new Set();
    function visit(a) {
      if(proof.has(a))return;
      for(const p of known.get(a).premises??[]) visit(p);
      proof.add(a);
    }
    visit(atom);
    return {atom,status:!n?'initial':n===1?'one-step':'requires-iteration',
      firstRound:n,certificate:[...proof].map(a=>known.get(a))};
  });
  return {scope,results,strictRoundCount:round-1,
    fixedPoint:[...known.keys()], onePass: [...known.values()].filter(v=>v.round<=1).map(v=>v.atom),
    remainingObligation:'Prove the rules apply to the same objects in the original setting. A negative result refers only to this supplied finite rule system.'};
}

const CARDS = [
  {id:'refine-fibers',requires:['projection','indistinguishable-witnesses'],
   change:'Keep the quotient and add observations only inside collisions with conflicting outcomes.',
   preserves:'The original quotient observations; a successful repair must also retain the decision.',
   obligation:'Show the added fiber labels distinguish every relevant witness pair without violating countability or continuity.',
   recovery:'Factor the decision through the refined observations, or exhibit two admissible witnesses that still collide.',
   direction:'recovery-to-original-or-refutation-of-proposed-encoding',
   precedents:['solved/P20/README.md','solved/P82-P83/P83-COLUMNS.md'], check:'quotient'},
  {id:'essential-incidences',requires:['finite-covers','point-countability'],
   change:'Retain only incidences necessary in a minimal finite cover and test how those incidences are counted.',
   preserves:'Coverage and the identities of the original labels; closed refinement is a separate obligation.',
   obligation:'Prove a local countability budget before taking a global union of incidence repairs.',
   recovery:'Recover the required finite refinement on every compact test using the same globally defined family.',
   direction:'sufficient-criterion-to-original',
   precedents:['solved/P82-P83/P82-ESSENTIAL.md','solved/P49/README.md'],check:null},
  {id:'finite-certificate',requires:['universal-test','local-witnesses'],
   change:'Represent a global failure by finitely many observations or by a geometric configuration with an explicit separator.',
   preserves:'The tested polarity and the identity of the object that supplies the witness.',
   obligation:'Prove completeness of the certificate family, not merely that individual certificates are sound.',
   recovery:'Construct the original witness from an admitted certificate and prove the reverse necessity separately.',
   direction:'two-directions-required-for-equivalence',
   precedents:['solved/P56/README.md','solved/P62-P63/README.md'],check:null},
  {id:'separate-iteration',requires:['closure-step','composition'],
   change:'Compare one application of the local rule with its least fixed point.',
   preserves:'Every permitted one-step inference and its derivation history.',
   obligation:'Show one step is idempotent or find a witness that needs more stages; justify limit stages in an infinite setting.',
   recovery:'Identify the original topology or property with the warranted closure operation, not automatically with one step.',
   direction:'one-step-inclusion-does-not-imply-converse',
   precedents:['solved/P1012/README.md','solved/P53/README.md'],check:'saturation'},
  {id:'preserve-premises-break-target',requires:['universal-claim','counterexample-target'],
   change:'Construct one witness object that preserves the premises but breaks just the target conclusion.',
   preserves:'Every universally quantified premise under its original quantifiers.',
   obligation:'Audit the premises independently of the failed conclusion, including any forbidden subspace or boundary test.',
   recovery:'Derive the exact negation for the same object that satisfies all premises.',
   direction:'counterexample-to-original',
   precedents:['solved/P82-P83/P83-COLUMNS.md','solved/P1011/README.md'],check:null},
];
function templates(q) {
  check(str(q.statement),'Expected the exact statement or an explicitly identified subgoal');
  check(Array.isArray(q.signals)&&q.signals.length<=24 &&
    q.signals.every(s=>obj(s)&&word(s.tag)&&str(s.source)), 'Every reviewed signal needs source or premise provenance');
  check(uniq(q.signals.map(s=>s.tag)),'Duplicate reviewed signals');
  const inputs=new Map(q.signals.map(s=>[s.tag,s.source]));
  const suggestions = CARDS.filter(c=>c.requires.every(k=>inputs.has(k))).map(({requires,precedents,...c})=>({
    ...c, matchedSignals:requires.map(tag=>({tag,source:inputs.get(tag)})),
    precedents:precedents.map(p=>BASE+p), status:'proposed-not-proved',
  }));
  return {scope:'research-suggestions-only',status:suggestions.length?'suggestions':'abstained',statement:q.statement,suggestions};
}

export function analyzeReformulations(input) {
  check(obj(input)&&input.schema===SCHEMA && Array.isArray(input.cases) &&
    input.cases.length>0&&input.cases.length<=32,'Expected a v1 packet with 1–32 cases');
  check(uniq(input.cases.map(q=>q?.id)),'Duplicate case IDs');
  const modes=new Map([['quotient',quotient],['saturation',saturation],['suggest',templates]]);
  return {schema:SCHEMA,cases:input.cases.map(q=>{
    check(obj(q)&&word(q.id)&&modes.has(q.mode),'Invalid case ID or mode');
    return {id:q.id,mode:q.mode,...modes.get(q.mode)(q)};
  })};
}

function readInput(path) {
  const fd=path==='-'?0:openSync(path,'r');
  try{
    const parts=[];
    const chunk=Buffer.alloc(8192);
    let length=0,n;
    while((n=readSync(fd,chunk))!==0) {
      length+=n; check(length<=maxBytes,'Input exceeds 1 MiB');
      parts.push(Buffer.from(chunk.subarray(0,n)));
    }
    return JSON.parse(Buffer.concat(parts).toString('utf8'));
  } finally { if(fd!==0) closeSync(fd); }
}

if(process.argv[1] && import.meta.url===pathToFileURL(resolve(process.argv[1])).href) {
  try {
    check(process.argv.length===3,'Usage: node research/BridgeReformulation.mjs <packet.json|->');
    process.stdout.write(JSON.stringify(analyzeReformulations(readInput(process.argv[2])),null,2)+'\n');
  } catch(e) {
    console.error('Reformulation analysis failed: '+e.message);
    process.exitCode=1;
  }
}
