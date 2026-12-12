import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { fileURLToPath,pathToFileURL } from 'node:url';
import { scope } from './BridgeCohortScopes.mjs';
import { analyze,defaultKnowledge } from './BridgeCompositional.mjs';
import { fingerprint,runRegister } from './BridgeScopedIntake.mjs';
import { cards,scopes } from './BridgeFiftyScopes.mjs';
import { auditIncidence } from './BridgeIncidence.mjs';
import { incidenceGuidance } from './BridgeIncidenceIntake.mjs';

const read=p=>JSON.parse(readFileSync(p,'utf8'));
const locks=read(new URL('./BridgeProRegisterLocks.json',import.meta.url));
const cataloguePath=fileURLToPath(new URL('./BookTheoremLibrary/catalog.py',import.meta.url));
export const revision='cb55356d29f14ac4530c8860436e05f0ff72899f';
const kinds=new Set(['implication','existence','characterization','sufficient-conditions',
  'consistency','prescribed-proof','bound','parameter-classification']);
const printable=x=>typeof x==='string'&&x.trim().length>0;

export function validateCohort(rows,records=scope,expected=locks){
  if(!Array.isArray(rows)||rows.length!==50||Object.keys(expected).length!==50||Object.keys(records).length!==50)
    throw Error('Expected the exact fifty-question Pro replay cohort');
  const seen=new Set();
  for(const r of rows){
    if(!r||seen.has(r.id)||!Object.hasOwn(expected,r.id)||!Object.hasOwn(records,r.id))
      throw Error('Unexpected or duplicate problem ID: '+r?.id);
    seen.add(r.id);
    if(!printable(r.statement)||fingerprint(r.statement)!==expected[r.id])
      throw Error('Reviewed statement does not match: '+r.id);
    if(!printable(r.location)||!printable(r.premiseQuery)||!printable(r.goalQuery)) throw Error('Missing source or search direction: '+r.id);
    const goals=records[r.id];
    if(!Array.isArray(goals)||!goals.length||!goals.every(q=>kinds.has(q.kind)&&printable(q.goal)&&Array.isArray(q.premises)
      &&q.premises.every(printable))) throw Error('Invalid scope: '+r.id);
  }
  return true;
}
export function catalogueSearch(query){
  const r=spawnSync('python3',[cataloguePath,'--limit','5','--',query],{encoding:'utf8',maxBuffer:2**21,timeout:10000});
  if(r.status!==0) throw Error('Catalogue request failed: '+(r.stderr||String(r.error)));
  return r.stdout.trim().split('\n').filter(Boolean);
}
export function catalogueSearchBatch(queries){
  const r=spawnSync('python3',[cataloguePath,'--limit','5','--batch'],{
    input:JSON.stringify(queries),encoding:'utf8',maxBuffer:2**23,timeout:20000
  });
  if(r.status!==0) throw Error('Catalogue batch failed: '+(r.stderr||String(r.error)));
  const result=JSON.parse(r.stdout);
  if(!Array.isArray(result)||result.length!==queries.length||
     result.some(hits=>!Array.isArray(hits)||!hits.every(h=>typeof h==='string')))
    throw Error('Invalid catalogue batch response');
  return result;
}
const showsRoute=cases=>Array.isArray(cases)&&cases.some(c=>c.candidates?.length);
const evidence=note=>({
  state:'prior-evidence-not-replayed',
  source:'https://github.com/luiscnoguera/Topology-Open-Problems/blob/'+revision+'/research/FiftyRecoveryProofs.md#p58-and-p59-classification-by-explicit-class-intervals',
  note
});
const known={
  P58:evidence('Prior ClassRecovery.P58_book and written derivation. Not a result from the current search.'),
  P59:evidence('Prior ClassRecovery.P59_book and written derivation. Not a result from the current search.'),
};

export async function runProCohort(rows,{search=catalogueSearch,knowledge}={}){
  validateCohort(rows);
  knowledge??=await defaultKnowledge();
  const manual=runRegister(rows,scopes,cards);
  const batch=search===catalogueSearch?catalogueSearchBatch(rows.flatMap(r=>[r.premiseQuery,r.goalQuery])):null;
  const output=rows.map((r,i)=>{
    const {incidenceAudit:proseIncidence,...auto}=analyze(r.statement,knowledge);
    const autoRoute=showsRoute(auto.cases);
    const reviewedRoute=showsRoute(manual[i].cases);
    const predicates={
      automatic:auto.state==='scoped-search',
      route:autoRoute||reviewedRoute,
    };
    return {
      id:r.id,statement:r.statement,location:r.location,
      intake:{state:'accepted-reviewed-scope',reviewedGoalUnits:scope[r.id]},
      automaticReader:auto,
      reviewedBridgeSearch:manual[i].state==='scoped-search'?manual[i].cases:null,
      scopeOfResult:autoRoute?'automatic-route-or-obligations':reviewedRoute?'reviewed-route-or-obligations':
        known[r.id]?'prior-evidence-only':predicates.automatic?'parsed-no-route':'scope-only-no-executable-route',
      priorEvidence:known[r.id]??null,
      lexicalRetrieval:{
        state:'search-hits-not-proof-evidence',
        premise:{query:r.premiseQuery,hits:batch?.[2*i]??search(r.premiseQuery)},
        goal:{query:r.goalQuery,hits:batch?.[2*i+1]??search(r.goalQuery)}
      },
      proHandoff:r.firstMissing?{state:'prior research note, not inferred by this run',next:r.firstMissing}:null,
      flags:predicates,
      // The cohort's statement is validated against the exact lock above.
      ...(r.id==='P92'?{incidenceAudit:proseIncidence??incidenceGuidance(r.id)}:{}),
      ...(r.incidence===undefined?{}:{providedIncidenceAudit:auditIncidence(r.incidence)})
    };
  });
  return {
    revision,
    summary:{
      accepted:output.length,
      reviewedGoalUnits:output.flatMap(r=>r.intake.reviewedGoalUnits).length,
      rawTextParsed:output.filter(r=>r.flags.automatic).length,
      rawTextWithRoutes:output.filter(r=>showsRoute(r.automaticReader.cases)).length,
      reviewedTypedRoutes:output.filter(r=>showsRoute(r.reviewedBridgeSearch)).length,
      distinctRowsWithRoutes:output.filter(r=>r.flags.route).length,
      rowsWithoutExecutableRoutes:output.filter(r=>!r.flags.route).length,
      priorEvidenceOnly:output.filter(r=>r.scopeOfResult==='prior-evidence-only').length,
      catalogueQueries:output.length*2,
      leanReplays:0,
      newProblemClosures:0,
    },rows:output};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const args=process.argv.slice(2),brief=args.includes('--summary');
  if(args[0]==='--explain'){
    if(args.length!==2) throw Error('Expected one bridge-request.v1 file');
    const {explain}=await import('./next/explain.mjs');
    console.log(JSON.stringify(await explain(read(args[1])),null,2));
  }else if(args[0]==='--frontier-report'){
    if(args.length!==2) throw Error('Expected a reviewed local Lean file');
    const {runBridgeGoalFile}=await import('./BridgeGoalSearch.mjs');
    const {report}=await import('./next/report.mjs');
    const start=performance.now();
    let r;
    try{r=runBridgeGoalFile(args[1],{frontier:true});}
    catch(e){r={status:1,stdout:'',stderr:'Error: '+e.message};}
    console.log(JSON.stringify(report(r,performance.now()-start),null,2));
    process.exitCode=r.status;
  }else if(args[0]==='--lean-goal'||args[0]==='--lean-frontier'){
    if(args.length!==2) throw Error('Usage: BridgeProIntake.mjs --lean-goal path/to/trusted-goals.lean');
    const {runBridgeGoalFile}=await import('./BridgeGoalSearch.mjs');
    const r=runBridgeGoalFile(args[1],{frontier:args[0]==='--lean-frontier'});
    process.stdout.write(r.stdout);
    process.stderr.write(r.stderr);
    process.exitCode=r.status;
  }else{
    const file=args.find(a=>a!=='--summary')??new URL('./BridgeProRegister.json',import.meta.url);
    const input=read(file);
    if(input?.schema==='bridge-incidence.v1'){
      if(brief) throw Error('--summary applies only to the fifty-question cohort');
      console.log(JSON.stringify(auditIncidence(input),null,2));
    }else{
      const run=await runProCohort(input);
      console.log(JSON.stringify(brief?run.summary:run,null,2));
    }
  }
}
