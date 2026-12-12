import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
const root=resolve(process.argv[2]||'detector');
const load=async(file,exports)=>import('data:text/javascript;base64,'+Buffer.from(readFileSync(resolve(root,'research',file),'utf8')+'\nexport {'+exports+'};').toString('base64'));
const {extract}=await load('BridgeDetectorText.mjs','extract');
const {detect,rules}=await load('BridgeDetector.mjs','detect,rules');
const rows=JSON.parse(readFileSync(new URL('./FiftyRecoveryRegister.json',import.meta.url),'utf8'));
if(rows.length!==50||new Set(rows.map(r=>r.id)).size!==50)throw Error('bad register');
const catalog=resolve(root,'research/BookTheoremLibrary/catalog.py');
const search=(q)=>{const r=spawnSync('python3',[catalog,q,'--limit','5'],{encoding:'utf8',maxBuffer:2**22});if(r.status!==0)throw Error(r.stderr||String(r.error));return r.stdout.trim().split('\n').filter(Boolean)};
const scopes={
 P48:{goal:'property_a',facts:['almost_disjoint','countably_paracompact'],note:'CP branch only; normality alternative is not automatically parsed'},
 P83:{goal:'point_countable_csstar',facts:['regular','knetwork','point_countable'],note:'point_countable belongs to original network, not closure family'},
 P92:{goal:'weakly_first_countable_image',facts:['quotient','weakly_first_countable_source'],note:'source X, image Y; no finite boundary assumption'}
};
function scoped(s){
 const known=new Set(s.facts),forward=[];
 let progress=true;
 while(progress){progress=false;for(const r of rules){
 if(r.id==='closed_network_tail'&&!known.has('point_countable_closed_network'))continue;
 if(!known.has(r.gives)&&r.need.every(x=>known.has(x))){known.add(r.gives);forward.push(r.id);progress=true;}
 }}
 function back(g,stack=[]){
 if(g==='point_countable'&&s.goal==='point_countable_csstar')return {goal:g,missing:'point_countability of the actual closed family'};
 if(known.has(g))return {goal:g,available:true};
 if(stack.includes(g))return {goal:g,cycle:true};
 const candidates=rules.filter(r=>r.gives===g).map(r=>({rule:r.id,source:r.by,needs:r.need.map(n=>back(n,[...stack,g]))}));
 return {goal:g,...(candidates.length?{candidates}:{missing:g})};
 }
 return {forward,backward:back(s.goal),reached:known.has(s.goal),scope:s.note};
}
const traces=[];
for(const r of rows){
 const reader=extract(r.statement);
 const rawRule=scopes[r.id]?detect(r.statement,scopes[r.id].goal):null;
 const typed=scopes[r.id]?scoped(scopes[r.id]):{state:'unsupported by frozen rule grammar; lexical retrieval only'};
 const t={id:r.id,statement:r.statement,reader,rawRule,typed,premiseQuery:r.premiseQuery,goalQuery:r.goalQuery,premiseHits:search(r.premiseQuery),goalHits:search(r.goalQuery),manualRoute:r.route,firstMissing:r.firstMissing};
 traces.push(t);console.log('TRACE '+JSON.stringify(t));
}
writeFileSync('research-traces.json',JSON.stringify(traces,null,2)+'\n');
console.log('COMPLETED '+traces.length+' rows; lexical retrieval and rule candidates only; not proof certification');
