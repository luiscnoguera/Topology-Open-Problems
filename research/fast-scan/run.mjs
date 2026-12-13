import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {defaultKnowledge,analyze} from '../BridgeCompositional.mjs';
const input=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const rows=[...input.marginals.filter(r=>!r.excluded),...input.reviewed];
const k=await defaultKnowledge();
const stop=new Set('the and that are for with this does have must which can then such some every from under there any exists question problem such suppose when what iff true let more than case spaces space'.split(' '));
function query(s){return [...new Set(s.normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase().match(/[a-z][a-z0-9_*-]{2,}/g)?.filter(x=>!stop.has(x))??[])].slice(0,14).join(' ');}
function makeQueries(row){
  if(row.queries)return row.queries;
  const s=row.text, m=s.match(/\b(?:then|implies?|must|does|can)\b/i);
  if(m&&m.index>24&&m.index<s.length-20){
    const q=[query(s.slice(0,m.index)),query(s.slice(m.index))].filter(Boolean);
    if(new Set(q).size===2)return q;
  }
  const q=query(s);
  return q?[q]:[];
}
const data=rows.map(row=>{
  const {text,...meta}=row; let a;
  try{a=text?analyze(text,k):{state:'missing-context'};}catch(e){a={state:'reader-error',reason:e.message};}
  const route=(a.cases??[]).some(c=>c.candidates?.length);
  return {...meta, context:text.length>=30?'locator-window':'thin-locator-window',
    reader:a.state, ...(a.reason?{why:a.reason.slice(0,130)}:{}),
    ...(route?{routes:a.cases}:{}), queries:makeQueries(row),hits:[]};
});
const qs=data.flatMap(x=>x.queries);
let answers=[];
for(let i=0;i<qs.length;i+=128){
  const batch=qs.slice(i,i+128);
  const r=spawnSync('python3',['research/BookTheoremLibrary/catalog.py','--limit','2','--batch'],{
    input:JSON.stringify(batch),encoding:'utf8',timeout:25000,maxBuffer:9*1024*1024});
  if(r.status!==0){answers.push(...batch.map(()=>null));console.error('batch failure',i,r.stderr?.slice(0,300));}
  else answers.push(...JSON.parse(r.stdout));
  console.error('queries',answers.length,'/',qs.length);
}
let idx=0;
for(const x of data)x.hits=x.queries.map(()=>answers[idx++]?.map(line=>{
  const p=line.split(' | ');return {kind:p[0],name:p[1],source:p.at(-1)};
})??null);
const out={bookLocators:input.marginals.length,excludedRecorded:input.marginals.filter(x=>x.excluded).length,
 rows:data.length,distinctMarginalScans:data.filter(x=>/^m\d+$/.test(x.id)).length,
 reviewedAdditional:input.reviewed.length,requests:qs.length,
 failedRequests:answers.filter(x=>x===null).length,
 rawRoutes:data.filter(x=>x.routes).map(x=>x.id),
 coverage:data.reduce((a,x)=>(a[x.reader]=(a[x.reader]??0)+1,a),{}),
 thin:data.filter(x=>x.context==='thin-locator-window').length,newClosures:0};
fs.writeFileSync(process.argv[3],JSON.stringify({summary:out,results:data},null,2));
console.log(JSON.stringify(out,null,2));
