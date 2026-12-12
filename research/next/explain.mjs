import {atom,defaultKnowledge,parseQuestion,searchCases} from '../BridgeCompositional.mjs';
import {loss} from './loss.mjs';

const relaxations={member:['adherent','closure'],subset:['meets','containment'],
  commonWitness:['eachWitness','common'],commonSubsequence:['eachSubsequence','subsequence'],
  equivalent:['implies','reverse'],originalOpen:['weakOpen','context'],
  inModel:['external','context'],avoidsClosure:['avoidsPoints','avoid']};

async function extendedKnowledge(){
  const k=await defaultKnowledge();
  const vocabulary={...k.vocabulary,originalFiner:['context'],closedLabel:['set'],nonempty:['set']};
  for(const [exact,[proxy]] of Object.entries(relaxations)){
    vocabulary[exact]=vocabulary[proxy]=exact==='member'?['point','set']:
      ['inModel','originalOpen','avoidsClosure'].includes(exact)?['object','context']:['set','set'];
  }
  const repair=(id,hyps,out)=>({id,hyps,out,source:'research/next/Repair.lean#'+id,
    evidence:'explicit conditional lemma; replay separately'});
  return {...k,vocabulary,templates:[...k.templates,
    repair('recoverLabel',['adherent($x,$a)','closedLabel($a)'],'member($x,$a)'),
    repair('transportOpen',['weakOpen($u,$c)','originalFiner($c)'],'originalOpen($u,$c)'),
    repair('recoverPair',['eachWitness($a,$b)','subset($a,$b)'],'commonWitness($a,$b)'),
    repair('recoverCommon',['nonempty($a)','subset($a,$b)'],'commonWitness($a,$b)')]};
}

function inspect(graph,req) {
  const {goal,premises,direction,alternative,known,visited,askable,rules,instantiated}=graph;
  const start=performance.now(),edges=[...instantiated.values()];
  const index=new Map(),forward=new Map();
  for(const r of edges){
    if(req.index!==false){
      if(!index.has(r.out)) index.set(r.out,[]);
      index.get(r.out).push(r);
    }
    for(const h of r.hyps){
      if(!forward.has(h)) forward.set(h,[]);
      forward.get(h).push(r);
    }
  }
  // Least fixed point. Each witness records only already available parents.
  const reached=new Map([...known].map(x=>[x,null])),queue=[...known];
  if(req.forward!==false) for(const x of queue) for(const r of forward.get(x)??[]){
    if(!reached.has(r.out)&&r.hyps.every(h=>reached.has(h))){
      reached.set(r.out,r);queue.push(r.out);
    }
  }
  const ready=performance.now(),limit=req.budget??512;
  if(!Number.isInteger(limit)||limit<1||limit>10000) throw Error('Invalid expansion budget');
  const seen=new Set(),agenda=[],routes=new Map();
  let expansions=0,firstMs=null,examined=0;
  function enqueue(todo,steps,missing){
    // Ground bindings are included in every edge key. Keep distinct histories.
    const key=JSON.stringify([todo,steps.map(r=>r.id),missing]);
    if(seen.has(key))return;
    seen.add(key);
    const cost=100*missing.length+10*todo.filter(x=>!reached.has(x)).length+steps.length;
    agenda.push({todo,steps,missing,cost});
  }
  function detect(targets){
    const repairs=[];
    if(req.controls===false)return repairs;
    for(const target of targets) for(const h of premises.filter(h=>!h.negative)){
      const [proxy,kind]=Object.hasOwn(relaxations,target.pred)?relaxations[target.pred]:[];
      const same=target.args.length===h.args.length&&target.args.every((o,i)=>o===h.args[i]);
      if((h.pred===target.pred&&!same)||(h.pred===proxy&&same)){
        repairs.push({available:h.repr,needed:target.repr,...loss(same?kind:'identity',req.universe)});
      }
    }
    return repairs.slice(0,3);
  }
  function describe(x){
    const {pred,args,sorts}=visited.get(x);
    return {atom:x,pred,objects:args.map((name,i)=>({name,sort:sorts[i]})),
      quantification:'ground in original context',requires:edgesFor(x)?.hyps??[]};
  }
  let edgesFor;
  function tRevision(source){
    return String(source).match(/\/blob\/([0-9a-f]{40})\//)?.[1]??null;
  }
  function record(steps,missing){
    const ordered=[],used=new Set(),selected=new Map(steps.map(r=>[r.out,r]));
    edgesFor=x=>selected.get(x);
    function visit(x){
      const r=edgesFor(x);
      if(!r||used.has(x))return;
      used.add(x);
      r.hyps.forEach(visit);
      const split=r.id.lastIndexOf('@'),id=r.id.slice(0,split);
      const {hyps,out,types,revision=tRevision(r.source),declaration=id}=rules.find(t=>t.id===id);
      ordered.push({...r,declaration,revision,parameters:Object.fromEntries(types),
        signature:{inputs:hyps.map(a=>a.repr),output:out.repr},
        substitution:Object.fromEntries(JSON.parse(r.id.slice(split+1)))});
    }
    visit(goal.repr);
    const key=JSON.stringify([...missing].sort());
    const discharged=[...new Set([...used,goal.repr].flatMap(x=>edgesFor(x)?.hyps??[x]))].filter(x=>known.has(x));
    const score=missing.length*1000+ordered.length-4*discharged.length;
    if(routes.has(key)&&routes.get(key).score<=score)return;
    const pending=missing.map(describe);
    const repairs=detect([...missing,...used].map(x=>visited.get(x)).filter(x=>!reached.has(x)));
    const available=new Set(known),afterFirst=[];
    if(missing.length)available.add(missing[0]);
    for(const r of ordered) if(r.hyps.every(x=>available.has(x))){
      available.add(r.out);afterFirst.push(r.out);
    }
    firstMs??=performance.now()-start;
    routes.set(key,{classification:'research-hypothesis',score,steps:ordered,
      discharged:discharged.map(describe),pending,first:pending[0]??null,
      afterFirst,remaining:pending.slice(1),returnsTo:goal.repr,repairs:repairs.slice(0,3)});
  }
  enqueue([goal.repr],[],[]);
  while(agenda.length&&expansions<limit){
    agenda.sort((a,b)=>a.cost-b.cost);
    const {todo:[x,...tail],steps,missing}=agenda.shift();
    expansions++;
    if(!x){record(steps,missing);continue;}
    if(known.has(x)||missing.includes(x)||steps.some(r=>r.out===x)){
      enqueue(tail,steps,missing);continue;
    }
    const hits=req.index===false?edges.filter(r=>r.out===x):index.get(x)??[];
    examined+=req.index===false?edges.length:hits.length;
    for(const r of hits){
      // Reject cycles even when two branches share an intermediate.
      const deps=new Map(steps.map(s=>[s.out,s.hyps])),walk=new Set();
      function loops(y){
        if(y===x)return true;
        if(walk.has(y))return false;
        walk.add(y);
        return (deps.get(y)??[]).some(loops);
      }
      if(!r.hyps.some(loops))enqueue([...r.hyps,...tail],[...steps,r],missing);
    }
    if(askable.includes(x)&&!reached.has(x))enqueue(tail,steps,[...missing,x]);
  }
  const ranked=[...routes.values()].sort((a,b)=>a.score-b.score).slice(0,3);
  return {goal,premises,direction,alternative,routes:ranked,observations:reached.has(goal.repr)?[]:detect([goal]),
    classification:ranked.length?'research-hypothesis':'abstention',
    reason:agenda.length?'budget':ranked.length?null:'no grounded route',
    metrics:{expansions,examined,limit,edges:edges.length,derived:reached.size-known.size,
      forwardMs:ready-start,searchMs:performance.now()-ready,firstMs,rss:process.memoryUsage().rss}};
}

export async function explain(req){
  if(req.schema!=='bridge-request.v1')throw Error('Expected bridge-request.v1');
  const start=performance.now(),k=req.knowledge??await extendedKnowledge();
  const cases=req.text?parseQuestion(req.text,k.vocabulary):[{
    goal:atom(req.goal,k.vocabulary),premises:req.premises.map(x=>atom(x,k.vocabulary))}];
  const parsed=performance.now();
  const results=searchCases(cases,k,g=>inspect(g,req));
  const extras=(req.translatedPremises??[]).map(x=>atom(x,k.vocabulary).repr);
  for(const [i,r] of results.entries()){
    r.extra=req.controls===false?[]:extras.filter(x=>!cases[i].premises.some(p=>!p.negative&&p.repr===x)).map(atom=>({atom,...loss('extra',req.universe)}));
    if(r.state)Object.assign(r,{classification:'abstention',premises:cases[i].premises});
  }
  return {schema:'bridge-explanation.v1',original:req.text??req.goal,cases:results,
    parseMs:parsed-start,totalMs:performance.now()-start};
}
