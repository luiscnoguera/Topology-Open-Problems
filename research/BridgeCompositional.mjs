import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { runScoped } from './BridgeScopedIntake.mjs';
import { auditIncidence } from './BridgeIncidence.mjs';
import { incidenceGuidance,matchP92,matchM460 } from './BridgeIncidenceIntake.mjs';

const atomRE = /^([A-Za-z][A-Za-z0-9]*)\(\s*([^()]*)\s*\)$/;
const nameRE = /^[A-Za-z][A-Za-z0-9_]*$/;
const variableRE = /^\$[A-Za-z][A-Za-z0-9_]*$/;
const reserved = /^BridgeWitness/;
const bounded = (str,n) => typeof str==='string' && str.length<=n;
export function atom(text, vocab, variables=false) {
  const m=atomRE.exec(text.trim());
  if(!m) throw Error('Expected one atomic predicate: '+text);
  const args=m[2].split(',').map(x=>x.trim()), sorts=vocab[m[1]];
  if(!Object.hasOwn(vocab,m[1]) || !Array.isArray(sorts) || args.length!==sorts.length) throw Error('Unknown predicate or wrong arity: '+m[1]);
  if(!args.every(x=>nameRE.test(x)||(variables&&variableRE.test(x)))) throw Error('Invalid argument in '+text);
  return {pred:m[1],args,sorts,repr:m[1]+'('+args.join(',')+')'};
}
const vocabulary = {
  owns:['space','family'], kNetwork:['family'], closedKNetwork:['family'], pointCountable:['family'],
  closedMembers:['family'], compactFinite:['family'], hcp:['family'], closurePreserving:['family'],
  hasPointCountableCsStarNetwork:['space'], regular:['space'], hausdorff:['space'], T1:['space'],
  kClosedTest:['space'], kSpace:['space'], frechet:['space'], noClosedUncountableSequentialFan:['space'],
  quotient:['map','space','space'], openClosedSurjection:['map','space','space'],
  finiteFiberBoundaries:['map'], onePointLiftsEverySequence:['map'], weakFirstCountable:['space'], compact:['space'],
  quotientSImageOfMetric:['space'], compactCoveringSImageOfMetric:['space'], pointCountableLabelledClosedCompactRefinements:['space'],
  localScottPairShrink:['space'], isbellRegular:['space','space'], harmonicFor:['space','space'],
  consonant:['space'], completelyRegularT1Reflection:['space'], pathWithObservableEndpoints:['space'],
  notPropertyAProduct:['space','space'], notAbsolutelyCountablyCompactProduct:['space','space'],
  denseInCompactHausdorff:['space','space'], decreasingRemainderChainAvoidingX:['space','space'], countablyCompact:['space'],
  hasPointCountableKNetwork:['space'], M3:['space'], lasnev:['space'], firstCountable:['space'],
  harmonic:['space'], concordant:['space'], concordantFor:['space','space'], metrizable:['space'],
  completelyMetrizable:['space'], pointCountableType:['space'], qSpace:['space'],
  cozeroSeparates:['space'], cleavableOverSeparableMetric:['space'], GOspace:['space'],
  countableNetwork:['space'], sigmaLocallyCountableKNetwork:['space'], sigmaLocallyCountableWeakBase:['space'],
  sequential:['space'], sigmaHCPKNetwork:['space'], closedGMetrizableImage:['space'], kSemiStratifiable:['space'],
  sigmaClosurePreservingKNetwork:['space'], sigmaClosurePreservingWeakBase:['space'], alephSpace:['space'],
  noClosedCountableSequentialFan:['space']
};

// Lexicon entries consume whole atomic clauses. They never extract a fact
// merely because matching words occur inside a different clause.
const S='([A-Za-z][A-Za-z0-9_]*)';
const sep='\\s+';
const unary = (rx,pred) => [new RegExp('^'+S+sep+'(?:is|has)'+sep+'(?:an?'+sep+')?(?:'+rx+')$','i'),(_,x)=>pred+'('+x+')'];
const aliases = [
  [new RegExp('^'+S+' (?:owns|carries) '+S+'$','i'),(_,x,p)=>'owns('+x+','+p+')'],
  [new RegExp('^'+S+' is (?:an? )?(?:open-and-closed|closed-and-open) surjection from '+S+' (?:onto|to) '+S+'$','i'),(_,f,x,y)=>'openClosedSurjection('+f+','+x+','+y+')'],
  [new RegExp('^'+S+' is (?:a )?quotient map from '+S+' (?:onto|to) '+S+'$','i'),(_,f,x,y)=>'quotient('+f+','+x+','+y+')'],
  [new RegExp('^'+S+' has finite (?:fiber|fibre) boundaries$','i'),(_,f)=>'finiteFiberBoundaries('+f+')'],
  [new RegExp('^the Isbell topology on C\\('+S+', *'+S+'\\) is regular$','i'),(_,x,z)=>'isbellRegular('+x+','+z+')'],
  [new RegExp('^'+S+' is '+S+'-harmonic$','i'),(_,x,z)=>'harmonicFor('+x+','+z+')'],
  [new RegExp('^'+S+' is '+S+'-concordant$','i'),(_,x,z)=>'concordantFor('+x+','+z+')'],
  [new RegExp('^'+S+' has a path with (?:observable|distinguishable) endpoints$','i'),(_,x)=>'pathWithObservableEndpoints('+x+')'],
  [new RegExp('^'+S+' admits a local Scott pair-shrink$','i'),(_,x)=>'localScottPairShrink('+x+')'],
  [new RegExp('^'+S+' has no closed (?:copy of the )?uncountable sequential fan$','i'),(_,x)=>'noClosedUncountableSequentialFan('+x+')'],
  ...[
    ['point-countable cs\\*[- ]network','hasPointCountableCsStarNetwork'],
    ['point-countable k-network','hasPointCountableKNetwork'],
    ['closed k-network','closedKNetwork'], ['k-network','kNetwork'],
    ['point-countable','pointCountable'], ['family of closed sets','closedMembers'],
    ['compact-finite','compactFinite'], ['HCP','hcp'], ['closure-preserving','closurePreserving'],
    ['regular','regular'], ['Hausdorff','hausdorff'], ['T1','T1'], ['Fr[eé]chet','frechet'],
    ['k-space','kSpace'], ['k-closedness test','kClosedTest'], ['weakly first-countable','weakFirstCountable'],
    ['first-countable','firstCountable'], ['compact','compact'], ['M3(?:-space)?','M3'],
    ['La[sš]nev','lasnev'], ['consonant','consonant'], ['concordant','concordant'], ['harmonic','harmonic'],
    ['metrizable','metrizable'], ['completely metrizable','completelyMetrizable'],
    ['point-countable type','pointCountableType'], ['q-space','qSpace'],
    ['quotient s-image of a metric space','quotientSImageOfMetric'], ['compact-covering s-image of a metric space','compactCoveringSImageOfMetric'],
    ['GO-space','GOspace'], ['cleavable over separable metric spaces','cleavableOverSeparableMetric'],
    ['countable network','countableNetwork'], ['sigma-locally countable k-network','sigmaLocallyCountableKNetwork'],
    ['sigma-locally countable weak base','sigmaLocallyCountableWeakBase'],
    ['sigma-HCP k-network','sigmaHCPKNetwork'], ['closed image of a g-metrizable space','closedGMetrizableImage'],
    ['k-semi-stratifiable(?: space)?','kSemiStratifiable'], ['sigma-closure-preserving k-network','sigmaClosurePreservingKNetwork'],
    ['sigma-closure-preserving weak base','sigmaClosurePreservingWeakBase'], ['aleph-space','alephSpace'],
  ].map(([rx,p])=>unary(rx,p)),
];

function clause(s,vocab) {
  s=s.trim().replace(new RegExp('^'+S+' be ','i'),'$1 is ').replace(new RegExp('^'+S+' have ','i'),'$1 has '); let negative=false;
  if(/^not\s+/i.test(s)){negative=true;s=s.slice(4).trim();}
  // Only an explicit outer "not" has the closed-world conflict semantics.
  // No negated or embedded natural clause is silently made positive.
  for(const [rx,mk] of aliases) {
    const m=rx.exec(s);
    if(m){s=mk(...m);break;}
  }
  return { ...atom(s,vocab),negative };
}

function splitOutside(s, operators) {
  let depth=0,i=0,start=0; const pieces=[];
  for(;i<s.length;i++){
    if(s[i]==='(') depth++;
    else if(s[i]===')') depth--;
    if(depth<0) throw Error('Unbalanced parentheses');
    if(depth!==0) continue;
    const op=operators.find(t=>s.slice(i,i+t.length).toLowerCase()===t);
    if(op){pieces.push(s.slice(start,i).trim());i+=op.length-1;start=i+1;}
  }
  if(depth!==0) throw Error('Unbalanced parentheses');
  pieces.push(s.slice(start).trim()); return pieces;
}

// Quantified prose sugar: only explicit existential witnesses and a fully
// recognized noun phrase are translated. Names introduced here cannot capture
// any name written in the input.
function classFacts(name, description, fresh) {
  const clean=description.trim().replace(/^(?:an? )/i,'');
  if(/^k-space with a sigma-HCP k-network$/i.test(clean))return ['kSpace('+name+')','sigmaHCPKNetwork('+name+')'];
  if(/^k-space that is k-semi-stratifiable with a sigma-locally countable k-network$/i.test(clean)){
    return ['kSpace('+name+')','kSemiStratifiable('+name+')','sigmaLocallyCountableKNetwork('+name+')'];
  }
  if(/^k-space with a sigma-locally countable k-network and no closed S_omega$/i.test(clean)){
    return ['kSpace('+name+')','sigmaLocallyCountableKNetwork('+name+')','noClosedCountableSequentialFan('+name+')'];
  }
  if(/^k-space which is an aleph-space$/i.test(clean))return ['kSpace('+name+')','alephSpace('+name+')'];
  if(/^fr[eé]chet quotient s-image of a metric space$/i.test(clean)) {
    return ['frechet('+name+')','quotientSImageOfMetric('+name+')'];
  }
  if(/^fr[eé]chet M3-space with a point-countable k-network$/i.test(clean)) {
    return ['frechet('+name+')','M3('+name+')','hasPointCountableKNetwork('+name+')'];
  }
  const network=/^fr[eé]chet space with a point-countable k-network(?: and no closed (?:copy of the )?uncountable sequential fan)?$/i.exec(clean);
  if(network) {
    const p=fresh();
    return ['frechet('+name+')','owns('+name+','+p+')','kNetwork('+p+')','pointCountable('+p+')',
      ...(clean.includes(' and ')?['noClosedUncountableSequentialFan('+name+')']:[])];
  }
  const image=/^open-and-closed image of a weakly first-countable space ([A-Za-z][A-Za-z0-9_]*)(; also consider the case where ([A-Za-z][A-Za-z0-9_]*) is compact)?$/i.exec(clean);
  if(image){
    const [,x,extra,compactOn]=image;
    if(x===name||extra&&compactOn!==x)throw Error('Ambiguous image/compactness binding');
    return ['openClosedSurjection('+fresh()+','+x+','+name+')','weakFirstCountable('+x+')'];
  }
  return null;
}
export function parseQuestion(text,vocab=vocabulary) {
  if(!bounded(text,4096)) throw Error('Query exceeds input limit');
  if(text.match(/[A-Za-z][A-Za-z0-9_]*/g)?.some(x=>reserved.test(x))) throw Error('Reserved witness name');
  const s=text.normalize('NFKC').replace(/[‐‑–—]/g,'-').replace(/\s+/g,' ').trim()
    .replace(/\bopen and closed\b/gi,'open-and-closed').replace(/\bclosed and open\b/gi,'closed-and-open').replace(/[?.]$/,'');
  if(s.match(/[A-Za-z][A-Za-z0-9_]*/g)?.some(x=>reserved.test(x))) throw Error('Reserved witness name');
  let counter=0; const fresh=()=> 'BridgeWitness'+(++counter);
  // Explicit universal binders. A bare 'arbitrary X' adds no axiom.
  const forForm=/^for (.+), must (.+)$/i.exec(s);
  if(forForm){
    const bindings=splitOutside(forForm[1],[' and ']);
    const names=new Set(),premises=[];
    for(const b of bindings){
      const m=/^(arbitrary|regular|Hausdorff|metrizable|compact) ([A-Za-z][A-Za-z0-9_]*)$/i.exec(b);
      if(!m||names.has(m[2])) throw Error('Unsupported or repeated universal binder');
      names.add(m[2]);
      if(m[1].toLowerCase()!=='arbitrary') premises.push(clause(m[2]+' is '+m[1],vocab));
    }
    const goalText=forForm[2].replace(/^(the Isbell topology on C\([^)]+\)) be /i,'$1 is ');
    const goal=clause(goalText,vocab);
    if(goal.negative||goal.args.some(x=>!names.has(x))) throw Error('Conclusion contains an unbound object');
    return [{direction:'forward',alternative:1,premises,goal}];
  }
  const letForm=/^let ([A-Za-z][A-Za-z0-9_]*) be (.+)\. (?:must|does) (.+)$/i.exec(s);
  if(letForm) {
    const [,name,description,conclusion]=letForm;
    let p=classFacts(name,description,fresh);
    if(!p) p=[name+' is '+description];
    const goal=clause(conclusion,vocab);
    if(goal.negative||!goal.args.includes(name)) throw Error('Conclusion does not bind the declared object');
    const premises=p.map(x=>clause(x,vocab));
    const cases=[{direction:'forward',alternative:1,premises,goal}];
    const compact=description.match(/; also consider the case where ([A-Za-z][A-Za-z0-9_]*) is compact$/i);
    if(compact)cases.push({direction:'forward',alternative:2,premises:[...premises,clause('compact('+compact[1]+')',vocab)],goal});
    return cases;
  }
  const quantified=/^(must|does|is) ((?:(?:every|an?) )[^.]+) (be|have|exactly) ([^.]+)$/i.exec(s);
  if(quantified){
    const [,operator,subject,verb,predicate]=quantified;
    const name=fresh(),description=subject.replace(/^every /i,'');
    const p=(classFacts(name,description,fresh)??[name+' is '+description]).map(x=>clause(x,vocab));
    const mode=verb.toLowerCase(), goal=clause(name+(mode==='have'?' has ':' is ')+predicate,vocab);
    if(goal.negative)throw Error('Explicit negated goal unsupported');
    if(mode==='exactly'){
      if(operator.toLowerCase()!=='is')throw Error('Ambiguous quantified equivalence');
      return [{direction:'forward',alternative:1,premises:p,goal},
        ...p.map(g=>({direction:'reverse',alternative:1,premises:[goal],goal:g}))];
    }
    if(operator.toLowerCase()==='is')throw Error('Ambiguous quantified query');
    return [{direction:'forward',alternative:1,premises:p,goal}];
  }
  let parts=splitOutside(s,[' iff ',' if and only if ']), iff=false;
  if(parts.length===2) iff=true;
  else if(parts.length===1){
    if(/^if /i.test(s)) parts=splitOutside(s.slice(3),[', then ', ', must ', ', does ', ' then ']);
    else if(/^(given|assume) /i.test(s)) parts=splitOutside(s.replace(/^(given|assume) /i,''),['; prove ','; show ','; must ']);
    else if(/^does /i.test(s)) parts=splitOutside(s.slice(5),[' imply ']);
    else parts=splitOutside(s,[' => ', ' implies ']);
  }
  if(parts.length!==2) throw Error('Expected an implication or equivalence; no partial parse');
  function side(p) {
    const alts=splitOutside(p,[' or ']).map(alt=>{
      const atoms=splitOutside(alt,[' and ', '; ']);
      return atoms.map(s=>clause(s,vocab));
    });
    // Keep the common AND/OR ambiguity explicit: only disjunctions of
    // singleton clauses are accepted in prose. General DNF uses the atom API.
    if(alts.length>1&&alts.some(a=>a.length>1)) throw Error('Mixed AND/OR requires explicit case structure');
    return alts;
  }
  const left=side(parts[0]), right=side(parts[1]);
  const obligations=(premises,conclusion,direction)=>{
    if(conclusion.length!==1) throw Error('Disjunctive conclusion unsupported');
    if(conclusion[0].some(x=>x.negative)) throw Error('Explicit negated goal unsupported');
    return premises.flatMap((p,i)=>conclusion[0].map(goal=>({direction,alternative:i+1,premises:p,goal})));
  };
  const cases=obligations(left,right,'forward');
  if(iff)cases.push(...obligations(right,left,'reverse'));
  if(cases.length>12) throw Error('Case limit exceeded');
  return cases;
}

const BUILTIN = [
  ['closed-network.tail',['owns($x,$p)','closedKNetwork($p)','pointCountable($p)'],'hasPointCountableCsStarNetwork($x)','P83.tail'],
  ['same-family.closed-k-network',['closedMembers($p)','kNetwork($p)'],'closedKNetwork($p)','definition'],
  ['compact-finite.hcp',['owns($x,$a)','kClosedTest($x)','closedMembers($a)','compactFinite($a)'],'hcp($a)','Network.compactFinite'],
  ['hcp.closure-preserving',['hcp($a)'],'closurePreserving($a)','Network.closurePreserving'],
  ['lasnev.foged',['frechet($x)','sigmaHCPKNetwork($x)'],'lasnev($x)','Foged.printed'],
  ['closed-gmetrizable-image.network',['closedGMetrizableImage($x)'],'sigmaHCPKNetwork($x)','Tanaka.printed'],
  ['closed-gmetrizable-image.sequential',['closedGMetrizableImage($x)'],'sequential($x)','ClosedGMetrizable.sequential'],
  ['sequential.k-space',['sequential($x)'],'kSpace($x)','Sequential.kspace'],
  ['network.k-space-test',['kSpace($x)'],'kClosedTest($x)','definition'],
  ['open-quotient',['openClosedSurjection($f,$x,$y)'],'quotient($f,$x,$y)','definition'],
  ['quotient.finite-boundary',['quotient($f,$x,$y)','weakFirstCountable($x)','T1($y)','finiteFiberBoundaries($f)'],'weakFirstCountable($y)','P92.boundaries'],
  ['quotient.uniform-lift',['quotient($f,$x,$y)','weakFirstCountable($x)','hausdorff($x)','onePointLiftsEverySequence($f)'],'weakFirstCountable($y)','P92.lifting'],
  ['compact.refinements',['hausdorff($x)','pointCountableLabelledClosedCompactRefinements($x)'],'compactCoveringSImageOfMetric($x)','P82.refinement'],
  ['regular.isbell',['regular($z)','localScottPairShrink($x)'],'isbellRegular($x,$z)','P60.pairShrink'],
  ['path.consonance',['harmonicFor($y,$z)','completelyRegularT1Reflection($y)','pathWithObservableEndpoints($z)'],'consonant($y)','P74.observablePath'],
  ['remainder.not-acc',['denseInCompactHausdorff($x,$k)','decreasingRemainderChainAvoidingX($x,$k)'],'notAbsolutelyCountablyCompactProduct($x,$k)','P51.remainder'],
  ['remainder.not-a',['countablyCompact($x)','denseInCompactHausdorff($x,$k)','notAbsolutelyCountablyCompactProduct($x,$k)','decreasingRemainderChainAvoidingX($x,$k)'],'notPropertyAProduct($x,$k)','P50.remainder'],
  ['cozero.cleavable',['cozeroSeparates($x)'],'cleavableOverSeparableMetric($x)','P4.cozero'],
];
export async function defaultKnowledge(){
  const {cards}=await import('./BridgeFiftyScopes.mjs');
  const def={source:'BridgeCompositional.md#elementary-rules',evidence:'elementary mathematical unpacking; no Lean replay'};
  const newRefs={
    'Foged.printed':{source:'https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=38',evidence:'Foged characterization as stated on printed p.25; not a new Lean replay'},
    'Tanaka.printed':{source:'https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=39',evidence:'Tanaka [71] closed-image implication as stated on printed p.26; not a new Lean replay'},
    'ClosedGMetrizable.sequential':{source:'BridgeProIntake.md#p86-reverse-direction',evidence:'written argument using the chapter definitions; not a Lean certificate'},
    'Sequential.kspace':{source:'BridgeProIntake.md#p86-reverse-direction',evidence:'elementary compact sequence test; not a Lean certificate'},
  };
  return {vocabulary,frontierPredicates:['sigmaHCPKNetwork'],derivedOnly:['closedKNetwork','quotient','kClosedTest'],templates:BUILTIN.map(([id,hyps,out,origin])=>{
    const ref=origin==='definition'?def:(newRefs[origin]??cards.find(c=>c.id===origin));
    if(!ref) throw Error('Missing source: '+origin);
    const anchors=id.startsWith('quotient.') ? [{premise:0,alternates:['openClosedSurjection']}] :
      ['closed-network.tail','compact-finite.hcp'].includes(id) ? [{premise:0,alternates:[]}] : [];
    return {id,hyps,out,anchors,source:ref.source,evidence:ref.evidence};
  })};
}

function templatesChecked(templates,vocab){
  const ids=new Set();
  return templates.map(t=>{
    if(!t.id||ids.has(t.id)||!t.source||!t.evidence||!Array.isArray(t.hyps)||!t.hyps.length) throw Error('Invalid or duplicate rule');
    ids.add(t.id);
    const out=atom(t.out,vocab,true),hyps=t.hyps.map(s=>atom(s,vocab,true));
    for(const a of t.anchors??[]){
      if(!Number.isInteger(a.premise)||!hyps[a.premise]||!Array.isArray(a.alternates)||
          a.alternates.some(p=>JSON.stringify(vocab[p])!==JSON.stringify(hyps[a.premise].sorts))) throw Error('Invalid rule anchor in '+t.id);
    }
    const types=new Map();
    for(const a of [...hyps,out]) a.args.forEach((x,i)=>{
      const s=a.sorts[i];
      if(types.has(x)&&types.get(x)!==s) throw Error('Inconsistent template sort in '+t.id);
      types.set(x,s);
    });
    for(const v of out.args.filter(x=>variableRE.test(x))) {
      if(!hyps.some(a=>a.args.includes(v))) throw Error('Unbound output variable in '+t.id);
    }
    return { ...t,out,hyps,types };
  });
}

class ScopeError extends Error {}

export function searchCases(cases,{vocabulary:vocab,templates,derivedOnly=[],frontierPredicates=[]},inspect){
  if(!Array.isArray(cases)||!cases.length||cases.length>12)throw Error('Invalid case count');
  const rules=templatesChecked(templates,vocab);
  const byHead=new Map();
  for(const t of rules){
    if(!byHead.has(t.out.pred)) byHead.set(t.out.pred,[]);
    byHead.get(t.out.pred).push(t);
  }
  return cases.map(({goal,premises,direction='forward',alternative=1})=>{
    goal=atom(goal.repr,vocab);
    premises=premises.map(a=>({...atom(a.repr,vocab),negative:a.negative===true}));
    const objects=new Map();
    for(const a of [goal,...premises]) a.args.forEach((x,i)=>{
      const sort=a.sorts[i];
      if(objects.has(x)&&objects.get(x)!==sort) throw new ScopeError('Conflicting sorts for '+x);
      objects.set(x,sort);
    });
    if(objects.size>16) return {direction,alternative,state:'search-limit',reason:'object limit',goal:goal.repr};
    const queue=[goal], visited=new Map(), instantiated=new Map();
    const known=new Set(premises.filter(p=>!p.negative).map(p=>p.repr));
    const signatures=new Map();
    for(const p of premises.filter(x=>!x.negative)){
      const callable=['quotient','openClosedSurjection'].includes(p.pred);
      if(!callable&&p.pred!=='owns')continue;
      const key=callable?'map:'+p.args[0]:'family:'+p.args[1];
      const sig=callable?p.args.slice(1).join(','):p.args[0];
      if(signatures.has(key)&&signatures.get(key)!==sig) throw new ScopeError('Conflicting object binding for '+key);
      signatures.set(key,sig);
    }
    const denied=new Set(premises.filter(p=>p.negative).map(p=>p.repr));
    if([...known].some(a=>denied.has(a))) return {direction,alternative,state:'inconsistent',goal:goal.repr};
    while(queue.length){
      const g=queue.shift();
      if(visited.has(g.repr)) continue;
      visited.set(g.repr,g);
      if(known.has(g.repr)||denied.has(g.repr)) continue;
      for(const t of byHead.get(g.pred)??[]){
        const env=new Map();
        if(!t.out.args.every((v,i)=>{
          if(!variableRE.test(v)) return v===g.args[i];
          if(env.has(v)) return env.get(v)===g.args[i];
          env.set(v,g.args[i]);return true;
        }))continue;
        const free=[...t.types].filter(([x])=>variableRE.test(x)&&!env.has(x));
        const choices=free.map(([,sort])=>[...objects].filter(([,s])=>s===sort).map(([x])=>x));
        const combinations=choices.reduce((n,x)=>n*x.length,1);
        if(combinations>64||instantiated.size>128) return {direction,alternative,state:'search-limit',reason:'grounding limit',goal:g.repr};
        const ground=a=>atom(a.pred+'('+a.args.map(x=>env.get(x)??x).join(',')+')',vocab);
        const emit=(j)=>{
          if(j<free.length){
            for(const x of choices[j]){env.set(free[j][0],x);emit(j+1);}
            return;
          }
          const hyps=t.hyps.map(ground);
          if(hyps.some(h=>denied.has(h.repr)))return;
          if((t.anchors??[]).some(a=>{
            const h=hyps[a.premise];
            return ![h.pred,...a.alternates].some(p=>known.has(p+'('+h.args.join(',')+')'));
          }))return;
          const id=t.id+'@'+JSON.stringify([...env].sort());
          if(!instantiated.has(id)){
            instantiated.set(id,{id,hyps:hyps.map(h=>h.repr),out:g.repr,source:t.source,evidence:t.evidence});
            queue.push(...hyps);
          }
        };
        emit(0);
      }
    }
    const outs=new Set([...instantiated.values()].map(r=>r.out));
    const askable=[...visited.keys()].filter(a=>a!==goal.repr&&!known.has(a)&&!denied.has(a)&&(!outs.has(a)||frontierPredicates.includes(visited.get(a).pred))&&!derivedOnly.includes(visited.get(a).pred));
    if(inspect) return inspect({goal,premises,direction,alternative,known,denied,visited,askable,rules,instantiated});
    if(askable.length>12) return {direction,alternative,state:'search-limit',reason:'open-premise limit',goal:goal.repr};
    const facts=premises.map(p=>({atom:p.repr,status:p.negative?'refuted':'assumed',source:'Parsed input clause'}));
    const [result]=runScoped({cases:[{label:direction+' '+alternative,scope:'original-implication',goal:goal.repr,facts,askable}]},[...instantiated.values()]);
    return {direction,alternative,...result};
  });
}

export function analyze(text,knowledge){
  if(typeof text==='string' && text.trimStart().startsWith('{') && Buffer.byteLength(text)<=4*1024*1024){
    let data;
    try{ data=JSON.parse(text); } catch {}
    if(data?.schema==='bridge-incidence.v1') return auditIncidence(data);
  }
  const m460=matchM460(text)?{incidenceAudit:incidenceGuidance('m460')}:{};
  let cases;
  try{cases=parseQuestion(text,knowledge.vocabulary);}
  catch(e){return {state:'unsupported-intake',reason:e.message,...m460};}
  try{
    const results=searchCases(cases,knowledge);
    const advisory=matchP92(cases,results)?{incidenceAudit:incidenceGuidance('P92')}:m460;
    return {state:'scoped-search',cases:results,...advisory};
  }
  catch(e){if(!(e instanceof ScopeError)) throw e;return {state:'unsupported-intake',reason:e.message,...m460};}
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const argv=process.argv.slice(2);
  const knowledge=argv[0]==='--knowledge'?JSON.parse(readFileSync(argv.splice(0,2)[1],'utf8')):await defaultKnowledge();
  if(argv[0]==='--register'){
    const rows=JSON.parse(readFileSync(argv[1],'utf8'));
    console.log(JSON.stringify(rows.map(r=>({id:r.id,...analyze(r.statement,knowledge)})),null,2));
  }else console.log(JSON.stringify(analyze(argv.join(' '),knowledge),null,2));
}
