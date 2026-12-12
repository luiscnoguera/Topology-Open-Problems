import { auditIncidence } from '../BridgeIncidence.mjs';

// These are schemas of failed inferences, not interpretations of arbitrary prose.
const contracts = {
  identity: ['one object satisfying both predicates','transport both properties to the same object','instantiate the rule with that object'],
  common: ['uniform witness','intersect the admissible witness sets before choosing','apply both tests to the selected witness'],
  subsequence: ['synchronized indices','construct one cofinal refinement preserving each test','restrict all tests along that refinement'],
  closure: ['actual membership','prove closedness of the original label or retain actual membership','rewrite closure by closedness or use the retained label'],
  containment: ['universal containment','exclude every point of the difference','use the resulting subset inclusion'],
  reverse: ['reverse implication','prove the converse on the original domain','combine both directions'],
  extra: ['original scope','derive the extra premise from original facts','discharge it before applying the conditional result'],
  avoid: ['avoidance of all limit points','prove a closed separator containing the prefix and missing the test point','use minimality of closure inside the separator'],
  context: ['the intended context','transport the predicate to the required topology or model','apply only the transported statement']
};
const shared=k=>['identity','common','subsequence'].includes(k);

// Independent pointwise semantics, also used to reject corrupted certificates.
export function check(k,{points,rows:[a,b]}) {
  const A=x=>a.actual.includes(x), B=x=>b.actual.includes(x);
  if(shared(k)) return points.some(A)&&points.some(B)&&!points.some(x=>A(x)&&B(x));
  if(k==='closure'||k==='avoid') return points.some(A)&&!A(points[0]); // indiscrete topology
  if(k==='containment') return points.some(x=>A(x)&&B(x))&&points.some(x=>A(x)&&!B(x));
  if(k==='reverse') return points.every(x=>!A(x)||B(x))&&points.some(x=>B(x)&&!A(x));
  return ['extra','context'].includes(k)&&points.some(x=>A(x)&&!B(x));
}

export function loss(kind,limit=2){
  if(!Object.hasOwn(contracts,kind)||![1,2,3].includes(limit)) throw Error('Invalid loss contract');
  const [lost,add,recover]=contracts[kind];
  const result={kind,lost,add,recover,classification:'research-hypothesis',
    scope:'finite incidence only',limit,universe:['closure','avoid'].includes(kind)?'indiscrete, distinguished point 0':'two unary predicates A,B',
    status:'not-found'};
  for(let n=1;n<=limit;n++){
    const points=Array.from({length:n},(_,i)=>String(i)),end=1<<n;
    for(let a=0;a<end;a++) for(let b=0;b<end;b++){
      const hit=shared(kind)?a&&b&&!(a&b):['closure','avoid'].includes(kind)?a&&!(a&1):
        kind==='containment'?(a&b)&&(a&~b):kind==='reverse'?!(a&~b)&&(b&~a):a&~b;
      if(!hit) continue;
      const packet={schema:'bridge-incidence.v1',points,rows:[a,b].map((mask,i)=>({
        id:i?'B':'A',actual:points.filter(p=>mask&(1<<Number(p)))}))};
      const audit=auditIncidence(packet);
      if(!check(kind,packet)||(shared(kind)&&audit.actual.minimumSize!==2)) throw Error('Invalid separation');
      return {...result,status:'checked',packet,minimumUniverse:n};
    }
  }
  return result;
}
