// Exact rational LP over a measurement polytope; reuses Bernstein matrix generation.
// Run: node experiments/ch49-sample-polytope.js
const {makeTests}=require('./ch49-ambient-homotopy.js');
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
function read(x){let a=String(x).split('/');if(a.length>2)throw Error("bad rational");return q(a[0],a[1]??1)}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>{let x=a[0]*b[1]-b[0]*a[1];return x<0n?-1:x>0n?1:0};
const fmt=a=>a[1]===1n?String(a[0]):a.join('/');
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),q(0));
function pow(a,e){return q(a[0]**BigInt(e),a[1]**BigInt(e))}
function integerRow(row){let d=row.reduce((s,x)=>s*x[1]/gcd(s,x[1]),1n);return normalize(row.map(x=>x[0]*(d/x[1])))}
function normalize(row){let g=row.reduce((s,x)=>gcd(s,x),0n);return g?row.map(x=>x/g):row}
function unique(rows){return [...new Map(rows.map(r=>{r=normalize(r);return [r.join(','),r]})).values()]}
function solveSquare(rows,n){
 let A=rows.map(r=>r.map(x=>q(x)));
 for(let j=0;j<n;j++){let i=A.findIndex((r,i)=>i>=j&&r[j][0]!==0n);if(i<0)return null;[A[j],A[i]]=[A[i],A[j]];let p=A[j][j];A[j]=A[j].map(x=>div(x,p));for(let k=0;k<n;k++)if(k!==j){let t=A[k][j];A[k]=A[k].map((x,i)=>sub(x,mul(t,A[j][i])))}}
 return A.map(r=>r[n]);
}
function vertices(rows,n){
 const V=new Map();
 function go(i,S){if(S.length===n){let v=solveSquare(S,n);if(v&&rows.every(r=>cmp(dot(r.slice(0,n).map(x=>q(x)),v),q(r[n]))<=0))V.set(v.map(fmt).join(','),v);return}
  for(let j=i;j<=rows.length-(n-S.length);j++)go(j+1,[...S,rows[j]])}
 go(0,[]);return [...V.values()]
}
// Independent feasibility oracle (Fourier-Motzkin, weak rational inequalities).
function feasible(rows,n){
 rows=unique(rows);
 for(let k=n-1;k>=0;k--){
  let pos=[],neg=[],zero=[];
  for(const r of rows)(r[k]>0n?pos:r[k]<0n?neg:zero).push(r);
  const drop=r=>r.filter((_,i)=>i!==k);
  let next=zero.map(drop);
  for(const p of pos)for(const m of neg)next.push(drop(p.map((x,i)=>p[k]*m[i]-m[k]*x)));
  rows=unique(next);
  if(rows.some(r=>r.slice(0,k).every(x=>x===0n)&&r[k]<0n))return false;
 }
 return rows.every(r=>r[0]>=0n)
}
function prepare(model){
 if(model.terms.some(t=>t.lo===t.hi&&t.actual!==t.lo))throw Error("invalid fixed coefficient");
 if(model.coefficientScale!==1)throw Error("this experiment uses unscaled coefficient values");
 const P=makeTests(model),U=P.terms.flatMap((t,i)=>t.lo===t.hi?[]:[i]),n=U.length,actual=U.map(i=>q(P.terms[i].actual));
 const split=row=>{let w=U.map(i=>row[i]),b=row.reduce((s,x,i)=>s+(U.includes(i)?0n:x*BigInt(P.terms[i].lo)),0n);return [...w,b]};
 const tests=P.tests.map(t=>t.alternatives.map(a=>a.map(split)));
 const bounds=[];for(let j=0;j<n;j++){let r=Array(n+1).fill(0n);r[j]=1n;r[n]=BigInt(P.terms[U[j]].hi);bounds.push(r);r=r.map(x=>-x);r[n]=-BigInt(P.terms[U[j]].lo);bounds.push(r)}
 function measure(s){
  if(s.point.length!==3)throw Error("bad point");
  const p=s.point.map(read),w=P.terms.map(t=>t.exp.reduce((v,e,j)=>mul(v,pow(p[j],e)),q(1)));
  const c=w.reduce((z,x,i)=>U.includes(i)?z:add(z,mul(x,q(P.terms[i].lo))),q(0)),a=U.map(i=>w[i]);
  const lo=read(s.lo),hi=read(s.hi);if(cmp(lo,hi)>0)throw Error("invalid observation");
  return [integerRow([...a,sub(hi,c)]),integerRow([...a.map(neg),sub(c,lo)])]
 }
 const mandatory=(model.mandatory??[]).flatMap(measure),offers=(model.offers??[]).map(s=>{if(!Number.isSafeInteger(s.cost)||s.cost<=0)throw Error("bad cost");return {...s,rows:measure(s)}});
 if(!Number.isSafeInteger(offers.reduce((s,o)=>s+o.cost,0)))throw Error("cost overflow");
 const data=R=>unique([...bounds,...mandatory,...R.flatMap(i=>offers[i].rows)]);
 return {P,U,n,actual,tests,offers,data};
}
function evaluate(P,R,oracle=false){
 const rows=P.data(R),n=P.n,V=oracle?null:vertices(rows,n);
 const nonempty=oracle?feasible(rows,n):V.length>0;
 if(!nonempty)return {status:"inconsistent"};
 const cache=new Map();
 function positive(r){
  // r is affine objective [w,b], strict positivity on the entire polytope.
  const key=normalize(r).join(',');if(cache.has(key))return cache.get(key);
  const ok=oracle?!feasible([...rows,r.map((x,i)=>i===n?-x:x)],n):
    V.every(v=>add(dot(r.slice(0,n).map(x=>q(x)),v),q(r[n]))[0]>0n);
  cache.set(key,ok);return ok;
 }
 const good=P.tests.every(t=>t.some(a=>a.every(positive)));
 return {status:good?"pass":"fail",...(oracle?{}:{vertices:V.map(v=>v.map(fmt)).sort(),widths:P.U.map((_,j)=>fmt(sub(V.reduce((x,v)=>cmp(x,v[j])>=0?x:v[j],V[0][j]),V.reduce((x,v)=>cmp(x,v[j])<=0?x:v[j],V[0][j]))))})}
}
// Produce an explicit alternative index and attained positive row margin
// for each spatial box/patch, using the exact vertex representation.
function witness(P,R){
 const V=vertices(P.data(R),P.n);if(!V.length)return null;const cache=new Map();
 function minimum(r){const key=r.join(',');if(cache.has(key))return cache.get(key);let m=null;
  for(const v of V){const x=add(dot(r.slice(0,P.n).map(x=>q(x)),v),q(r[P.n]));if(m===null||cmp(x,m)<0)m=x}
  cache.set(key,m);return m;
 }
 const boxes=[];
 for(let i=0;i<P.tests.length;i++){
  const test=P.tests[i];let picked=null;
  for(let j=0;j<test.length;j++){let m=null;for(const row of test[j]){const v=minimum(row);if(m===null||cmp(v,m)<0)m=v;if(m[0]<=0n)break}
   if(m[0]>0n){picked={alternative:j,margin:div(m,q(P.P.scale))};break}
  }
  if(!picked)return null;boxes.push(picked)
 }
 return boxes.map(b=>({alternative:b.alternative,margin:fmt(b.margin)}));
}
function optimize(P){
 // Reject inconsistent fixed-instance observations (including unused offers).
 if(!P.data(P.offers.map((_,i)=>i)).every(r=>cmp(dot(r.slice(0,P.n).map(x=>q(x)),P.actual),q(r[P.n]))<=0))throw Error("actual not compatible");
 let best=null,reads=[];
 function go(i,R,c){if(best!==null&&c>=best)return;let e=evaluate(P,R);if(e.status==="pass"){best=c;reads=R;return}if(i===P.offers.length)return;go(i+1,R,c);go(i+1,[...R,i],c+P.offers[i].cost)}
 go(0,[],0);return {cost:best,reads}
}
function audit(){
 const t=(exp,lo,hi=lo,actual=lo)=>({exp,lo,hi,actual,cost:1,offered:false});
 const m={degree:2,coordinateScale:4,coefficientScale:1,grid:[-8,-4,-2,-1,0,1,2,3,4,8],mixed:[[-1,-1,0,0]],terms:[t([2,0,0],1),t([0,2,0],1),t([0,0,2],1),t([1,0,0],-1,0,0),t([0,0,0],-1,0,-1)]};
 const s=(point,lo,hi=lo,cost=1)=>({point,lo,hi,cost}),a=s([1,0,0],0,0,2),b=s([0,0,0],-1,-1,5);
 const models=[["independent hull",m],["correlated exact sample",{...m,mandatory:[a]}],["minimum acquisition",{...m,offers:[a,b]}],["unisolvent noisy",{...m,mandatory:[s([0,0,0],-1,'-31/32'),s([1,0,0],'-1/32','1/32')]}],["rank defect",{...m,mandatory:[b]}],["point polytope",{...m,mandatory:[a,b]}],["inconsistent",{...m,mandatory:[s([0,0,0],1)]}]];
 const cases=[];let comparisons=0;
 for(const [name,model] of models){const P=prepare(model),e=evaluate(P,[]);let best=null;
  for(let mask=0;mask<2**P.offers.length;mask++){let R=P.offers.flatMap((_,i)=>mask&(1<<i)?[i]:[]),p=evaluate(P,R),o=evaluate(P,R,true);if(p.status!==o.status)throw Error("oracle mismatch "+name);comparisons++;if(o.status==="pass"){let c=R.reduce((s,i)=>s+P.offers[i].cost,0);if(best===null||c<best)best=c}}
  let result=null;if(e.status!=="inconsistent"){result=optimize(P);if(result.cost!==best)throw Error("minimum mismatch "+name)}
  let summary=null;
  if(result&&result.cost!==null){let cert=witness(P,result.reads);if(!cert||cert.length!==P.tests.length)throw Error("missing witness");let m=cert.map(x=>read(x.margin)).reduce((x,y)=>cmp(x,y)<=0?x:y);if(m[0]<=0n)throw Error("nonpositive margin");summary={certifiedBoxes:cert.length,minimumMargin:fmt(m)}}
  cases.push({name,...e,...(result??{}),...(summary??{})})
 }
 if(cases[0].status!=="fail"||cases[1].status!=="pass"||cases[2].cost!==2||cases[3].status!=="pass"||cases[4].widths[0]!=="1"||cases[5].vertices.length!==1||cases[6].status!=="inconsistent")throw Error("mandatory regression "+JSON.stringify(cases));
 // Direct LP rows with exact point and oblique segments, zero strict margin.
 const tests=[{rows:[[1n,0n,1n],[-1n,0n,0n],[0n,1n,1n],[0n,-1n,0n],[1n,1n,1n],[-1n,-1n,-1n]],n:2},{rows:[[1n,0n,0n],[-1n,0n,0n],[0n,1n,0n],[0n,-1n,0n]],n:2}];let rowComparisons=0;
 for(const {rows,n} of tests)for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){let r=[BigInt(a),BigInt(b),BigInt(c)],v=vertices(rows,n);let x=v.every(p=>add(dot(r.slice(0,n).map(x=>q(x)),p),q(r[n]))[0]>0n),y=!feasible([...rows,[r[0],r[1],-r[2]]],n);if(x!==y)throw Error("LP row mismatch");rowComparisons++}
 return {cases,comparisons,minimumComparisons:cases.filter(c=>c.status!=="inconsistent").length,rowComparisons};
}
module.exports={prepare,evaluate,optimize,witness,vertices,feasible,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
