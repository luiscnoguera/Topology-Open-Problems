// Run: node experiments/ch49-unique-crossing.js
function frac(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let x=n<0n?-n:n,y=d;while(y){[x,y]=[y,x%y]}return [n/x,d/x]}
function add(a,b){return frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return frac(a[0]*b[0],a[1]*b[1])}
function div(a,b){return frac(a[0]*b[1],a[1]*b[0])}
function cmp(a,b){const x=a[0]*b[1]-b[0]*a[1];return x<0n?-1:x>0n?1:0}
function fmt(a){return a[1]===1n?String(a[0]):a.join("/")}
function edgeBad(a,b,c,d){
 // (a,b) and (c,d) are two points in the plane (upper early, -lower late).
 // All four are exact integer coordinates in a common positive scale.
 a=BigInt(a);b=BigInt(b);c=BigInt(c);d=BigInt(d);
 let lo=frac(0),hi=frac(1);
 for(const [x,y] of [[a,c],[b,d]]){
  if(x<0n&&y<0n)return null;
  if(x>=0n&&y>=0n)continue;
  const t=frac(-x,y-x);
  if(x<0n){if(cmp(t,lo)>0)lo=t}else{if(cmp(t,hi)<0)hi=t}
 }
 return cmp(lo,hi)<=0?lo:null;
}
function prepare(m,f){
 if(m.correlated)throw Error("independent intervals only");
 const k=m.columns[0]?.length;if(!k||k<2||m.columns.some(c=>c.length!==k))throw Error("uniform layers required");
 const nodes=m.columns.flat();if(f.length!==nodes.length)throw Error("wrong actual length");let total=0;
 nodes.forEach((n,i)=>{if(![n.lo,n.hi,n.cost,f[i]].every(Number.isSafeInteger)||n.lo>f[i]||f[i]>n.hi||n.cost<=0||typeof n.offered!=="boolean")throw Error("invalid node");total+=n.cost;if(!Number.isSafeInteger(total))throw Error("cost overflow")});
 const edges=new Map(),seen=new Set();
 for(const tri of m.triangles){if(tri.length!==3||new Set(tri).size!==3||tri.some(v=>!Number.isInteger(v)||v<0||v>=m.columns.length))throw Error("invalid triangle");tri.forEach(v=>seen.add(v));for(let j=0;j<3;j++){const e=[tri[j],tri[(j+1)%3]].sort((x,y)=>x-y);edges.set(e.join(","),e)}}
 if(seen.size!==m.columns.length)throw Error("uncovered base vertex");
 const tests=[];
 for(let v=0;v<m.columns.length;v++){const i=v*k,j=i+k-1;tests.push({support:[i],bad:(L,U)=>U(i)>=0?{kind:"bottom",v}:null},{support:[j],bad:(L,U)=>L(j)<=0?{kind:"top",v}:null})}
 for(const [v,w] of edges.values())for(let j=0;j<k-1;j++){
  const i=v*k+j,h=w*k+j;
  tests.push({support:[i,i+1,h,h+1],bad:(L,U)=>{
    const t=edgeBad(U(i),-L(i+1),U(h),-L(h+1));
    return t===null?null:{kind:"cross",edge:[v,w],layers:[j,j+1],weights:[fmt(sub(frac(1),t)),fmt(t)]};
  }});
 }
 return {nodes,tests,k,f};
}
function evaluate(P,R){const L=i=>R.has(i)?P.f[i]:P.nodes[i].lo,U=i=>R.has(i)?P.f[i]:P.nodes[i].hi;for(const test of P.tests){const w=test.bad(L,U);if(w!==null)return w}return null}
function obligations(P){
 const out=new Map();
 for(const test of P.tests){
  const A=test.support.filter(i=>P.nodes[i].offered),bad=[];
  for(let mask=0;mask<2**A.length;mask++){
   const R=new Set(A.filter((_,j)=>mask&(1<<j)));
   const L=i=>R.has(i)?P.f[i]:P.nodes[i].lo,U=i=>R.has(i)?P.f[i]:P.nodes[i].hi;
   if(test.bad(L,U)!==null)bad.push(mask);
  }
  for(const b of bad)if(!bad.some(c=>c!==b&&(c&b)===b)){
   const C=A.filter((_,j)=>!(b&(1<<j))).sort((x,y)=>x-y);out.set(C.join(","),C);
  }
 }
 const clauses=[...out.values()];
 // Subsumption: a smaller clause already forces a hit of its supersets.
 return clauses.filter((c,i)=>!clauses.some((d,j)=>j!==i&&d.length<c.length&&d.every(x=>c.includes(x))));
}
function solveCover(nodes,clauses){
 if(clauses.some(c=>!c.length))return {cost:null,reads:[]};
 const items=[...new Set(clauses.flat())].sort((x,y)=>x-y),memo=new Map();
 const masks=items.map(q=>clauses.reduce((s,c,i)=>c.includes(q)?s|(1n<<BigInt(i)):s,0n));
 const all=(1n<<BigInt(clauses.length))-1n;
 function dp(i,R){if(i===items.length)return R===0n?{cost:0,reads:[]}:null;
  if(R===0n)return {cost:0,reads:[]};
  const key=i+":"+R;if(memo.has(key))return memo.get(key);
  const skip=dp(i+1,R),t=dp(i+1,R&~masks[i]);const take=t===null?null:{cost:nodes[items[i]].cost+t.cost,reads:[items[i],...t.reads]};
  const best=skip===null?take:take===null||skip.cost<=take.cost?skip:take;memo.set(key,best);return best;
 }
 return dp(0,all)??{cost:null,reads:[]};
}
function optimize(m,f){const P=prepare(m,f),C=obligations(P),s=solveCover(P.nodes,C);return {...s,clauses:C}}
function oracleBad(m,f){
 // Independent polygon clipping in barycentric coordinates. No edge reduction,
 // no adjacent-layer reduction, no interval-extremum or obligation criterion.
 const k=m.columns[0].length;
 for(let v=0;v<m.columns.length;v++)if(f[v*k]>=0||f[v*k+k-1]<=0)return true;
 const dot=(p,x)=>p.reduce((s,a,i)=>add(s,mul(a,frac(x[i]))),frac(0));
 function clip(poly,x){
  const out=[];
  for(let i=0;i<poly.length;i++){
   const p=poly[i],q=poly[(i+1)%poly.length],s=dot(p,x),t=dot(q,x),inside=s[0]>=0n,next=t[0]>=0n;
   if(inside)out.push(p);
   if(inside!==next){
    const z=div(s,sub(s,t));out.push(p.map((a,j)=>add(a,mul(z,sub(q[j],a)))));
   }
  }return out;
 }
 for(const tri of m.triangles)for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
  let poly=[[frac(1),frac(0),frac(0)],[frac(0),frac(1),frac(0)],[frac(0),frac(0),frac(1)]];
  poly=clip(poly,tri.map(v=>f[v*k+i]));poly=clip(poly,tri.map(v=>-f[v*k+j]));if(poly.length)return true;
 }
 return false;
}
function audit(oldOptimize){
 const nd=(lo,hi=lo,cost=1,offered=lo!==hi)=>({lo,hi,cost,offered}),tetra=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],fixed=a=>a.map(x=>nd(x));
 const model=(columns,extra={})=>({columns,triangles:tetra,...extra});
 const mixed=model([fixed([-4,-1,-2,4]),fixed([-4,2,1,4]),fixed([-4,-1,-2,4]),fixed([-4,2,1,4])]);
 const mixedF=mixed.columns.flat().map(n=>n.lo),mixedWitness=evaluate(prepare(mixed,mixedF),new Set());
 if(!mixedWitness||mixedWitness.kind!=="cross"||!oracleBad(mixed,mixedF)||edgeBad(-1,2,2,-1)===null)throw Error("interior edge test");
 // Independent exact count on a single piecewise-linear fiber. A zero slab
 // contributes infinitely many distinct zeros. Otherwise count zero nodes
 // once, and strict sign changes in open slabs.
 function fiberRoots(a){if(a.some((x,j)=>j>0&&x===0&&a[j-1]===0))return null;return a.filter(x=>x===0).length+a.slice(1).filter((x,j)=>x*a[j]<0).length}
 const fiberCounts=[fiberRoots([-4,-1,-2,4]),fiberRoots([-4,2,1,4]),fiberRoots([-8,1,-1,8]),fiberRoots([-4,0,0,4]),fiberRoots([-4,0,2,4])];
 if(JSON.stringify(fiberCounts)!=="[1,1,3,null,1]")throw Error("direct fiber-root count");
 const saving=model(Array.from({length:4},()=>[nd(-8),nd(-6,-2,2),nd(-6,-2,7),nd(8)]),{scale:2});
 const savingF=Array.from({length:4},()=>[-8,-4,-3,8]).flat(),savingResult=optimize(saving,savingF);
 if(savingResult.cost!==0||savingResult.clauses.length)throw Error("saving");
 if(oldOptimize&&oldOptimize(saving,savingF).cost!==36)throw Error("old monotonic optimizer disagrees");
 const base=(offer=true)=>model([[nd(-4),nd(-5,-1,2,offer),nd(-2),nd(4)],[nd(-4),nd(2),nd(1,5,7),nd(4)],fixed([-4,-4,4,4]),fixed([-4,-4,4,4])]);
 // Endpoints need not bound all interior values: only signs matter.
 const m=base(),actual=[-4,-5,-2,4,-4,2,5,4,-4,-4,4,4,-4,-4,4,4];
 const restricted=base(false);
 const forced=model([[nd(-4),nd(-2,1,3),nd(-1),nd(4)],[nd(-4),nd(1),nd(-1,2,8),nd(4)],fixed([-4,-4,4,4]),fixed([-4,-4,4,4])]);
 const zero=model(Array.from({length:4},()=>fixed([-4,0,0,4])));
 const nodal=model(Array.from({length:4},()=>fixed([-4,0,2,4])));
 const signs=model([[nd(-1,0,5),nd(0),nd(1),nd(2)],[nd(-2),nd(-1),nd(0),nd(1,2,3)],fixed([-2,-1,0,2]),fixed([-2,-1,0,2])]);
 const small=model([[nd(-2),nd(-1,1,2),nd(-1,1,4),nd(2)],[nd(-2),nd(-1,1,3),nd(-1,1,5),nd(2)],fixed([-2,-1,1,2]),fixed([-2,-1,1,2])]);
 function check(name,m){
  const ns=m.columns.flat(),off=ns.flatMap((n,i)=>n.offered?[i]:[]),A=[];
  function gen(v){if(v.length===ns.length){A.push(v);return}let n=ns[v.length];for(let x=n.lo;x<=n.hi;x++)gen([...v,x])}gen([]);
  const good=A.map(v=>!oracleBad(m,v)),P=A.map(v=>prepare(m,v)),C=P.map(obligations),opt=A.map(()=>Infinity);let comparisons=0;
  for(let mask=0;mask<2**off.length;mask++){
   const S=off.filter((_,j)=>mask&(1<<j)),R=new Set(S),key=v=>S.map(i=>v[i]).join(","),groups=new Map(),cost=S.reduce((s,i)=>s+ns[i].cost,0);
   A.forEach((v,i)=>groups.set(key(v),(groups.get(key(v))??true)&&good[i]));
   A.forEach((v,i)=>{const e=groups.get(key(v)),a=evaluate(P[i],R)===null,b=C[i].every(c=>c.some(q=>R.has(q)));if(a!==e||b!==e)throw Error("certificate mismatch "+name);comparisons++;if(e)opt[i]=Math.min(opt[i],cost)});
  }
  const hist={};A.forEach((v,i)=>{const s=solveCover(ns,C[i]),expected=Number.isFinite(opt[i])?opt[i]:null;if(s.cost!==expected)throw Error("minimum mismatch "+name);if(s.cost!==null&&(evaluate(P[i],new Set(s.reads))!==null||s.reads.reduce((c,j)=>c+ns[j].cost,0)!==s.cost))throw Error("bad witness");hist[String(expected)]=(hist[String(expected)]??0)+1});
  return {name,completions:A.length,offered:off.length,comparisons,validRealizations:good.filter(Boolean).length,hist};
 }
 const octa={columns:[...small.columns,fixed([-2,-1,1,2]),fixed([-2,-1,1,2])],triangles:[]};
 for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)octa.triangles.push([i,j,k]);
 const cases=[check("octahedral boxes",octa),check("edge interaction and alternatives",m),check("restricted offer",restricted),check("forced reads at vertices",forced),check("interior reversal",mixed),check("zero slab",zero),check("single nodal zero",nodal),check("strict exterior signs",signs),check("small tetrahedral boxes",small)];
 const exact=optimize(m,actual),restrictedResult=optimize(restricted,actual);
 if(exact.cost!==2||restrictedResult.cost!==7||optimize(mixed,mixedF).cost!==null||optimize(zero,zero.columns.flat().map(n=>n.lo)).cost!==null||optimize(nodal,nodal.columns.flat().map(n=>n.lo)).cost!==0)throw Error("explicit optimum test");
 const impossible=base(false);impossible.columns[1][2].offered=false;const impossibleResult=optimize(impossible,actual);if(impossibleResult.cost!==null)throw Error("restricted impossible");
 const corr=model(Array.from({length:4},()=>[nd(-4),nd(-1,1),nd(-1,1),nd(4)]),{correlated:true});
 const c0=Array.from({length:4},()=>[-4,-1,-1,4]).flat(),c1=Array.from({length:4},()=>[-4,1,1,4]).flat(),bad=Array.from({length:4},()=>[-4,1,-1,4]).flat();
 if(oracleBad(corr,c0)||oracleBad(corr,c1)||!oracleBad(corr,bad))throw Error("correlation example");
 let rejected=false;try{optimize(corr,c0)}catch(e){rejected=String(e).includes("independent intervals")}if(!rejected)throw Error("correlation guard");
 return {cases,totalComparisons:cases.reduce((s,c)=>s+c.comparisons,0),totalOptima:cases.reduce((s,c)=>s+c.completions,0),tests:{mixedWitness,fiberCounts,saving:{uniqueCost:savingResult.cost,monotoneCost:36,scale:2,columns:4},exact,restricted:restrictedResult,impossible:impossibleResult},correlated:{rejected,badBoxCompletion:true}};
}
module.exports={optimize,oracleBad,audit};
if(require.main===module)console.log(JSON.stringify(audit(require('./ch49-prism-certificates.js').optimize),null,2));
