// Run: node experiments/ch49-rank-persistence.js
const {mesh}=require('./ch49-persistence-certificates.js');
// General binary algebra: arbitrary-width BigInt edge/face/coefficient vectors.
const bit=(x,i)=>Boolean(x&(1n<<BigInt(i))),one=i=>1n<<BigInt(i),B=x=>BigInt(x>>>0);
function reduce(p,v){while(v.z){const i=v.z.toString(2).length-1;if(!p.has(i))return i;const w=p.get(i);v.z^=w.z;v.x^=w.x;v.a^=w.a}return -1}
function linearSignatures(boundaries,Z){
  if([...boundaries,...Z].some(x=>typeof x!=="bigint"||x<0n))throw Error("nonnegative BigInt columns required");
  const p=new Map(),deps=[];
  boundaries.forEach((z,i)=>{const v={z,x:one(i),a:0n},j=reduce(p,v);if(j>=0)p.set(j,v)});
  Z.forEach((z,i)=>{const v={z,x:0n,a:one(i)},j=reduce(p,v);if(j<0)deps.push(v);else p.set(j,v)});
  for(const d of deps){let z=0n;Z.forEach((w,i)=>{if(bit(d.a,i))z^=w});boundaries.forEach((w,i)=>{if(bit(d.x,i))z^=w});if(z)throw Error("bad relation")}
  return {r:deps.length,basis:deps.map(d=>d.a),fillings:deps.map(d=>d.x),rows:boundaries.map((_,i)=>deps.reduce((s,v,j)=>bit(v.x,i)?s|one(j+1):s,1n))};
}
function insert(p,z){const v={z,x:0n,a:0n},i=reduce(p,v);if(i<0)return false;p.set(i,v);return true}
// Each offered item is one genuinely late reading, with the common augmented
// signature of its face cofaces. Initial rows are known absent before reads.
// Exact safe integer costs; arbitrary real weights in the mathematical proof.
function minimumRankReads(r,initial,offered){
  if(!Number.isInteger(r)||r<0||[...initial,...offered.map(o=>o.row)].some(x=>typeof x!=="bigint"||x<0n||!(x&1n)||x>>BigInt(r+1)))throw Error("invalid augmented row");
  if(offered.some(o=>!Number.isSafeInteger(o.cost)||o.cost<=0)||!Number.isSafeInteger(offered.reduce((s,o)=>s+o.cost,0)))throw Error("positive safe integer costs required");
  if(r===0)return {cost:0,chosen:[],rank:0};
  const piv=new Map();initial.forEach(z=>insert(piv,z));let cost=0,chosen=[];
  for(const o of offered.slice().sort((a,b)=>a.cost-b.cost)){if(piv.size===r+1)break;if(insert(piv,o.row)){cost+=o.cost;chosen.push(o.id)}}
  return {cost:piv.size===r+1?cost:Infinity,chosen:piv.size===r+1?chosen:[],rank:piv.size};
}
// Face-only interface. Bounds are the lower envelopes at faces; the caller
// must supply the already-verified guaranteed-birth premise, not arbitrary
// correlated marginal bounds. The output includes an actual optimal witness.
function faceOnlyMinimum({boundaries,cycles,lower,actual,b,offered,guaranteedBirth,correlated=false}){
  if(correlated)throw Error("interval-only model");
  if(guaranteedBirth!==true)throw Error("birth must be guaranteed");
  const {r,rows,basis,fillings}=linearSignatures(boundaries,cycles);
  if(lower.length!==rows.length||actual.length!==rows.length||lower.some((x,i)=>x>actual[i]))throw Error("invalid lower envelopes");
  if(new Set(offered.map(o=>o.id)).size!==offered.length||offered.some(o=>!Number.isInteger(o.id)||o.id<0||o.id>=rows.length))throw Error("invalid offered faces");
  return {r,basis,fillings,...minimumRankReads(r,rows.filter((_,i)=>lower[i]>b),offered.filter(o=>actual[o.id]>b).map(o=>({...o,row:rows[o.id]})))};
}
function boundaryColumns(faces){
  const edges=new Map(),columns=faces.map(f=>{
    if(f.length!==3||new Set(f).size!==3)throw Error("triangles required");
    let z=0n;for(let i=0;i<3;i++){const key=JSON.stringify([f[i],f[(i+1)%3]].sort((a,b)=>a-b));if(!edges.has(key))edges.set(key,edges.size);z|=one(edges.get(key))}return z
  });return {edges,columns}
}
// The small-mesh oracle below uses the existing legacy mesh helper only for
// enumerating small boundaries. The production functions above have no 32-bit cap.
function audit(mesh){
 function prepare(M,Z,l,u,vars,correlated=false){
  if(correlated)throw Error("interval-only model");
  const n=M.faces.length,{r,rows}=linearSignatures(M.masks.map(B),Z),cells=[...M.faces,...M.edges.map(e=>e.split(",").map(Number)),...Array.from(new Set(M.faces.flat())).map(v=>[v])],le=(i,j)=>cells[i].every(x=>cells[j].includes(x));
  const support=M.edges.flatMap((_,i)=>Z.some(z=>bit(z,i))?[n+i]:[]);
  const L=cells.map((_,i)=>Math.max(...l.filter((_,j)=>le(j,i)))),U=cells.map((_,i)=>Math.min(...u.filter((_,j)=>le(i,j))));
  if(!support.every(i=>U[i]<=0))throw Error("birth not guaranteed");if(L.some((v,i)=>v>U[i]))throw Error("infeasible intervals");
  const initial=rows.filter((_,i)=>L[i]>1),cofaces=vars.map(q=>rows.filter((_,i)=>le(q,i)));
  function optimum(v,w,R=null){
    const offered=[];
    for(let i=0;i<vars.length;i++){if(v[vars[i]]<=1||(R!==null&&!(R&(1<<i))))continue;
      const rs=cofaces[i];if(!rs.length||rs.some(z=>z!==rs[0]))throw Error("late signatures differ");
      offered.push({row:rs[0],cost:w[i],id:vars[i]})}
    return minimumRankReads(r,initial,offered).cost
  }
  return {r,rows,cells,le,support,optimum}
 }
 function model(faces,zfn,low,high,overrides=[],weights=null){
  const M=mesh(faces),n=faces.length,Z=zfn(M).map(B),cells=[...M.faces,...M.edges.map(e=>e.split(",").map(Number)),...Array.from(new Set(faces.flat())).map(v=>[v])],l=cells.map((_,i)=>i<n?low:0),u=cells.map((_,i)=>i<n?high:0);
  for(const [i,a,b] of overrides){l[i]=a;u[i]=b}const vars=cells.flatMap((_,i)=>l[i]!==u[i]?[i]:[]),w=weights??vars.map((_,i)=>1+(7*i+3)%5),D=prepare(M,Z,l,u,vars),A=[];
  function gen(v,k){if(k===vars.length){if(cells.every((_,i)=>cells.every((_,j)=>!D.le(i,j)||v[i]<=v[j])))A.push(v.slice());return}const i=vars[k];for(let z=l[i];z<=u[i];z++){v[i]=z;gen(v,k+1)}}gen(l.slice(),0);
  // Oracle deliberately enumerates coefficients and every supported face chain.
  const combos=new Set();for(let i=1;i<(1<<Z.length);i++){let z=0n;Z.forEach((v,j)=>{if(i&(1<<j))z^=v});combos.add(z)}
  function good(v){if(D.support.some(i=>v[i]>0))return false;let present=0;for(let i=0;i<n;i++)if(v[i]<=1)present|=1<<i;for(let t=present;;t=(t-1)&present){let z=0n;M.masks.forEach((v,i)=>{if(t&(1<<i))z^=B(v)});if(combos.has(z))return false;if(t===0)break}return true}
  const actual=A.map(good),opt=A.map(()=>Infinity);let comparisons=0,certified=0;
  for(let R=0;R<(1<<vars.length);R++){const key=v=>vars.filter((_,i)=>R&(1<<i)).map(i=>v[i]).join(","),groups=new Map();A.forEach((v,i)=>groups.set(key(v),(groups.get(key(v))??true)&&actual[i]));const cost=w.reduce((s,x,i)=>s+(R&(1<<i)?x:0),0);A.forEach((v,i)=>{const yes=groups.get(key(v));if(yes!==Number.isFinite(D.optimum(v,w,R)))throw Error("certificate mismatch");comparisons++;if(yes){certified++;opt[i]=Math.min(opt[i],cost)}})}
  let hist={};A.forEach((v,i)=>{if(D.optimum(v,w)!==opt[i])throw Error("cost mismatch");const k=Number.isFinite(opt[i])?String(opt[i]):"impossible";hist[k]=(hist[k]??0)+1});
  return {M,Z,l,u,vars,w,D,good,A,summary:{k:Z.length,r:D.r,faces:n,variables:vars.length,admissible:A.length,comparisons,certified,actualIndependent:actual.filter(Boolean).length,hist,weights:w}}
 }
 const tet=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],oct=[];for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)oct.push([i,j,k]);
 const zfaces=ids=>M=>ids.map(i=>M.masks[i]),tetModel=ids=>model(tet,zfaces(ids),0,2,[],[1,1,1,1]);
 const T1=tetModel([0]),T2=tetModel([1]),T12=tetModel([0,1]),T123=tetModel([0,1,2]),required=[T1,T2,T12,T123].map(m=>m.D.optimum(m.u,m.w));if(required.join(",")!=="2,2,3,4")throw Error("tetra minima");
 const O=model(oct,zfaces([0,1,2,3]),1,2,[[0,2,2]]),rep=model(tet,zfaces([0,0,1]),0,2);
 const tor=[],id=(i,j)=>((i+3)%3)*3+(j+3)%3;for(let i=0;i<3;i++)for(let j=0;j<3;j++)tor.push([id(i,j),id(i+1,j),id(i+1,j+1)],[id(i,j),id(i+1,j+1),id(i,j+1)]);
 function loops(M){let x=0,y=0;for(let i=0;i<3;i++){x|=1<<M.em.get([id(i,0),id(i+1,0)].sort((a,b)=>a-b).join(","));y|=1<<M.em.get([id(0,i),id(0,i+1)].sort((a,b)=>a-b).join(","))}return [x,y]}
 const ov=Array.from({length:16},(_,i)=>[i+2,2,2]),R0=model(tor,loops,1,2,ov),mixed=model(tor,M=>[...loops(M),M.masks[0]],1,2,ov);if(R0.D.r!==0||mixed.D.r!==1)throw Error("torus ranks");
 const om=mesh(oct),vi=om.faces.length+om.edges.length+Array.from(new Set(oct.flat())).indexOf(1);
 const mvBounds=[[0,2,2],[1,2,2],[2,2,2],[3,1,1],[vi,1,2],...om.edges.flatMap((e,i)=>e.split(",").includes("1")?[[om.faces.length+i,1,2]]:[])];
 const mvWeights=Array.from({length:9},(_,i)=>i===8?1:5);
 const MV=model(oct,zfaces([0,1,2]),1,2,mvBounds,mvWeights);
 if(MV.D.optimum(MV.u,MV.w)!==1)throw Error("late vertex should be uniquely cheapest");
 const big=[];for(let i=0;i<20;i++){big.push([20,i,(i+1)%20],[21,i,(i+1)%20])}
 const bc=boundaryColumns(big),large=faceOnlyMinimum({boundaries:bc.columns,cycles:bc.columns.slice(0,35),lower:Array(40).fill(0),actual:Array(40).fill(2),b:1,offered:big.map((_,id)=>({id,cost:1})),guaranteedBirth:true});
 if(large.r!==35||large.cost!==36||large.rank!==36||large.chosen.length!==36)throw Error("large-width regression");
 const corr=[[2,2,2,1],[2,2,1,2]].map(v=>[...v,...T12.l.slice(4)]);if(!corr.every(T12.good)||T12.good(corr[0].map((_,i)=>Math.min(...corr.map(v=>v[i])))))throw Error("correlation");
 let rejected=false;try{prepare(T12.M,T12.Z,T12.l,T12.u,T12.vars,true)}catch(e){rejected=String(e).includes("interval-only model")}if(!rejected)throw Error("correlation guard");
 const cases=[T1,T2,T12,T123,O,rep,R0,mixed,MV].map((m,i)=>({name:["tetra one","tetra other","tetra pair","tetra triple","octa four preexcluded","tetra repeated","torus r=0","torus 0<r<k","octa vertex"][i],...m.summary}));
 return {required,cases,totalComparisons:cases.reduce((s,c)=>s+c.comparisons,0),totalMinimumComparisons:cases.reduce((s,c)=>s+c.admissible,0),correlated:{rejected,trueMinimum:0},large:{faces:40,edges:bc.edges.size,k:35,r:large.r,rank:large.rank,cost:large.cost}}
}
module.exports={linearSignatures,minimumRankReads,faceOnlyMinimum,boundaryColumns,audit};
if(require.main===module)console.log(JSON.stringify(audit(mesh),null,2));
