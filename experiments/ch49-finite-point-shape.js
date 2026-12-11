// Exact finite-point shape-mod-epsilon in one dimension.
const lp=require('./ch49-sample-polytope.js');
function Q(n,d=1n){if(typeof n==="string"&&n.includes("/")){const s=n.split("/");return Q(s[0],s[1])}n=BigInt(n);d=BigInt(d);if(!d)throw Error("denominator");if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return [n/a,d/a]}
function add(a,b){return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return Q(a[0]*b[0],a[1]*b[1])}
function div(a,b){return Q(a[0]*b[1],a[1]*b[0])}
function abs(a){return a[0]<0n?neg(a):a}
function cmp(a,b){let v=a[0]*b[1]-b[0]*a[1];return v<0n?-1:v>0n?1:0}
function fmt(a){return a[1]===1n?String(a[0]):a.join("/")}
function maximum(a){return a.reduce((x,y)=>cmp(x,y)>=0?x:y)}
function minimum(a){return a.reduce((x,y)=>cmp(x,y)<=0?x:y)}
function sorted(v){let a=v.map(x=>Q(x)).sort(cmp);if(a.some((x,i)=>i&&cmp(x,a[i-1])===0))throw Error("point list is not a set");return a}
function fit(V,W,e){
 const v=sorted(V),w=sorted(W),E=Q(e);if(E[0]<=0n)throw Error("positive tolerance required");if(v.length!==w.length)return null;
 if(v.length===0)return {orientation:1,a:"1",b:"0"};
 const twoE=mul(Q(2),E);
 for(const orientation of [1,-1]){
  const y=orientation===1?w:[...w].reverse();let lo=orientation===1?Q(0):null,hi=orientation===-1?Q(0):null,ok=true;
  for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++){
   const d=sub(v[i],v[j]),z=sub(sub(y[i],y[j]),twoE);
   if(!d[0]){if(z[0]>=0n)ok=false;continue}
   const a=div(z,d);
   if(d[0]>0n){if(lo===null||cmp(a,lo)>0)lo=a}else if(hi===null||cmp(a,hi)<0)hi=a;
  }
  if(!ok||(lo!==null&&hi!==null&&cmp(lo,hi)>=0))continue;
  const a=lo===null?sub(hi,Q(1)):hi===null?add(lo,Q(1)):div(add(lo,hi),Q(2));
  const r=y.map((x,i)=>sub(x,mul(a,v[i]))),b=div(add(minimum(r),maximum(r)),Q(2));
  if(!a[0]||r.some(x=>cmp(abs(sub(x,b)),E)>=0))throw Error("invalid affine witness");
  return {orientation,a:fmt(a),b:fmt(b)};
 }
 return null;
}
function tripleOracle(V,W,e){
 const v=sorted(V),w=sorted(W),t=div(sub(v[1],v[0]),sub(v[2],v[0])),E=Q(e);
 for(const y of [w,[...w].reverse()]){
  const delta=abs(sub(y[1],add(mul(sub(Q(1),t),y[0]),mul(t,y[2]))));
  if(cmp(delta,mul(Q(2),E))<0)return true;
 }
 return false
}
function integerRow(row){let d=row.reduce((p,x)=>p*x[1],1n);return row.map(x=>x[0]*(d/x[1]))}
function slackOracle(V,W,e,lp){
 const v=sorted(V),w=sorted(W),E=Q(e);if(v.length!==w.length)return false;if(v.length<=1)return true;
 const A=add(div(add(sub(w.at(-1),w[0]),mul(Q(2),E)),sub(v.at(-1),v[0])),Q(1));
 const B=add(add(add(maximum(w.map(abs)),mul(A,maximum(v.map(abs)))),E),Q(1));
 for(const o of [1,-1]){
  const y=o===1?w:[...w].reverse(),H=[[Q(1),Q(0),Q(0),A],[Q(-1),Q(0),Q(0),A],[Q(0),Q(1),Q(0),B],[Q(0),Q(-1),Q(0),B],[Q(0),Q(0),Q(-1),Q(0)],[Q(0),Q(0),Q(1),E],[Q(-o),Q(0),Q(1),Q(0)]];
  for(let i=0;i<v.length;i++)H.push([neg(v[i]),Q(-1),Q(1),sub(E,y[i])],[v[i],Q(1),Q(1),add(E,y[i])]);
  const vertices=lp.vertices(H.map(integerRow),3);if(vertices.some(x=>x[2][0]>0n))return true;
 }
 return false;
}
function audit(lp){
 const triples=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)triples.push([i,j,k]);
 let tripleChecks=0,lpChecks=0;
 for(const V of triples)for(const W of triples)for(const e of ["1/10","1/4","1/2","1"]){if(Boolean(fit(V,W,e))!==tripleOracle(V,W,e))throw Error("triple oracle");tripleChecks++}
 const quads=[[0,1,2,3],[0,1,3,5],[0,2,3,5],[0,1,4,5],[-2,-1,1,4]];
 for(let i=0;i<quads.length;i++)for(let j=0;j<quads.length;j++)for(const e of ["1/4","1/2"]){if(Boolean(fit(quads[i],quads[j],e))!==slackOracle(quads[i],quads[j],e,lp))throw Error("slack oracle");lpChecks++}
 const asym={forward:fit([0,1,2],[0,1,3],"1/5"),reverse:fit([0,1,3],[0,1,2],"1/5")};
 const pair=[[0,"1/2",2],[0,1,2]],mid=[0,"3/4",2],common=pair.map(w=>fit(mid,w,"1/5"));
 if(asym.forward||!asym.reverse||fit(pair[0],pair[1],"1/5")||fit(pair[1],pair[0],"1/5")||common.some(x=>!x)||fit([0,1,2],[0,1,3],"1/4")||!fit([0,1,2],[0,1,3],"251/1000"))throw Error("shape boundary");
 const candidates=[[0,1,2],[0,1,4],[0,2,3]],offers=[{cost:2,keep:w=>w.includes(1)},{cost:7,keep:w=>w.includes(2)},{cost:10,keep:w=>w.at(-1)===2}],table=[];let opt=null;
 for(let mask=0;mask<8;mask++){const reads=offers.filter((_,i)=>mask&(1<<i)),active=candidates.filter(w=>reads.every(r=>r.keep(w))),valid=active.some(v=>active.every(w=>fit(v,w,"1/10"))),oracle=active.some(v=>active.every(w=>tripleOracle(v,w,"1/10")));if(valid!==oracle)throw Error("minimum oracle");const cost=reads.reduce((s,r)=>s+r.cost,0);if(valid&&(opt===null||cost<opt))opt=cost;table.push({mask,active:active.length,cost,valid})}
 if(opt!==9||fit([0,1],[0,1,2],"10")||!fit([0],[7],"1/100")||!fit([],[],"1/100"))throw Error("mandatory tests");
 return {tripleChecks,slackLPChecks:lpChecks,asymmetry:asym,strictBoundary:true,pairWithoutMutualTolerance:{commonOutput:mid,witnesses:common},costTable:table,minimum:opt};
}
module.exports={fit,audit};
if(require.main===module)console.log(JSON.stringify(audit(lp),null,2));
