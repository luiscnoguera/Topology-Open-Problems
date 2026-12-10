// Run: node experiments/ch49-module-cost.js
const {mesh}=require('./ch49-persistence-certificates.js');
function moduleAudit(mesh){
  // Face-only interval model; skeleton guaranteed by a.
  function minimum({lower,upper,actual,cost,offered,a,correlated=false}){
    if(correlated)throw Error("interval-only model");
    const n=actual.length;if(n<2||lower.length!==n||upper.length!==n||cost.length!==n||actual.some((v,i)=>lower[i]>v||v>upper[i])||cost.some(c=>!Number.isSafeInteger(c)||c<=0))throw Error("invalid face model");
    const q=new Set(offered),sorted=actual.slice().sort((x,y)=>y-x),T1=sorted[0],T2=sorted[1],T0=Math.max(a,T1);
    const mandatory=actual.flatMap((v,i)=>Math.max(a,lower[i])<Math.min(T2,upper[i])||Math.max(a,T2,v)<Math.min(T1,upper[i])?[i]:[]);
    const ms=new Set(mandatory),tail=actual.flatMap((_,i)=>!ms.has(i)&&upper[i]>T0?[i]:[]);
    if(mandatory.some(i=>!q.has(i)))return {cost:Infinity,reads:[],mandatory,tail};
    const missing=tail.filter(i=>!q.has(i));
    if(missing.length>1)return {cost:Infinity,reads:[],mandatory,tail};
    const omit=missing[0]??tail.reduce((best,i)=>best===undefined||cost[i]>cost[best]?i:best,undefined);
    const reads=[...mandatory,...tail.filter(i=>i!==omit)];
    return {cost:reads.reduce((s,i)=>s+cost[i],0),reads,mandatory,tail,omit};
  }
  function check(name,faces,l,u,a,weights,offered){
    const M=mesh(faces),n=faces.length,A=[],max=Math.max(a,...u),times=Array.from({length:max-a+1},(_,i)=>a+i);
    function gen(v,i){if(i===n){A.push(v.slice());return}for(let x=l[i];x<=u[i];x++){v[i]=x;gen(v,i+1)}}gen(l.slice(),0);
    // Direct enumeration of supported boundary chains, no absent-face formula.
    function signature(v){return times.map(t=>{let present=0;for(let i=0;i<n;i++)if(v[i]<=t)present|=1<<i;const bs=new Set();for(let s=present;;s=(s-1)&present){let z=0;M.masks.forEach((w,i)=>{if(s&(1<<i))z^=w});bs.add(z);if(s===0)break}return bs.size}).join(",")}
    const sig=A.map(signature),opt=A.map(()=>Infinity);let comparisons=0,certified=0;
    for(let R=0;R<(1<<offered.length);R++){
      const key=v=>offered.filter((_,i)=>R&(1<<i)).map(i=>v[i]).join(","),g=new Map();
      A.forEach((v,i)=>{const k=key(v),prev=g.get(k);g.set(k,prev===undefined?sig[i]:prev===sig[i]?prev:false)});
      const cost=offered.reduce((s,q,i)=>s+(R&(1<<i)?weights[q]:0),0);
      A.forEach((v,i)=>{const yes=g.get(key(v))!==false, sub=offered.filter((_,i)=>R&(1<<i)),calc=minimum({lower:l,upper:u,actual:v,cost:weights,offered:sub,a}).cost<Infinity;
        if(yes!==calc)throw Error("module certificate mismatch "+name);comparisons++;if(yes){certified++;opt[i]=Math.min(opt[i],cost)}})
    }
    let hist={};A.forEach((v,i)=>{const val=minimum({lower:l,upper:u,actual:v,cost:weights,offered,a});if(val.cost!==opt[i])throw Error("module optimum mismatch "+name);const k=Number.isFinite(val.cost)?String(val.cost):"impossible";hist[k]=(hist[k]??0)+1});
    return {name,admissible:A.length,offered,comparisons,certified,hist};
  }
  const tet=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],oct=[];for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)oct.push([i,j,k]);
  const cases=[
    check("tetra 0..2, unit cost",tet,[0,0,0,0],[2,2,2,2],0,[1,1,1,1],[0,1,2,3]),
    check("tetra different intervals, restricted offered",tet,[0,1,0,2],[2,2,3,3],1,[4,1,3,5],[0,1,2]),
    check("octa 1..2, prior known faces and unequal costs",oct,[1,2,1,1,1,1,1,1],[2,2,1,2,2,2,2,2],0,[3,1,4,2,5,1,6,2],[0,1,2,3,4,5,6,7]),
    check("tetra a after all actual values in part of domain",tet,[0,0,0,0],[2,2,2,2],1,[4,2,5,3],[0,1,2,3])
  ];
  let rejected=false;try{minimum({correlated:true})}catch(e){rejected=String(e).includes("interval-only")}if(!rejected)throw Error("correlation guard");
  return {cases,comparisons:cases.reduce((s,c)=>s+c.comparisons,0),minima:cases.reduce((s,c)=>s+c.admissible,0),correlatedRejected:rejected};
}
console.log(JSON.stringify(moduleAudit(mesh),null,2));
