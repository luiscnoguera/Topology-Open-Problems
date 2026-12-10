// Run: node experiments/ch49-module-persistence.js
const {mesh}=require('./ch49-persistence-certificates.js');
function clamp(a,h,x){return Math.min(h,Math.max(a,x))}
function horizon(f,a){if(f.length<2)throw Error("at least two faces required");let first=-Infinity,second=-Infinity;for(const x of f){if(x>=first){second=first;first=x}else if(x>second)second=x}return Math.max(a,second)}
function criterion(L,U,f,a){
  const h=horizon(f,a);
  return L.every((l,i)=>clamp(a,h,l)===clamp(a,h,U[i]))&&U.filter(u=>u>h).length<=1;
}
function optimize(L,U,f,a,offered,cost,correlated=false){
  if(correlated)throw Error("interval-only model: correlated completions require a different oracle");
  const h=horizon(f,a),n=f.length,D=f.flatMap((_,i)=>clamp(a,h,L[i])!==clamp(a,h,U[i])?[i]:[]);
  const Q=new Set(offered);
  let minimum=Infinity,reads=[];
  for(let p=0;p<n;p++){
    if(f.some((v,i)=>i!==p&&v>h))continue;
    const R=[...new Set([...D,...U.flatMap((v,i)=>i!==p&&v>h?[i]:[])])];
    if(R.some(i=>!Q.has(i)))continue;
    const c=R.reduce((s,i)=>s+cost[i],0);
    if(c<minimum){minimum=c;reads=R}
  }
  return {h,minimum,reads};
}
function fastOpt(L,U,f,a,offered,cost){
  const h=horizon(f,a),D=f.flatMap((_,i)=>clamp(a,h,L[i])!==clamp(a,h,U[i])?[i]:[]);
  const Q=new Set(offered),mandatory=new Set(D);
  if(D.some(i=>!Q.has(i)))return Infinity;
  const T=f.flatMap((v,i)=>v<=h&&U[i]>h&&!mandatory.has(i)?[i]:[]);
  const late=f.filter(v=>v>h).length,unoffered=T.filter(i=>!Q.has(i));
  if(unoffered.length>1||late&&unoffered.length)return Infinity;
  const omit=late?null:unoffered.length?unoffered[0]:T.reduce((p,i)=>p===null||cost[i]>cost[p]?i:p,null);
  return [...D,...T.filter(i=>i!==omit)].reduce((s,i)=>s+cost[i],0);
}
function audit(mesh){
  const tetra=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],octa=[];
  for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)octa.push([i,j,k]);
  // Independent oracle: generate span of the present boundary columns,
  // cardinality gives rank. Dimension = dim cycles - rank, without
  // a face-count formula or penultimate-arrival criterion.
  function dimProfile(M,v,a,times){
    const cycleDim=M.edges.length-new Set(M.faces.flat()).size+1;
    return times.map(t=>{
      const span=new Set([0]);
      M.masks.forEach((col,i)=>{if(v[i]<=t)for(const x of [...span])span.add(x^col)});
      return cycleDim-Math.log2(span.size);
    }).join(",");
  }
  function model(faces,L,U,a,offered,cost,skeleton=false){
    const M=mesh(faces),n=faces.length;
    const cells=[...faces,...M.edges.map(s=>s.split(",").map(Number)),...Array.from(new Set(faces.flat())).map(i=>[i])];
    const low=[...L,...cells.slice(n).map(()=>a)],high=[...U,...cells.slice(n).map(()=>a)];
    if(skeleton){const e=n;low[e]=a-1;for(let i=n+M.edges.length;i<cells.length;i++)if(cells[e].includes(cells[i][0]))low[i]=a-1;}
    const le=(i,j)=>cells[i].every(x=>cells[j].includes(x));
    const A=[],vars=cells.flatMap((_,i)=>low[i]!==high[i]?[i]:[]);
    function gen(v,j){
      if(j===vars.length){if(cells.every((_,i)=>cells.every((_,q)=>!le(i,q)||v[i]<=v[q])))A.push(v.slice());return}
      const q=vars[j];for(let x=low[q];x<=high[q];x++){v[q]=x;gen(v,j+1)}
    }
    gen(low.slice(),0);
    const times=Array.from(new Set([a,...A.flatMap(v=>v.slice(0,n).filter(x=>x>=a))])).sort((x,y)=>x-y);
    return {M,n,cells,low,high,le,A,times,a,offered,cost};
  }
  function check(name,m){
    const {M,n,cells,low,high,le,A,times,a,offered,cost}=m;
    const profiles=A.map(v=>dimProfile(M,v,a,times)),opt=A.map(()=>Infinity);
    let comparisons=0,certified=0;
    const originalL=cells.slice(0,n).map((_,i)=>Math.max(...low.filter((_,q)=>le(q,i))));
    const originalU=cells.slice(0,n).map((_,i)=>Math.min(...high.filter((_,q)=>le(i,q))));
    const faceOffered=offered.filter(q=>q<n);
    for(let mask=0;mask<(1<<offered.length);mask++){
      const reads=offered.filter((_,i)=>mask>>i&1),key=v=>reads.map(q=>v[q]).join(",");
      const G=new Map();
      A.forEach((v,i)=>{const k=key(v);if(!G.has(k))G.set(k,profiles[i]);else if(G.get(k)!==profiles[i])G.set(k,null)});
      const c=reads.reduce((s,q)=>s+cost[q],0);
      A.forEach((v,i)=>{
        const l=low.slice(),u=high.slice();reads.forEach(q=>l[q]=u[q]=v[q]);
        const L=cells.slice(0,n).map((_,p)=>Math.max(...l.filter((_,q)=>le(q,p))));
        const U=cells.slice(0,n).map((_,p)=>Math.min(...u.filter((_,q)=>le(p,q))));
        const ok=criterion(L,U,v.slice(0,n),a),expected=G.get(key(v))===profiles[i];
        if(ok!==expected)throw Error("criterion/oracle mismatch "+name+" "+v+" "+reads);
        comparisons++;if(expected){certified++;opt[i]=Math.min(opt[i],c)}
      });
    }
    const hist={};
    A.forEach((v,i)=>{
      const f=v.slice(0,n),result=optimize(originalL,originalU,f,a,faceOffered,cost),fast=fastOpt(originalL,originalU,f,a,faceOffered,cost);
      if(result.minimum!==opt[i]||fast!==opt[i])throw Error("minimum/oracle mismatch "+name+" "+v);
      const k=Number.isFinite(opt[i])?String(opt[i]):"impossible";hist[k]=(hist[k]??0)+1;
    });
    return {name,faces:n,realizations:A.length,offered:offered.length,comparisons,certified,hist};
  }
  const L=[0,2,3,3],U=[2,2,5,5],w=[1,1,2,7],f1=[1,2,3,3],f2=[1,2,4,3],all=[0,1,2,3];
  const required=[optimize(L,U,f1,0,all,w),optimize(L,U,f2,0,all,w),optimize(L,U,f2,0,[0,1,2],w)];
  if(required[0].minimum!==3||required[1].minimum!==8||required[2].minimum!==Infinity)throw Error("mandatory tetra tests");
  const mix=model(tetra,[0,0,1,1],[1,1,2,2],0,[0,1,2,3,4,10,11],Array(14).fill(2),true);
  const cases=[
    check("tetra requested intervals",model(tetra,L,U,0,all,w)),
    check("tetra restricted offered reads",model(tetra,L,U,0,[0,1,2],w)),
    check("tetra h=a and ties",model(tetra,[0,0,0,0],[1,1,1,1],1,all,[4,1,3,5])),
    check("tetra h=a with one actually late",model(tetra,[0,0,0,0],[0,0,0,2],0,all,w)),
    check("tetra h=a uncertain final two",model(tetra,[0,0,0,0],[0,0,2,2],0,all,w)),
    check("octa unequal costs and ties",model(octa,Array(8).fill(0),Array(8).fill(1),0,[0,1,2,3,4,5,6,7],[4,1,3,5,2,4,1,3])),
    check("tetra variable skeleton reads are redundant",mix)
  ];
  const M=mesh(tetra),corr=[[0,1,2,3],[1,0,2,3]],times=[0,1,2,3],lo=[0,0,2,3],hi=[1,1,2,3];
  if(dimProfile(M,corr[0],0,times)!==dimProfile(M,corr[1],0,times)||dimProfile(M,lo,0,times)===dimProfile(M,corr[0],0,times))throw Error("correlation witness");
  let rejected=false;try{optimize(lo,hi,corr[0],0,all,w,true)}catch(e){rejected=String(e).includes("interval-only")}
  if(!rejected)throw Error("correlation guard");
  return {required:{tie:required[0],forced:required[1],restricted:{h:required[2].h,minimum:"impossible"}},cases,totalComparisons:cases.reduce((s,c)=>s+c.comparisons,0),totalOptima:cases.reduce((s,c)=>s+c.realizations,0),correlated:{allowed:corr,coordinateMin:lo,trueCost:0,intervalHullCost:optimize(lo,hi,corr[0],0,all,w).minimum,rejected}};
}
module.exports={clamp,horizon,criterion,optimize,fastOpt,audit};
if(require.main===module)console.log(JSON.stringify(audit(mesh),null,2));
