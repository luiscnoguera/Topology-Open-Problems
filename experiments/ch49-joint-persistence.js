// Run: node experiments/ch49-joint-persistence.js
const {mesh,fills,dual}=require('./ch49-persistence-certificates.js');
function jointAudit(){
  const a=0,b=1;
  const tetra=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
  const octa=[];for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)octa.push([i,j,k]);
  function model(faces,extra=[],faceLow=0,faceHigh=2){
    const M=mesh(faces);
    const cells=[...M.faces.map((v,i)=>({v,kind:"face",i,lo:faceLow,hi:faceHigh})),...M.edges.map((s,i)=>({v:s.split(",").map(Number),kind:"edge",i,lo:0,hi:0})),...Array.from(new Set(faces.flat())).map(i=>({v:[i],kind:"vertex",i,lo:0,hi:0}))];
    for(const {kind,i,lo,hi} of extra)Object.assign(cells.find(c=>c.kind===kind&&c.i===i),{lo,hi});
    const le=(i,j)=>cells[i].v.every(x=>cells[j].v.includes(x));
    const vars=cells.flatMap((c,i)=>c.lo!==c.hi?[i]:[]);
    const l=cells.map(c=>c.lo),u=cells.map(c=>c.hi);
    const completions=[];
    function gen(v,k){if(k===vars.length){if(cells.every((_,i)=>cells.every((_,j)=>!le(i,j)||v[i]<=v[j])))completions.push(v.slice());return}
      const i=vars[k];for(let n=l[i];n<=u[i];n++){v[i]=n;gen(v,k+1)}}
    gen(l.slice(),0);
    return {M,cells,le,vars,l,u,completions}
  }
  const bit=(s,i)=>!!(s&(1<<i)), card=s=>{let n=0;while(s){s&=s-1;n++}return n};
  // Same include/exclude recurrence as PersistenceCertificates.Joint.dp,
  // memoized by the suffix index and the remaining obligation mask.
  function coverMin(obligations,coverage,weights){
    const masks=coverage.map(row=>row.reduce((m,x,i)=>x?m|(1n<<BigInt(i)):m,0n));
    const memo=new Map();
    function dp(i,R){
      if(i===weights.length)return R===0n?0:Infinity;
      if(R===0n)return 0;
      const key=i+":"+R;
      if(memo.has(key))return memo.get(key);
      const val=Math.min(dp(i+1,R),weights[i]+dp(i+1,R&~masks[i]));
      memo.set(key,val);return val;
    }
    return dp(0,(1n<<BigInt(obligations.length))-1n);
  }
  function data(m,zs){
    const {M}=m, Z=zs.map(i=>M.masks[i]), comb=Z.length===2?[Z[0],Z[1],Z[0]^Z[1]]:Z;
    const supp=M.edges.flatMap((_,i)=>Z.some(z=>bit(z,i))?[M.faces.length+i]:[]);
    const allF=comb.flatMap(z=>{
      const oracle=fills(M,z), calculated=dual(M,z);
      if(JSON.stringify(oracle)!==JSON.stringify(calculated))throw Error("dual vs boundary enumeration");
      return calculated;
    });
    return {supp,allF,comb}
  }
  // The oracle decides each completion by enumerating all 2-chain boundaries.
  function oracleGood(m,D,v){
    if(D.supp.some(i=>v[i]>a))return false;
    let possible=0;for(let i=0;i<m.M.faces.length;i++)if(v[i]<=b)possible|=1<<i;
    // Enumerate all supported 2-chains, independently of the dual supports.
    for(let s=possible;;s=(s-1)&possible){
      let z=0;for(let i=0;i<m.M.faces.length;i++)if(bit(s,i))z^=m.M.masks[i];
      if(D.comb.includes(z))return false;
      if(s===0)break;
    }
    return true
  }
  function envelope(m,v,R){
    const l=m.l.slice(),u=m.u.slice();m.vars.forEach((q,i)=>{if(bit(R,i))l[q]=u[q]=v[q]});
    return {L:m.cells.map((_,p)=>Math.max(...l.filter((_,q)=>m.le(q,p)))),U:m.cells.map((_,p)=>Math.min(...u.filter((_,q)=>m.le(p,q))))}
  }
  function extreme(m,D,v,R){
    const {L,U}=envelope(m,v,R);
    return D.supp.every(p=>U[p]<=a)&&D.allF.every(F=>m.M.faces.some((_,p)=>bit(F,p)&&L[p]>b))
  }
  function obligations(m,D,v,weights){
    if(m.correlated)throw Error('interval-only model: correlated completions require a different oracle');
    const {L,U}=envelope(m,v,0);
    const early=D.supp.filter(p=>U[p]>a).map(p=>({birth:p}));
    const late=D.allF.filter(F=>!m.M.faces.some((_,p)=>bit(F,p)&&L[p]>b)).map(F=>({fill:F}));
    const all=[...early,...late];
    const cov=m.vars.map(q=>all.map(o=>o.birth!==undefined?(m.le(o.birth,q)&&v[q]<=a):(v[q]>b&&m.M.faces.some((_,p)=>bit(o.fill,p)&&m.le(q,p)))));
    return {all,cov,minimum:coverMin(all,cov,weights),birth:early.length,late:late.length}
  }
  function check(name,m,zs,weights){
    const D=data(m,zs), A=m.completions, good=A.map(v=>oracleGood(m,D,v));
    const certs=A.map(v=>obligations(m,D,v,weights));
    const opt=A.map(()=>Infinity);let comparisons=0,classes=0,certified=0;
    for(let s=0;s<(1<<m.vars.length);s++){
      const key=v=>m.vars.filter((_,i)=>bit(s,i)).map(i=>v[i]).join(",");
      const groups=new Map();
      A.forEach((v,i)=>{let k=key(v);groups.set(k,(groups.get(k)??true)&&good[i])});classes+=groups.size;
      const cost=weights.reduce((t,w,i)=>t+(bit(s,i)?w:0),0);
      A.forEach((v,i)=>{
        const expected=groups.get(key(v)),actual=extreme(m,D,v,s);
        if(expected!==actual)throw Error("envelope mismatch "+name+" "+s);
        const {all,cov}=certs[i];
        const c=all.every((_,j)=>m.vars.some((_,i)=>bit(s,i)&&cov[i][j]));
        if(c!==expected)throw Error("cover mismatch "+name);
        comparisons++;if(expected){certified++;opt[i]=Math.min(opt[i],cost)}
      })
    }
    let hist={};A.forEach((v,i)=>{if(certs[i].minimum!==opt[i])throw Error("optimizer mismatch "+name);
      const k=Number.isFinite(opt[i])?String(opt[i]):"impossible";hist[k]=(hist[k]??0)+1});
    return {name,cycles:zs,faces:m.M.faces.length,variables:m.vars.length,weights,admissible:A.length,subsets:1<<m.vars.length,comparisons,classes,certified,actualIndependent:good.filter(Boolean).length,hist,fillMasks:D.allF}
  }
  // Required test: all faces late, exact unit-cost readings.
  const mt=model(tetra), v=mt.l.slice();for(let i=0;i<4;i++)v[i]=2;
  const w=[1,1,1,1], D=data(mt,[0,1]), d1=data(mt,[0]),d2=data(mt,[1]);
  const mins=[d1,d2,D].map(d=>obligations(mt,d,v,w).minimum);
  if(mins.join(",")!=="2,2,3"||!extreme(mt,d1,v,3)||!extreme(mt,d2,v,3)||extreme(mt,D,v,3)||!extreme(mt,D,v,7))throw Error("mandatory test");
  // Smaller exact mixed model: vary vertex 0 and its three incident edges and faces,
  // with some faces fixed late. This keeps the exhaustive product small.
  const m2=model(tetra,[{kind:"face",i:2,lo:2,hi:2},{kind:"face",i:3,lo:2,hi:2},{kind:"edge",i:0,lo:0,hi:2},{kind:"vertex",i:0,lo:0,hi:2},...mt.M.edges.flatMap((s,i)=>s.split(",").includes("0")&&i!==0?[{kind:"edge",i,lo:0,hi:2}]:[])]);
  // Vertex 1 lies outside the supports of boundary(F0), boundary(F1).
  // A late reading of it propagates to four cofaces, and can be optimal.
  const mo=model(octa);
  const mv=model(octa,[
    {kind:"face",i:0,lo:2,hi:2},{kind:"face",i:1,lo:2,hi:2},
    {kind:"face",i:2,lo:1,hi:1},{kind:"face",i:3,lo:1,hi:1},
    {kind:"vertex",i:1,lo:1,hi:2},
    ...mo.M.edges.flatMap((s,i)=>s.split(",").includes("1")?[{kind:"edge",i,lo:1,hi:2}]:[])
  ],1,2);
  const vw=mv.vars.map(q=>mv.cells[q].kind==="vertex"?1:5);
  const vLate=mv.u.slice();
  if(obligations(mv,data(mv,[0,1]),vLate,vw).minimum!==1)throw Error("late vertex");
  const cases=[
    check("tetra all intervals [0,2]",mt,[0,1],w),
    check("tetra unequal costs, edge and vertex readings",m2,[0,1],m2.vars.map((_,i)=>1+(i*7+3)%5)),
    check("octa face-only tied b, unequal costs",model(octa,[],1,2),[0,1],[4,1,3,5,2,4,1,3]),
    check("tetra repeated cycle, impossible",mt,[0,0],[4,1,3,5]),
    check("octa late vertex propagates to four faces",mv,[0,1],vw)
  ];
  const corr=[[2,2,2,1],[2,2,1,2]].map(f=>[...f,...mt.l.slice(4)]);
  if(!corr.every(v=>oracleGood(mt,D,v)))throw Error("correlated true");
  const cm=corr[0].map((_,i)=>Math.min(...corr.map(v=>v[i])));
  if(oracleGood(mt,D,cm))throw Error("correlated lower envelope unexpectedly good");
  const hull={...mt,l:cm,u:corr[0].map((_,i)=>Math.max(...corr.map(v=>v[i])))};
  const hv=obligations(hull,D,corr[0],w).minimum;
  if(hv!==1)throw Error("correlated hull cost");
  let rejected=false;try{obligations({...hull,correlated:true},D,corr[0],w)}catch(e){rejected=String(e).includes('interval-only model')}
  if(!rejected)throw Error('correlation guard failed');
  return {required:{individual1:mins[0],individual2:mins[1],joint:mins[2],read01Individual:true,read01Joint:false,read012Joint:true},cases,totalComparisons:cases.reduce((s,c)=>s+c.comparisons,0),totalCostComparisons:cases.reduce((s,c)=>s+c.admissible,0),correlated:{allowedFaceVectors:corr.map(v=>v.slice(0,4)),coordinateMin:cm.slice(0,4),trueCost:0,intervalHullCost:hv,intervalAlgorithmRejectsCorrelatedFamily:rejected,pointwiseMinimumAdmissibleInCorrelatedFamily:false}};
}
console.log(JSON.stringify(jointAudit(),null,2));
