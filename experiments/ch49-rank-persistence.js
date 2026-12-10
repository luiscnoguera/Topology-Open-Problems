// Run: node experiments/ch49-rank-persistence.js
const {mesh}=require('./ch49-persistence-certificates.js');
function kernelSignatures(M,Z){
  const n=M.faces.length,m=M.incident.length,k=Z.length, bit=(x,i)=>(x>>BigInt(i))&1n;
  if(!n||M.incident.some(e=>e.length!==2||e[0]===e[1]))throw Error("closed surface dual required");
  const adj=Array.from({length:n},()=>[]);
  M.incident.forEach(([u,v],e)=>{adj[u].push([v,e]);adj[v].push([u,e])});
  const parent=Array(n).fill(null), order=[0];parent[0]=[-1,-1];
  for(let i=0;i<order.length;i++){const u=order[i];for(const [v,e] of adj[u])if(parent[v]===null){parent[v]=[u,e];order.push(v)}}
  if(order.length!==n)throw Error("dual disconnected");
  const piv=new Map(), basis=[];
  for(let i=0;i<k;i++){
    const z=BigInt(Z[i]);if(z<0n||z>>BigInt(m))throw Error("chain out of range");
    const x=Array(n).fill(0n);for(const v of order.slice(1)){const [u,e]=parent[v];x[v]=x[u]^bit(z,e)}
    let fill=x.reduce((a,b,j)=>a|(b<<BigInt(j)),0n), residual=0n, alpha=1n<<BigInt(i);
    M.incident.forEach(([u,v],e)=>{residual|=(x[u]^x[v]^bit(z,e))<<BigInt(e)});
    while(residual){const p=residual.toString(2).length-1, prev=piv.get(p);if(!prev){piv.set(p,{residual,alpha,fill});break}residual^=prev.residual;alpha^=prev.alpha;fill^=prev.fill}
    if(!residual)basis.push({alpha,fill});
  }
  const rows=M.faces.map((_,i)=>basis.reduce((v,x,j)=>v|(bit(x.fill,i)<<BigInt(j+1)),1n));
  return {r:basis.length,basis,rows};
}
function rankState(){
  const piv=new Map();
  return {add(v){while(v){const p=v.toString(2).length-1;if(!piv.has(p)){piv.set(p,v);return true}v^=piv.get(p)}return false},get rank(){return piv.size}};
}
function optimize(m,Z,actual,weights){
  if(m.correlated)throw Error("interval-only model: correlated completions require a different oracle");
  const {M,cells,le,offered,l,u,a,b}=m;
  const L=cells.map((_,p)=>Math.max(...l.filter((_,q)=>le(q,p))));
  const U=cells.map((_,p)=>Math.min(...u.filter((_,q)=>le(p,q))));
  const support=M.edges.flatMap((_,i)=>Z.some(z=>(BigInt(z)>>BigInt(i))&1n)?[M.faces.length+i]:[]);
  if(support.some(p=>actual[p]>a))return {minimum:Infinity};
  if(support.some(p=>U[p]>a))throw Error("this optimizer requires guaranteed birth");
  const {r,rows}=kernelSignatures(M,Z);
  if(!r)return {minimum:0,reads:[],r};
  const S=rankState();M.faces.forEach((_,i)=>{if(L[i]>b)S.add(rows[i])});
  let minimum=0,reads=[];
  const candidates=offered.map((q,i)=>({q,i,c:weights[i]})).filter(x=>actual[x.q]>b).sort((x,y)=>x.c-y.c||x.i-y.i);
  for(const {q,i,c} of candidates){if(S.rank===r+1)break;
    const cofaces=M.faces.flatMap((_,p)=>le(q,p)?[p]:[]);
    if(!cofaces.length)throw Error("pure surface required");
    const row=rows[cofaces[0]];if(cofaces.some(p=>rows[p]!==row))throw Error("late cofaces have differing signatures: invalid birth/surface");
    if(S.add(row)){minimum+=c;reads.push(i)}
  }
  return {minimum:S.rank===r+1?minimum:Infinity,reads,r};
}
function audit(mesh){
  const tetra=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],octa=[];
  for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let k=4;k<6;k++)octa.push([i,j,k]);
  const torus=[],id=(i,j)=>((i+3)%3)*3+(j+3)%3;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)torus.push([id(i,j),id(i+1,j),id(i+1,j+1)],[id(i,j),id(i+1,j+1),id(i,j+1)]);
  const bit=(x,i)=>!!(x&(1<<i));
  function model(faces,lo=0,hi=2,edit=()=>{},select=c=>c.lo!==c.hi){
    const M=mesh(faces),cells=[...M.faces.map((v,i)=>({v,kind:"face",i,lo,hi})),...M.edges.map((s,i)=>({v:s.split(",").map(Number),kind:"edge",i,lo:0,hi:0})),...Array.from(new Set(faces.flat())).map(i=>({v:[i],kind:"vertex",i,lo:0,hi:0}))];
    cells.forEach(edit);const le=(i,j)=>cells[i].v.every(x=>cells[j].v.includes(x));
    const l=cells.map(c=>c.lo),u=cells.map(c=>c.hi),vars=cells.flatMap((c,i)=>c.lo!==c.hi?[i]:[]),offered=cells.flatMap((c,i)=>select(c)?[i]:[]);
    const A=[];function gen(v,i){if(i===vars.length){if(cells.every((_,p)=>cells.every((_,q)=>!le(p,q)||v[p]<=v[q])))A.push(v.slice());return}let p=vars[i];for(let x=l[p];x<=u[p];x++){v[p]=x;gen(v,i+1)}}gen(l.slice(),0);
    return {M,cells,le,offered,l,u,A,a:0,b:1};
  }
  // Independent oracle: enumerate nonzero coefficient vectors and all supported chains.
  function oracle(m,Z,v){
    for(let e=0;e<m.M.edges.length;e++)if(Z.some(z=>bit(z,e))&&v[m.M.faces.length+e]>m.a)return false;
    const bad=new Set();for(let alpha=1;alpha<(1<<Z.length);alpha++){let w=0;Z.forEach((z,j)=>{if(bit(alpha,j))w^=z});bad.add(w)}
    let p=0;m.M.faces.forEach((_,i)=>{if(v[i]<=m.b)p|=1<<i});
    for(let s=p;;s=(s-1)&p){let w=0;m.M.masks.forEach((z,i)=>{if(bit(s,i))w^=z});if(bad.has(w))return false;if(!s)break}
    return true;
  }
  function check(name,m,Z,w){
    const A=m.A,good=A.map(v=>oracle(m,Z,v)),opt=A.map(()=>Infinity),{r,rows}=kernelSignatures(m.M,Z);
    let comparisons=0,certified=0;
    const actual=m.A.map(v=>optimize(m,Z,v,w));
    for(let s=0;s<(1<<m.offered.length);s++){
      const key=v=>m.offered.filter((_,i)=>bit(s,i)).map(q=>v[q]).join(",");
      const G=new Map();A.forEach((v,i)=>G.set(key(v),(G.get(key(v))??true)&&good[i]));
      const c=w.reduce((acc,v,i)=>acc+(bit(s,i)?v:0),0);
      A.forEach((v,i)=>{
        const l=m.l.slice(),u=m.u.slice();m.offered.forEach((q,j)=>{if(bit(s,j))l[q]=u[q]=v[q]});
        const S=rankState();m.M.faces.forEach((_,p)=>{if(l.some((x,q)=>m.le(q,p)&&x>m.b))S.add(rows[p])});
        const birth=m.M.edges.every((_,e)=>!Z.some(z=>bit(z,e))||u.some((x,q)=>m.le(m.M.faces.length+e,q)&&x<=m.a));
        const ok=birth&&(r===0||S.rank===r+1),expected=G.get(key(v));
        if(ok!==expected)throw Error("rank/oracle mismatch "+name);comparisons++;
        if(expected){certified++;opt[i]=Math.min(opt[i],c)}
      });
    }
    const hist={};A.forEach((v,i)=>{if(actual[i].minimum!==opt[i])throw Error("greedy optimum mismatch "+name);let k=Number.isFinite(opt[i])?String(opt[i]):"impossible";hist[k]=(hist[k]??0)+1});
    return {name,k:Z.length,r,admissible:A.length,offered:m.offered.length,comparisons,certified,actualIndependent:good.filter(Boolean).length,hist};
  }
  const mt=model(tetra),unit=[1,1,1,1],allLate=mt.u.slice(),z=mt.M.masks;
  const minima=[[z[0]],[z[1]],[z[0],z[1]],[z[0],z[1],z[2]]].map(Z=>optimize(mt,Z,allLate,unit).minimum);
  if(minima.join(",")!=="2,2,3,4")throw Error("tetra minima");
  const mo=model(octa,1,2),zo=mo.M.masks;
  const pre=model(octa,1,2,c=>{if(c.kind==="face"&&c.i===0)c.lo=c.hi=2;if(c.kind==="face"&&c.i===7)c.lo=c.hi=1});
  const me=model(tetra,0,2,c=>{if(c.kind==="edge"&&c.v.join(",")==="0,3")c.hi=2;if(c.kind==="face"&&c.i===0)c.lo=c.hi=2;if(c.kind==="face"&&c.i===3)c.lo=c.hi=1});
  const mv=model(octa,1,2,c=>{if(c.kind==="vertex"&&c.i===1){c.lo=1;c.hi=2}if(c.kind==="edge"&&c.v.includes(1)){c.lo=1;c.hi=2}if(c.kind==="face"&&c.i<3)c.lo=c.hi=2;if(c.kind==="face"&&c.i===3)c.lo=c.hi=1},c=>c.lo!==c.hi&&c.kind!=="edge");
  const mm=model(torus,1,2,c=>{if(c.kind==="face"&&c.i>2)c.lo=c.hi=2});
  let zh=0,zv=0;for(let i=0;i<3;i++){zh|=1<<mm.M.em.get([id(i,0),id(i+1,0)].sort((a,b)=>a-b).join(","));zv|=1<<mm.M.em.get([id(0,i),id(0,i+1)].sort((a,b)=>a-b).join(","))}
  const cases=[
    check("tetra three cycles, all values 0,1,2",mt,[z[0],z[1],z[2]],unit),
    check("tetra repeated cycle",mt,[z[0],z[1],z[0]],[4,1,3,5]),
    check("octa four cycles, ties and unequal costs",mo,zo.slice(0,4),[4,1,3,5,2,4,1,3]),
    check("octa prior exclusions",pre,zo.slice(0,3),pre.offered.map((_,i)=>i+1)),
    check("tetra late edge, identical coface rows",me,[z[0]],me.offered.map(q=>me.cells[q].kind==="edge"?1:5)),
    check("octa late vertex, four identical rows",mv,zo.slice(0,3),mv.offered.map(q=>mv.cells[q].kind==="vertex"?1:5)),
    check("torus r=0",mm,[zh,zv],[2,3,4]),
    check("torus 0<r<k",mm,[zh,zv,mm.M.masks[0]],[2,3,4])
  ];
  if(cases[6].r!==0||cases[7].r!==1)throw Error("torus rank");
  const corr=[[2,2,2,1],[2,2,1,2]].map(v=>[...v,...mt.l.slice(4)]);
  const cm=corr[0].map((_,i)=>Math.min(...corr.map(v=>v[i])));
  if(!corr.every(v=>oracle(mt,[z[0],z[1]],v))||oracle(mt,[z[0],z[1]],cm))throw Error("correlation example");
  let rejected=false;try{optimize({...mt,correlated:true},[z[0],z[1]],corr[0],unit)}catch(e){rejected=String(e).includes("interval-only")}
  if(!rejected)throw Error("correlation guard");
  return {minima:{individual1:minima[0],individual2:minima[1],joint:minima[2],triple:minima[3]},cases,totalComparisons:cases.reduce((a,c)=>a+c.comparisons,0),totalOptima:cases.reduce((a,c)=>a+c.admissible,0),correlated:{trueCost:0,coordinateMin:cm.slice(0,4),rejected}};
}
module.exports={kernelSignatures,rankState,optimize,audit};
if(require.main===module)console.log(JSON.stringify(audit(mesh),null,2));
