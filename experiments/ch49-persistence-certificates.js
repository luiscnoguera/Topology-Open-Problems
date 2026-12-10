// Run: node experiments/ch49-persistence-certificates.js
  const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const xor=(a,b)=>a^b;
  function mesh(faces) {
    const edges=[], em=new Map(), masks=faces.map(f=>{
      let m=0;for(let i=0;i<3;i++){const a=f[i],b=f[(i+1)%3],k=[a,b].sort((x,y)=>x-y).join(",");
        if(!em.has(k)){em.set(k,edges.length);edges.push(k)}
        m|=1<<em.get(k)
      }return m
    });
    const incident=edges.map((_,e)=>masks.flatMap((m,i)=>(m>>e&1)?[i]:[]));
    if(incident.some(a=>a.length!==2))throw Error("not closed surface");
    return {faces,edges,em,masks,incident}
  }
  function fills(M,z){let r=[];for(let s=0;s<(1<<M.faces.length);s++){let m=0;M.masks.forEach((v,i)=>{if(s>>i&1)m^=v});if(m===z)r.push(s)}return r}
  function dual(M,z){const labels=Array(M.faces.length).fill(-1);labels[0]=0;let q=[0];for(let p=0;p<q.length;p++){const i=q[p];for(let e=0;e<M.incident.length;e++){const [a,b]=M.incident[e];if(a!==i&&b!==i)continue;const j=a===i?b:a,v=labels[i]^(z>>e&1);if(labels[j]<0){labels[j]=v;q.push(j)}else if(labels[j]!==v)return []}}
    if(labels.some(x=>x<0))throw Error("disconnected dual");let s=labels.reduce((m,x,i)=>m|(x<<i),0);return [s,((1<<labels.length)-1)^s].sort((a,b)=>a-b)}
function audit() {
  function check(name,faces,variableEdge,alphabet) {
    const M=mesh(faces), z=M.masks[0], e= M.incident.findIndex((v,i)=>(z>>i&1)!==0), nf=faces.length, nv=nf+(variableEdge?1:0), costs=Array.from({length:nv},(_,i)=>1+(i*7+3)%5), F=fills(M,z);
    if(JSON.stringify(F)!==JSON.stringify(dual(M,z)))throw Error("dual mismatch");
    const low=Array(nv).fill(alphabet[0]), high=Array(nv).fill(alphabet.at(-1));
    if(variableEdge){low[nf]=0;high[nf]=2}
    const A=[];function gen(v){if(v.length===nv){const x=variableEdge?v[nf]:0;if(variableEdge&&M.incident[e].some(i=>v[i]<x))return;const present=v.slice(0,nf).reduce((m,x,i)=>x<=1?m|(1<<i):m,0), good=x<=0&&!F.some(s=>(s&present)===s);A.push({v:v.slice(),good});return}for(let x=low[v.length];x<=high[v.length];x++)gen([...v,x])}gen([]);
    function key(v,s){return v.filter((_,i)=>s>>i&1).join(",")}
    function bounds(v,s){let l=low.slice(),u=high.slice();for(let i=0;i<nv;i++)if(s>>i&1)l[i]=u[i]=v[i];if(variableEdge){for(let i of M.incident[e]){l[i]=Math.max(l[i],l[nf]);u[nf]=Math.min(u[nf],u[i])}}return [l,u]}
    function extreme(v,s){const [l,u]=bounds(v,s), p=l.slice(0,nf).reduce((m,x,i)=>x<=1?m|(1<<i):m,0);return (!variableEdge||u[nf]<=0)&&!F.some(f=>(p&f)===f)}
    const minCost=Array(A.length).fill(Infinity);let comparisons=0,positive=0,groups=0;
    for(let s=0;s<(1<<nv);s++){const table=new Map();for(let {v,good} of A){const k=key(v,s);table.set(k,(table.get(k)??true)&&good)}groups+=table.size;let c=costs.reduce((sum,w,i)=>sum+((s>>i&1)?w:0),0);
      A.forEach(({v},i)=>{const b=table.get(key(v,s)),r=extreme(v,s);comparisons++;if(b!==r)throw Error("extrema "+name);if(b){positive++;minCost[i]=Math.min(minCost[i],c)}})}
    function formula(v) {
      const [l,u]=bounds(v,0);let birth=0;
      if(variableEdge&&u[nf]>0){birth=Infinity;for(let i of [nf,...M.incident[e]])if(v[i]<=0)birth=Math.min(birth,costs[i])}
      const need=F.filter(f=>!Array.from({length:nf},(_,i)=>i).some(i=>(f>>i&1)&&l[i]>1));
      let late=Infinity;
      const candidates=Array.from({length:nv},(_,i)=>i).filter(i=>v[i]>1);
      function hits(i,f){return i<nf?!!(f>>i&1):M.incident[e].some(j=>f>>j&1)}
      if(need.length===0)late=0;
      for(let i of candidates){if(need.every(f=>hits(i,f)))late=Math.min(late,costs[i]);for(let j of candidates){if(need.every(f=>hits(i,f)||hits(j,f)))late=Math.min(late,costs[i]+(i===j?0:costs[j]))}}
      return birth+late
    }
    A.forEach(({v},i)=>{if(formula(v)!==minCost[i])throw Error("cost "+name+" "+v)});
    let hist={};for(let c of minCost){let k=Number.isFinite(c)?String(c):"impossible";hist[k]=(hist[k]??0)+1}
    return {name,faces:nf,edges:M.edges.length,admissible:A.length,inspectionSubsets:1<<nv,observationClasses:groups,comparisons,positive,actualPersistent:A.filter(x=>x.good).length,optimalCostHistogram:hist,weights:costs,fills:F}
  }
  const tetra=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
  const octa=[];for(let a=0;a<2;a++)for(let b=2;b<4;b++)for(let c=4;c<6;c++)octa.push([a,b,c]);
  const torus=[];const id=(i,j)=>((i+3)%3)*3+(j+3)%3;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){torus.push([id(i,j),id(i+1,j),id(i+1,j+1)],[id(i,j),id(i+1,j+1),id(i,j+1)])}
  const T=mesh(torus);let zz=0;for(let i=0;i<3;i++)zz|=1<<T.em.get([id(i,0),id(i+1,0)].sort((a,b)=>a-b).join(","));
  // JS bit masks are limited to 32 bits: the 3x3 torus has 27 edges.
  if(fills(T,zz).length||dual(T,zz).length)throw Error("torus must have no filling");
  const corr=mesh(tetra), Z=corr.masks[0], FF=fills(corr,Z);
  const allowed=[[2,2,1,1],[2,1,2,1],[2,1,1,2]];
  const isGood=v=>!FF.some(f=>(v.reduce((s,x,i)=>x<=1?s|(1<<i):s,0)&f)===f);
  const coordinateMin=allowed[0].map((_,i)=>Math.min(...allowed.map(v=>v[i])));
  if(!allowed.every(isGood)||isGood(coordinateMin))throw Error("correlation");
  return {surface:[check("tetrahedron: 3 values, one uncertain edge",tetra,true,[0,1,2]),check("octahedron: 2 face values, fixed skeleton",octa,false,[1,2])],torus:{faces:T.faces.length,edges:T.edges.length,fillCount:0,dualParityObstruction:true},correlated:{allowed,coordinateMin,allPersistent:true,possibleUnionBounds:true}};
}
module.exports={mesh,fills,dual,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
