// Exact finite regression; finite products do not establish uncountable-support properness.
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const pkey=p=>p.join("");const index=new Map(perms.map((p,i)=>[pkey(p),i]));const mult=perms.map(p=>perms.map(q=>index.get(pkey(q.map(x=>p[x])))));const parity=perms.map(p=>(+(p[0]>p[1])+ +(p[0]>p[2])+ +(p[1]>p[2]))%2);
const tuples=[];for(let n=0;n<6**4;n++){let x=n;tuples.push(Array.from({length:4},()=>{let r=x%6;x=Math.floor(x/6);return r}))}
const sup=x=>x.reduce((m,a,i)=>m|(parity[a]<<i),0);const mask=tuples.map(sup);let products=0,graphs=0,inverses=0;
for(let i=0;i<tuples.length;i++){const a=tuples[i],ia=a.map(t=>mult[t].findIndex(v=>v===0));if(sup(ia)!==mask[i])throw Error("inverse");inverses++;for(let j=0;j<tuples.length;j++){const b=tuples[j],ab=a.map((v,k)=>mult[v][b[k]]);if(sup(ab)!==(mask[i]^mask[j])|| (sup(ab)&~(mask[i]|mask[j])))throw Error("support");products++}}
for(let m=0;m<15;m++){let selected=[0,1,2,3].filter(k=>(m>>k)&1),outside=[0,1,2,3].find(k=>!(m>>k&1));for(let n=0;n<6**selected.length;n++){let x=n;const v=selected.map(()=>{let r=x%6;x=Math.floor(x/6);return r});for(let h=0;h<6;h++){let a=[0,0,0,0];selected.forEach((k,j)=>a[k]=v[j]);a[outside]=h;if(!selected.every((k,j)=>a[k]===v[j])||a[outside]!==h)throw Error("graph");graphs++}}}
console.log({products,inverses,graphs,total:products+inverses+graphs});
