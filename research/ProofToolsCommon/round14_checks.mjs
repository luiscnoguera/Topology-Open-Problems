// Finite regression of clipped Katetov extensions and displacement preservation.
let tables=0,extensions=0,checks=0,actions=0;
const ps=[[0,1,2],[0,2,1],[1,0,2],[2,1,0]];
for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=1;c<=4;c++){
 if(a>b+c||b>a+c||c>a+b)continue;
 const D=[[0,a,b],[a,0,c],[b,c,0]];tables++;
 for(let mask=1;mask<8;mask++){
  const S=[0,1,2].filter(i=>mask>>i&1);
  for(let m=0;m<5**S.length;m++){
   let q=m;const v=S.map(()=>{let x=q%5;q=Math.floor(q/5);return x});
   if(!S.every((i,k)=>S.every((j,l)=>Math.abs(v[k]-v[l])<=D[i][j]&&D[i][j]<=v[k]+v[l])))continue;
   const f=D.map(row=>Math.min(4,...S.map((i,k)=>v[k]+row[i])));
   if(S.some((i,k)=>f[i]!==v[k])||!D.every((row,i)=>row.every((d,j)=>Math.abs(f[i]-f[j])<=d&&d<=f[i]+f[j])))throw Error("Katetov");
   extensions++;
   for(const p of ps){if(!D.every((row,i)=>row.every((d,j)=>d===D[p[i]][p[j]])))continue;const delta=Math.max(...p.map((j,i)=>D[i][j]));if(Math.max(...p.map((j,i)=>Math.abs(f[i]-f[j])))>delta)throw Error("displacement");checks++}
  }
 }
 for(const p of ps){if(!D.every((row,i)=>row.every((d,j)=>d===D[p[i]][p[j]])))continue;const delta=Math.max(...p.map((j,i)=>D[i][j]));const actual=Math.max(...D.map(row=>Math.max(...p.map((j,i)=>Math.abs(row[i]-row[j])))));if(actual!==delta)throw Error("sharpness");actions++}
}
console.log({tables,extensions,checks,actions});
