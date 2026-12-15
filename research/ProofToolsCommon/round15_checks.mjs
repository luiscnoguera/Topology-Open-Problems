// Finite cyclic analogues of the horizontal-edge amalgam (not a liminf test).
let seeds=0,profiles=0,graphs=0,distances=0,displacements=0;
const cap=4;
for(const N of [3,4,5]) for(const r of [1,2]) for(const mode of ["equilateral","cycle"]){
 const cd=(a,b)=>Math.min(Math.abs(a-b),N-Math.abs(a-b));
 const D=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>mode==="equilateral"?(i===j?0:r):Math.min(cap,r*cd(i,j))));
 const P=[]; for(let mask=1;mask<1<<N;mask++){const S=Array.from({length:N},(_,i)=>i).filter(i=>mask>>i&1);for(let code=0;code<cap**S.length;code++){let v=code;const u=S.map(()=>{let x=1+v%cap;v=Math.floor(v/cap);return x});if(!S.every((s,i)=>S.every((t,j)=>Math.abs(u[i]-u[j])<=D[s][t]&&D[s][t]<=u[i]+u[j])))continue;
 const f=D.map(row=>Math.min(cap,...S.map((s,i)=>u[i]+row[s])));if(!D.every((row,i)=>row.every((d,j)=>Math.abs(f[i]-f[j])<=d&&d<=f[i]+f[j])))throw Error("invalid profile");P.push({S,u,f});}}
 seeds++;profiles+=P.length;
 const Q=P.filter((_,i)=>i%Math.max(1,Math.floor(P.length/20))===0);
 for(const a of Q)for(const b of Q){
  const arr=[a,b],L=3*N,M=Array.from({length:L},(_,i)=>Array.from({length:L},(_,j)=>i===j?0:cap));
  const edge=(x,y,c)=>{M[x][y]=M[y][x]=Math.min(M[x][y],c)};
  for(let i=0;i<N;i++)for(let j=0;j<N;j++)edge(i,j,D[i][j]);
  const val=(o,j,x)=>arr[o].f[(x-j+N)%N];
  for(let o=0;o<2;o++)for(let j=0;j<N;j++){let p=N+o*N+j;for(let x=0;x<N;x++)edge(p,x,val(o,j,x));edge(p,N+o*N+(j+1)%N,r);}
  for(let k=0;k<L;k++)for(let i=0;i<L;i++)for(let j=0;j<L;j++)M[i][j]=Math.min(M[i][j],M[i][k]+M[k][j]);
  for(let i=0;i<L;i++)for(let j=0;j<L;j++){let want;
   if(i<N&&j<N)want=D[i][j];
   else if(i<N||j<N){let x=Math.min(i,j),y=Math.max(i,j)-N;want=val(Math.floor(y/N),y%N,x)}
   else if(i===j)want=0;
   else{let p=i-N,q=j-N,o=Math.floor(p/N),t=Math.floor(q/N),k=p%N,l=q%N;want=Math.min(cap,...D.map((_,x)=>val(o,k,x)+val(t,l,x)),...(o===t?[r*cd(k,l)]:[]))}
   if(M[i][j]!==want)throw Error("amalgam formula");distances++;
  }
  for(let i=0;i<L;i++){let next=Math.floor(i/N)*N+(i+1)%N;if(M[i][next]>r)throw Error("displacement");displacements++}
  graphs++;
 }
}
console.log({seeds,profiles,graphs,distances,displacements});
