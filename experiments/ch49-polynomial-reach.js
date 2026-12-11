// Run: node experiments/ch49-polynomial-reach.js
function F(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return [n/a,d/a]}
function add(a,b){return F(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return F(a[0]*b[0],a[1]*b[1])}
function div(a,b){return F(a[0]*b[1],a[1]*b[0])}
function abs(a){return a[0]<0n?neg(a):a}
function le(a,b){return a[0]*b[1]<=b[0]*a[1]}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function pow(a,j){return F(a[0]**BigInt(j),a[1]**BigInt(j))}
function fact(j){let x=1n;for(let i=2;i<=j;i++)x*=BigInt(i);return x}
function binom(a,j){let x=F(1);for(let i=0;i<j;i++)x=mul(x,div(sub(a,F(i)),F(i+1)));return x}
function coeffMul(a,b,j){let z=F(0);for(let i=0;i<=j;i++)z=add(z,mul(a[i]??F(0),b[j-i]??F(0)));return z}
function polyMul(a,b,N){return Array.from({length:N+1},(_,j)=>coeffMul(a,b,j))}
function majorant(B,K,N){const b=[F(0),B];for(let j=2;j<=N;j++){let s=F(0),v=b.slice();for(let ell=2;ell<=Math.min(j,K.length-1);ell++){v=polyMul(v,b,j);s=add(s,mul(K[ell],v[j]))}b.push(mul(B,s))}return b}
function audit(){
 const N=8;let chords=0,coefficients=0,identities=0,schur=0;const cases=[];
 for(const R of [1,2,3]){
  const mu=F(2*R),M=F(2),r=F(R,4),L=F(2*R);
  const bv=mul(div(F(5,4),pow(mu,2)),add(mul(F(4,3),L),F(1)));
  const bu=mul(F(4,3),add(F(1),mul(L,bv))),B=le(bv,bu)?bu:bv;
  const K=[F(0),F(0),F(3)],bounds=majorant(B,K,N);
  const params=[F(-2),F(-1),F(-1,2),F(0),F(1,2),F(1),F(2)];
  const points=params.map(t=>[mul(F(R),div(sub(F(1),pow(t,2)),add(F(1),pow(t,2)))),mul(F(R),div(mul(F(2),t),add(F(1),pow(t,2))))]);
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
   const p=points[i],q=points[j],d=p.map((v,k)=>sub(q[k],v)),d2=add(pow(d[0],2),pow(d[1],2));
   const chord=abs(div(add(mul(p[0],d[0]),mul(p[1],d[1])),F(R)));
   if(!eq(chord,div(d2,F(2*R)))||le(div(add(mu,F(1)),M),F(R)))throw Error("sharp reach");chords++;
  }
  for(const off of [F(-1,8),F(0),F(1,8)]){
   const r0=mul(F(R),add(F(1),off)),p=Array(N+1).fill(F(0)),q=Array(N+1).fill(F(0)),la=Array(N+1).fill(F(0)),dist=Array(N+1).fill(F(0));
   for(let j=0;2*j<=N;j++){let c=div(binom(F(-1,2),j),pow(r0,2*j));p[2*j]=mul(F(R),c);if(2*j+1<=N)q[2*j+1]=div(mul(F(R),c),r0);la[2*j]=mul(div(r0,F(2*R)),div(binom(F(1,2),j),pow(r0,2*j)));dist[2*j]=mul(F(-2*R),mul(r0,div(binom(F(1,2),j),pow(r0,2*j))))}
   la[0]=sub(la[0],F(1,2));dist[0]=add(dist[0],add(pow(r0,2),F(R*R)));dist[2]=add(dist[2],F(1));
   const factor=la.map((x,i)=>add(mul(F(2),x),i===0?F(1):F(0)));
   for(let j=0;j<=N;j++){
    if(!eq(add(coeffMul(p,p,j),coeffMul(q,q,j)),j===0?F(R*R):F(0)))throw Error("sphere series constraint");
    if(!eq(coeffMul(p,factor,j),j===0?r0:F(0))||!eq(coeffMul(q,factor,j),j===1?F(1):F(0)))throw Error("KKT series");identities+=3;
    if(j>0){
     for(const x of [p[j],q[j],la[j]]){if(!le(abs(x),bounds[j]))throw Error("coefficient bound");coefficients++}
     const bound=j===1?mul(F(2),r):j===2?mul(F(2),add(F(1),B)):mul(F(2*(j-1)**(j-1)),bounds[j-1]);
     if(!le(mul(abs(dist[j]),F(fact(j))),bound))throw Error("distance derivative");coefficients++;
    }
   }
  }
  for(const b of [F(3,4),F(1),F(5,4)])for(const aa of [mu,add(mu,F(1)),neg(mu)]){if(!le(mul(F(4,5),pow(mu,2)),div(pow(aa,2),b)))throw Error("Schur");schur++}
  cases.push({radius:R,reachLower:Number(mu[0])/Number(mu[1])/2,B:B.join("/"),order:N,majorantLastNumeratorDigits:String(bounds[N][0]).length});
 }
 return {cases,chordComparisons:chords,taylorBoundComparisons:coefficients,exactKKTIdentities:identities,scalarSchurComparisons:schur,negativeControl:"overstated singular-value margin would imply reach > actual radius"};
}
module.exports={audit,majorant};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
