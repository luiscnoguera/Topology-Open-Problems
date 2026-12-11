function kktAudit(){
  const absI=x=>x<0n?-x:x;
  function gcd(a,b){a=absI(a);b=absI(b);while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sq=a=>mul(a,a),abs=a=>Q(absI(a[0]),a[1]),sum=a=>a.reduce(add,Q(0)),pow=(a,k)=>{let p=Q(1);for(let i=0;i<k;i++)p=mul(p,a);return p};
  const matvec=(A,v)=>A.map(row=>sum(row.map((x,i)=>mul(x,v[i])))),norm2=v=>sum(v.map(sq)),id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Q(i===j?1:0)));
  const check=(v,m)=>{if(!v)throw Error(m)};
  function invert(A){let n=A.length,I=id(n),M=A.map((r,i)=>[...r,...I[i]]),det=Q(1);for(let j=0;j<n;j++){let p=j;while(p<n&&!M[p][j][0])p++;check(p<n,"singular direct elimination");if(p!==j){[M[p],M[j]]=[M[j],M[p]];det=neg(det)}let pivot=M[j][j];det=mul(det,pivot);M[j]=M[j].map(x=>div(x,pivot));for(let i=0;i<n;i++)if(i!==j){let f=M[i][j];M[i]=M[i].map((x,k)=>sub(x,mul(f,M[j][k])))}}return {det,inv:M.map(r=>r.slice(n))}}
  let matrices=0,detChecks=0,inverseIdentityEntries=0,vectorChecks=0,saddleResiduals=0;
  for(const [n,q] of [[2,1],[3,2],[3,3]])for(const sigma of [Q(1,2),Q(2)])for(const rot of [false,true]){
    const O=id(n);if(rot){O[0][0]=Q(3,5);O[0][1]=Q(-4,5);O[1][0]=Q(4,5);O[1][1]=Q(3,5)}
    const B=Array.from({length:q},(_,i)=>O[n-q+i].map(x=>mul(x,mul(Q(i+1),sigma))));
    const pmax=n===2?27:81;
    for(let code=0;code<pmax;code++){let A=id(n),s=code;for(let i=0;i<n;i++)for(let j=i;j<n;j++){let x=Q(s%3-1,16);s=Math.floor(s/3);A[i][j]=add(A[i][j],x);if(j!==i)A[j][i]=add(A[j][i],x)}
      const N=n+q,J=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i<n&&j<n?A[i][j]:i<n?B[j-n][i]:j<n?B[i-n][j]:Q(0)));
      const {det,inv}=invert(J),lower=mul(pow(Q(3,4),n-q),pow(sigma,2*q));
      check(le(lower,abs(det)),"determinant lower bound");detChecks++;
      for(let i=0;i<N;i++)for(let j=0;j<N;j++){check(eq(sum(J[i].map((x,k)=>mul(x,inv[k][j]))),Q(i===j?1:0)),"inverse identity");inverseIdentityEntries++}
      const L=add(add(Q(4,3),div(Q(16,3),sigma)),div(Q(10,3),sq(sigma)));
      const rhs=[...id(N),Array.from({length:N},(_,i)=>Q(i%2?-1:1)),Array.from({length:N},(_,i)=>Q(i-2))];
      for(const b of rhs){let y=matvec(inv,b);check(le(norm2(y),mul(sq(L),norm2(b))),"inverse bound");vectorChecks++;const jy=matvec(J,y);check(jy.every((x,i)=>eq(x,b[i])),"saddle residual");saddleResiduals++}
      matrices++;
    }
  }
  return {matrices,detChecks,inverseIdentityEntries,vectorChecks,saddleResiduals,dimensions:[[2,1],[3,2],[3,3]]};
}
if(require.main===module)console.log(JSON.stringify(kktAudit(),null,2));
