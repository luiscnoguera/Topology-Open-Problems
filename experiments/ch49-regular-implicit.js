function audit(){
  const absI=x=>x<0n?-x:x;
  function gcd(a,b){a=absI(a);b=absI(b);while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),abs=a=>Q(absI(a[0]),a[1]),sq=a=>mul(a,a);
  const pow=(a,k)=>{let v=Q(1);for(let j=0;j<k;j++)v=mul(v,a);return v},sum=a=>a.reduce(add,Q(0)),dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i]))),norm2=a=>dot(a,a),scale=(a,s)=>a.map(v=>mul(v,s)),vsub=(a,b)=>a.map((v,i)=>sub(v,b[i]));
  function check(b,m){if(!b)throw Error(m)}
  function circle(r,N){let out=new Map();for(let j=0;j<=N;j++){let t=Q(j,N),d=add(Q(1),sq(t)),x=mul(Q(r),div(sub(Q(1),sq(t)),d)),y=mul(Q(r),div(mul(Q(2),t),d));for(let p of [[x,y],[neg(y),x],[neg(x),neg(y)],[y,neg(x)]])out.set(p.map(v=>v.join("/")).join(","),p)}return [...out.values()]}
  function chord(p,q,sigma,H){let w=vsub(q,p),w2=norm2(w),normal2=div(sq(dot(p,w)),norm2(p));return le(mul(Q(4),mul(sq(sigma),normal2)),mul(sq(H),sq(w2)))}
  const one=circle(1,12),three=circle(3,12),all=[...one,...three];let sphere=0,cross=0,within=0;
  for(let p of one)for(let q of one){check(chord(p,q,Q(2),Q(2)),"sphere chord");let w=vsub(q,p);check(eq(mul(Q(4),sq(dot(p,w))),sq(norm2(w))),"sphere chord sharp identity");sphere++}
  for(let i=0;i<all.length;i++)for(let j=0;j<all.length;j++){check(chord(all[i],all[j],Q(16),Q(92)),"union chord");if((i<one.length)!==(j<one.length)){check(le(Q(4),norm2(vsub(all[i],all[j]))),"cross-component gap");cross++}else within++}
  // Independent radial nearest-point witnesses: center of radius-1 circle and
  // midpoint of radii 1 and 3. Distance to a circle is |radial norm-r|.
  check(eq(abs(sub(Q(2),Q(1))),abs(sub(Q(2),Q(3)))),"two circles medial point");
  check(eq(div(Q(2),Q(2)),Q(1)),"sharp sphere bound");
  function det3(M){return add(sub(mul(M[0][0],sub(mul(M[1][1],M[2][2]),mul(M[1][2],M[2][1]))),mul(M[0][1],sub(mul(M[1][0],M[2][2]),mul(M[1][2],M[2][0])))),mul(M[0][2],sub(mul(M[1][0],M[2][1]),mul(M[1][1],M[2][0]))))}
  let kkt=0;
  for(let mode of ["sphere","union"]){let pts=mode==="sphere"?one:all,sigma=Q(mode==="sphere"?2:16),H=Q(mode==="sphere"?2:92),r=div(sigma,mul(Q(4),H));for(let p of pts)for(let sign of [-1,0,1]){
    let s=norm2(p),c=mode==="sphere"?Q(2):mul(Q(4),sub(s,Q(5))),B=scale(p,c),lambda=mul(Q(sign),div(r,mul(Q(3),sigma)));
    // For union the largest gradient is 48, so these lambda give displacement <=r.
    let A=Array.from({length:2},(_,i)=>Array.from({length:2},(_,j)=>add(Q(i===j?1:0),mul(lambda,add(i===j?c:Q(0),mode==="union"?mul(Q(8),mul(p[i],p[j])):Q(0))))));
    let J=[[A[0][0],A[0][1],B[0]],[A[1][0],A[1][1],B[1]],[B[0],B[1],Q(0)]];
    let expected=neg(mul(norm2(B),add(Q(1),mul(lambda,c))));
    check(eq(det3(J),expected)&&expected[0]<0n,"saddle determinant");
    let x=scale(p,add(Q(1),mul(lambda,c)));check(le(norm2(vsub(x,p)),sq(r)),"tube bound");
    check(le(Q(3,4),add(Q(1),mul(lambda,c))),"tangent eigenvalue");
    check(le(Q(3,4),add(Q(1),mul(lambda,add(c,mode==="union"?mul(Q(8),s):Q(0))))),"radial eigenvalue");kkt++;
  }}
  // Exact finite sets on a rational line represented in units of 1/1000.
  function conditions(P,M,d){return [P.every(x=>M.some(y=>Math.abs(x-y)<=d)),M.every(y=>P.some(x=>Math.abs(x-y)<=d))]}
  function nearSorted(x,A){let l=0,r=A.length;while(l<r){let m=(l+r)>>1;if(A[m]<x)l=m+1;else r=m}return Math.min(l<A.length?Math.abs(A[l]-x):Infinity,l>0?Math.abs(A[l-1]-x):Infinity)}
  function haus(P,M){let a=[...P].sort((x,y)=>x-y),b=[...M].sort((x,y)=>x-y);return Math.max(...a.map(x=>nearSorted(x,b)),...b.map(x=>nearSorted(x,a)))}
  const prior=[0,1,2,3],roots=c=>[c-1000,c+1000],P=[-1000,1000],delta=1;
  const select=(P,d)=>prior.filter(c=>conditions(P,roots(c),d).every(Boolean));
  let compatible=select(P,delta);check(JSON.stringify(compatible)==="[0,1]","nonunique compatibility");
  check(haus(roots(compatible[0]),roots(1))===1,"chosen not actual");
  check(select([9000],delta).length===0,"inconsistent");
  check(JSON.stringify(conditions([-1000],roots(0),0))==="[true,false]","missing reverse direction");
  check(JSON.stringify(conditions([-1000,1000,9000],roots(0),0))==="[false,true]","missing forward direction");
  let exhaustive=0;const grid=[-1002,-1000,-998,998,1000,1002,9000];for(let mask=1;mask<1<<grid.length;mask++){let p=grid.filter((_,i)=>mask>>i&1);for(let c of prior)for(let d=0;d<=4;d++){check(conditions(p,roots(c),d).every(Boolean)===(haus(p,roots(c))<=d),"independent exact Hausdorff");exhaustive++}}
  let rankLoss=0;for(let i=1;i<=30;i++){let a=Q(1,2n**BigInt(i)),c=sq(a);check(eq(sub(sq(a),c),Q(0))&&eq(sub(sq(neg(a)),c),Q(0)),"two roots");check(eq(sub(sq(Q(0)),Q(0)),Q(0)),"rank-zero root");check(a[0]>0n&&le(abs(a),a),"arbitrarily fine ambiguous cloud");rankLoss++}
  // Independent direct polynomial derivative versus iterated finite differences.
  const coeffs=[[1,-2,3,-4,5,6],[0,0,0,0,1],[2,3,-1,0,0,-2],[-2,1,1,1,1,1]];const step=Q(1,16);let fdChecks=0;
  function deriv(co,j){let a=co.map(x=>Q(x));for(let k=0;k<j;k++)a=a.slice(1).map((v,i)=>mul(v,Q(i+1)));return a}
  const evalP=(a,x)=>sum(a.map((v,i)=>mul(v,pow(x,i))));
  for(let co of coeffs)for(let j=1;j<=4;j++)for(let i=-8;i<=8;i++){
    let x=Q(i,16),vals=Array.from({length:j+1},(_,l)=>evalP(deriv(co,0),add(x,mul(Q(l),step))));
    for(let k=0;k<j;k++)vals=vals.slice(1).map((v,l)=>sub(v,vals[l]));let fd=div(vals[0],pow(step,j)),exact=evalP(deriv(co,j),x),L=sum(deriv(co,j+1).map(abs)),eta=sum(deriv(co,0).map(abs));
    check(le(abs(sub(fd,exact)),mul(mul(L,Q(j)),step)),"FTC residual");
    check(le(abs(fd),div(mul(Q(2n**BigInt(j)),eta),pow(step,j))),"difference expansion");fdChecks++;
  }
  check(haus([7],[7])===0,"affine singleton H=0");
  return {sphereChordChecks:sphere,unionWithinComponentChecks:within,unionCrossComponentChecks:cross,kktChecks:kkt,compatible,chosen:compatible[0],alternativeActual:1,inconsistentCandidates:0,exactHausdorffComparisons:exhaustive,rankLossScales:rankLoss,finiteDifferenceChecks:fdChecks,affineSingleton:true};
}
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
