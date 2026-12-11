function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function R(a,b=1n){if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
function add(a,b){return R(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}
function div(a,b){return R(a[0]*b[1],a[1]*b[0])}
function lt(a,b){return a[0]*b[1]<b[0]*a[1]}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function str(a){return a[1]===1n?String(a[0]):a.join("/")}
function scales(h,delta,rho,gamma,C){
 const E=add(add(div(mul(R(36n),h),rho),div(mul(mul(R(7n),C),delta),h)),gamma),
 B=add(add(div(mul(R(36n),C),rho),div(mul(mul(R(7n),C),delta),mul(h,h))),gamma),
 g=add(add(div(mul(R(6n),mul(h,h)),rho),mul(mul(R(7n),C),delta)),gamma),
 J=add(g,mul(mul(R(2n),h),add(R(2n),E))),
 alpha=div(add(mul(R(9n),E),mul(mul(R(8n),B),J)),R(2n)),
 gr=div(g,rho),
 a=add(mul(add(E,mul(mul(mul(R(8n),B),add(R(3n),E)),g)),add(R(1n),gr)),gr);
 return {E,B,g,J,alpha,a,pass:lt(mul(R(12n),h),rho)&&lt(delta,h)&&lt(E,R(1n,4n))&&!lt(R(1n,2n),alpha)&&lt(add(g,delta),h)&&lt(a,R(1n,2n))};
}
function audit(){
 // For N=3 and m=5, c <= (4/3)^5, derivative L1 upper bound
 // (2*c*2^m)^3*(18*m)^j, j=1,2,3; use a common crude C.
 const c=R(4n**5n,3n**5n),base=mul(R(64n),c),C=R(10n**15n);let kernel=[];
 for(let j=1n;j<=3n;j++){const bound=mul(mul(mul(base,base),base),R(90n**j));if(!lt(bound,C))throw Error("kernel bound");kernel.push(str(bound))}
 const h=R(1n,10n**40n),delta=mul(mul(h,h),h),gamma=mul(h,h),good=scales(h,delta,R(1n),gamma,C),bad=scales(R(1n,10n),R(1n,100n),R(1n),R(1n,100n),C);
 if(!good.pass||bad.pass)throw Error("scale regression");
 // Independent polynomial Hessian/eigenvector check in an annulus,
 // for a circle of codimension two in R^3 and vertical offset b.
 let checks=0,roots=0;
 const dot=(v,w)=>v.reduce((s,x,i)=>add(s,mul(x,w[i])),R(0n));
 const matVec=(M,v)=>M.map(row=>dot(row,v));
 for(let rnum=9n;rnum<=11n;rnum++)for(let znum=-2n;znum<=2n;znum++){
  const r=R(rnum,10n),r2=mul(r,r),x=mul(r,R(3n,5n)),y=mul(r,R(4n,5n)),z=R(znum,10n),b=R(1n,10n);
  const H=[[add(mul(R(4n),add(r2,R(-1n))),mul(R(8n),mul(x,x))),mul(R(8n),mul(x,y)),R(0n)],
           [mul(R(8n),mul(x,y)),add(mul(R(4n),add(r2,R(-1n))),mul(R(8n),mul(y,y))),R(0n)],
           [R(0n),R(0n),R(2n)]];
  const rad=[R(3n,5n),R(4n,5n),R(0n)],tan=[R(-4n,5n),R(3n,5n),R(0n)],vert=[R(0n),R(0n),R(1n)];
  const lamR=add(mul(R(12n),r2),R(-4n)),lamT=add(mul(R(4n),r2),R(-4n));
  if(!lt(R(1n),lamR)||!lt(lamT,R(1n)))throw Error("spectral gap");
  for(const [v,l] of [[rad,lamR],[tan,lamT],[vert,R(2n)]])if(!matVec(H,v).every((w,i)=>eq(w,mul(l,v[i]))))throw Error("eigenvector identity");
  const Q=rad.map((ri,i)=>rad.map((rj,j)=>add(mul(ri,rj),mul(vert[i],vert[j]))));
  const grad=[mul(mul(R(4n),add(r2,R(-1n))),x),mul(mul(R(4n),add(r2,R(-1n))),y),mul(R(2n),add(z,neg(b)))];
  const root=matVec(Q,grad).every(v=>v[0]===0n);if(root!==(rnum===10n&&znum===1n))throw Error("ridge root");if(root)roots++;checks++;
 }
 // At r=0, z=b, the vertical projector kills the zero gradient; spurious
 // critical root excluded by the band. This is an exact negative control.
 const centerH=[[R(-4n),R(0n),R(0n)],[R(0n),R(-4n),R(0n)],[R(0n),R(0n),R(2n)]];
 const centerQ=[[R(0n),R(0n),R(0n)],[R(0n),R(0n),R(0n)],[R(0n),R(0n),R(1n)]];
 const centerGrad=[R(0n),R(0n),mul(R(2n),add(R(1n,10n),R(-1n,10n)))];
 const spuriousCenter=lt(centerH[0][0],R(1n))&&lt(centerH[1][1],R(1n))&&lt(R(1n),centerH[2][2])&&matVec(centerQ,centerGrad).every(v=>v[0]===0n)&&lt(R(1n,10n),R(1n));
 if(!spuriousCenter)throw Error("missing spurious center outside annulus");
 // Quantitative composition identity for C1 budgets, exact rationals.
 let composition=0;for(let i=0n;i<=9n;i++)for(let j=0n;j<=9n;j++){let a=R(i,10n),b=R(j,10n);if(!eq(add(R(1n),add(add(a,b),mul(a,b))),mul(add(R(1n),a),add(R(1n),b))))throw Error("composition");composition++}
 return {kernelBounds:kernel,commonC:str(C),scaleCertificate:{h:str(h),delta:str(delta),gamma:str(gamma),passes:good.pass,coarsePasses:bad.pass},circleSpectralChecks:checks,rootsOnTestGrid:roots,spuriousCenter,compositionChecks:composition};
}
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
