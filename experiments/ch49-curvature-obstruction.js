// Exact arithmetic checks for the bounded-output curvature obstruction.
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("denominator");if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return [n/a,d/a]}
function add(a,b){return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return Q(a[0]*b[0],a[1]*b[1])}
function div(a,b){return Q(a[0]*b[1],a[1]*b[0])}
function abs(a){return a[0]<0n?neg(a):a}
function le(a,b){return a[0]*b[1]<=b[0]*a[1]}
function power(a,n){return Q(a[0]**BigInt(n),a[1]**BigInt(n))}
function l1(a){return a.reduce((s,x)=>add(s,abs(x)),Q(0))}
function det(a,b){return sub(mul(a[0],b[1]),mul(a[1],b[0]))}
function audit(){
 let checked=0,maxRatio=Q(0);
 for(const k of [Q(0),Q(1,2),Q(1),Q(2),Q(10)])for(const t of [Q(-1,20),Q(-1,40),Q(0),Q(1,40),Q(1,20)])for(const d of [Q(-1,10),Q(-1,20),Q(0),Q(1,20),Q(1,10)])for(const z1 of [Q(-1,20),Q(0),Q(1,20)])for(const z2 of [Q(-1,20),Q(0),Q(1,20)]){
  const den=add(Q(1),power(t,2)),speed=add(Q(1),d),w=[mul(speed,div(sub(Q(1),power(t,2)),den)),mul(speed,div(mul(Q(2),t),den))],z=[z1,add(k,z2)];
  const e1=l1([sub(w[0],Q(1)),w[1]]),e2=l1([z1,z2]),e=le(e1,e2)?e2:e1;
  if(!le(e,Q(1,4)))continue;
  const kn=div(abs(det(w,z)),power(speed,3)),err=abs(sub(kn,k)),bound=mul(Q(20),mul(e,add(k,Q(1))));
  if(!le(err,bound))throw Error("curvature bound");
  if(bound[0]){const rr=div(err,bound);if(le(maxRatio,rr))maxRatio=rr}checked++;
 }
 let scalarChecks=0;
 for(const D of [Q(1),Q(4),Q(10)])for(const d of [div(D,Q(10)),div(D,Q(2)),D])for(const eps of [Q(1,1000000),div(Q(1),mul(Q(100),D))]){
  if(!le(eps,Q(1,4)))continue;
  // choose extreme allowed c0 d and c1 d, all exact rational.
  for(const x of [sub(Q(2),mul(Q(2),eps)),add(Q(2),mul(Q(2),eps))])for(const y of [sub(Q(1),mul(Q(2),eps)),add(Q(3),mul(Q(2),eps))]){
   const c0=div(x,d),c1=div(y,d);
   if(!le(div(Q(3,2),D),c0)||!le(div(Q(1,2),D),c1)||!le(div(c0,c1),Q(5)))throw Error("scale bounds");
   const C=mul(Q(80),mul(D,add(Q(6),mul(Q(3),D))));
   const factor=div(mul(Q(40),mul(add(div(Q(1),c0),div(Q(1),c1)),add(c0,Q(1)))),c1);
   if(!le(factor,C))throw Error("common center estimate");scalarChecks++;
  }
 }
 const D=Q(4),a=Q(1,8),eps=Q(1,1000000),osc=mul(Q(160),mul(D,mul(add(Q(6),mul(Q(3),D)),eps)));
 if(le(a,osc))throw Error("threshold");
 return {curvatureComparisons:checked,scaleComparisons:scalarChecks,largestErrorToBound:maxRatio.join("/"),example:{D:4,curvatureJump:a.join("/"),epsilon:eps.join("/"),upperOscillation:osc.join("/")},scope:"bounded-diameter smooth outputs; Euclidean subspace isometry and arclength C2 norm"};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
