// Exact cusp contact and fiber map regressions.
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("denominator");if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return [n/a,d/a]}
function add(a,b){return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return Q(a[0]*b[0],a[1]*b[1])}
function div(a,b){return Q(a[0]*b[1],a[1]*b[0])}
function pow(a,j){return Q(a[0]**BigInt(j),a[1]**BigInt(j))}
function cmp(a,b){let z=a[0]*b[1]-b[0]*a[1];return z<0n?-1:z>0n?1:0}
function abs(a){return a[0]<0n?neg(a):a}
function fiber(a,b,y){
 if(y[0]<0n)return neg(fiber(a,b,neg(y)));if(cmp(y,Q(1))>=0)return y;
 if(a[0]===0n&&b[0]===0n)return y;
 if(cmp(y,a)<=0)return div(mul(b,y),a);
 return add(b,div(mul(sub(Q(1),b),sub(y,a)),sub(Q(1),a)));
}
function audit(){
 let identity=0,inverse=0,displacement=0,exponents=[];
 for(const n of [2,3,4,8,16,32,64,128,256]){
  const u=Q(1,n),s=div(mul(Q(2),u),add(Q(1),pow(u,2))),r=div(sub(Q(1),pow(u,2)),add(Q(1),pow(u,2))),x=pow(s,2);
  for(let m=1;m<=3;m++)for(let k=m+1;k<=4;k++){
   const a=mul(pow(s,2*m+1),r),b=mul(pow(s,2*k+1),r);
   if(cmp(pow(a,2),mul(pow(x,2*m+1),sub(Q(1),x)))||cmp(pow(b,2),mul(pow(x,2*k+1),sub(Q(1),x)))||cmp(div(b,a),pow(s,2*(k-m))))throw Error("cusp identities");identity+=3;
   for(const y of [neg(Q(2)),neg(Q(1)),neg(a),neg(div(a,Q(2))),Q(0),div(a,Q(2)),a,div(add(a,Q(1)),Q(2)),Q(1),Q(2)]){
    const z=fiber(a,b,y);if(cmp(fiber(b,a,z),y))throw Error("fiber inverse");inverse++;
    if(cmp(abs(sub(z,y)),abs(sub(b,a)))>0)throw Error("fiber displacement");displacement++;
   }
   if(m===1&&k===2)exponents.push({n,x:x.join("/"),gapRatio:div(b,a).join("/")});
  }
 }
 return {polynomialAndExponentIdentities:identity,fiberInverseChecks:inverse,displacementChecks:displacement,firstLastRatio:[exponents[0],exponents.at(-1)]};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
