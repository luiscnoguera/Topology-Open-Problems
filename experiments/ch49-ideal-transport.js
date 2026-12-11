function mono(e,k=1n){return new Map(k===0n?[]:[[e.join(","),k]])}
function plus(...ps){let m=new Map();for(const p of ps)for(const [e,k]of p){let v=(m.get(e)??0n)+k;if(v)m.set(e,v);else m.delete(e)}return m}
function scale(p,c){return new Map([...p].flatMap(([e,k])=>k*c?[[e,k*c]]:[]))}
function times(p,q){let m=new Map();for(const [a,k]of p)for(const[b,l]of q){const e=a.split(",").map((x,i)=>Number(x)+Number(b.split(",")[i])).join(",");let v=(m.get(e)??0n)+k*l;if(v)m.set(e,v);else m.delete(e)}return m}
function deriv(p,i){let m=new Map();for(const[e,k]of p){let a=e.split(",").map(Number);if(a[i]){let v=k*BigInt(a[i]);a[i]--;m.set(a.join(","),v)}}return m}
function monomials(n,d){let out=[];function gen(a,left){if(a.length===n){out.push(a);return}for(let j=0;j<=left;j++)gen([...a,j],left-j)}gen([],d);return out}
function frac(a,b=1n){if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let x=a<0n?-a:a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x]}
function qadd(a,b){return frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}
function qneg(a){return [-a[0],a[1]]}
function qmul(a,b){return frac(a[0]*b[0],a[1]*b[1])}
function qdiv(a,b){return frac(a[0]*b[1],a[1]*b[0])}
function solve(A,B,n){
 let M=A.map((a,i)=>[...a,B[i]].map(x=>frac(x))),r=0,piv=[];
 for(let j=0;j<n&&r<M.length;j++){let i=M.findIndex((v,k)=>k>=r&&v[j][0]);if(i<0)continue;[M[r],M[i]]=[M[i],M[r]];let d=M[r][j];M[r]=M[r].map(x=>qdiv(x,d));
 for(let k=0;k<M.length;k++)if(k!==r&&M[k][j][0]){let c=M[k][j];M[k]=M[k].map((x,i)=>qadd(x,qneg(qmul(c,M[r][i]))))}
 piv.push(j);r++}
 if(M.some(a=>a.slice(0,n).every(x=>!x[0])&&a[n][0]))return null;
 let x=Array.from({length:n},()=>frac(0n));piv.forEach((j,i)=>x[j]=M[i][n]);return {x,rank:r}
}
function transport(F,j,den,vdeg,adeg){
 // den * F_j + F_x Yx + F_y Yy = B*F
 const vb=monomials(4,vdeg),ab=monomials(4,adeg),spec=[];
 for(let i of [2,3])for(let e of vb)spec.push({kind:i===2?"Yx":"Yy",exp:e,col:times(mono(e),deriv(F,i))});
 for(let e of ab)spec.push({kind:"B",exp:e,col:scale(times(mono(e),F),-1n)});
 const rhs=scale(times(den,deriv(F,j)),-1n),keys=[...new Set([...rhs.keys(),...spec.flatMap(s=>[...s.col.keys()])])].sort(),A=keys.map(k=>spec.map(s=>s.col.get(k)??0n)),b=keys.map(k=>rhs.get(k)??0n);
 const res=solve(A,b,spec.length);if(!res)return {possible:false,unknowns:spec.length,equations:keys.length};
 // Exact residual verification independent of elimination: check every
 // coefficient directly, including zeros and all generated monomials.
 for(let i=0;i<A.length;i++){const v=A[i].reduce((a,c,k)=>qadd(a,qmul(frac(c),res.x[k])),frac(0n));if(qadd(v,frac(-b[i]))[0])throw Error("nonzero coefficient residual")}
 const coeff=res.x.flatMap((v,k)=>v[0]?[{kind:spec[k].kind,exp:spec[k].exp,coefficient:v.map(String).join("/")}]:[]);
 return {possible:true,unknowns:spec.length,equations:keys.length,rank:res.rank,coeff};
}
function audit(){
 const c=mono([1,0,0,0]),b=mono([0,1,0,0]),x=mono([0,0,1,0]),y=mono([0,0,0,1]),one=mono([0,0,0,0]);
 const x2=times(x,x),x3=times(x2,x),x4=times(x2,x2),z=plus(y,scale(times(b,x2),-1n));
 const F=plus(times(z,z),scale(times(c,x3),-1n),x4);
 const r1=transport(F,0,c,1,0),r2=transport(F,1,one,2,0);
 if(!r1.possible||!r2.possible)throw Error("cusp certificate not found");
 // F=x^4+c*x^2, at c=0 multiplicity changes; globally no smooth
 // logarithmic certificate near (c,x)=(0,0). Bounded-degree tests.
 const mult=plus(x4,times(c,x2)),fail=[];
 for(let k=0;k<=3;k++){let r=transport(mult,0,one,k,k);if(r.possible)throw Error("false multiplicity transport");fail.push(r)}
 // Evaluate closed-form certificates by direct scalar arithmetic on
 // a grid, without polynomial expansion or Gaussian elimination.
 let checks=0;
 for(let C=1n;C<=3n;C++)for(let B=-2n;B<=2n;B++)for(let X=-2n;X<=2n;X++)for(let Y=-2n;Y<=2n;Y++){
  let Z=Y-B*X*X,F=Z*Z-C*X**3n+X**4n,Fx=-4n*B*X*Z-3n*C*X*X+4n*X**3n,Fy=2n*Z;
  if(-C*X**3n+Fx*X+Fy*2n*Y!==4n*F||-2n*X*X*Z+Fy*X*X!==0n)throw Error("direct evaluation");checks+=2;
 }
 return {cuspC:r1,cuspB:r2,nonnecessaryMultiplicity:fail,directIdentityChecks:checks};
}
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
