function radialAudit(){
const absI=x=>x<0n?-x:x;
function gcd(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a;}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const cmp=(a,b)=>{const d=a[0]*b[1]-b[0]*a[1];return d<0n?-1:d>0n?1:0;};
const eq=(a,b)=>cmp(a,b)===0,le=(a,b)=>cmp(a,b)<=0,sq=a=>mul(a,a),sum=a=>a.reduce(add,Q(0));
const dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),norm2=a=>dot(a,a),vsub=(a,b)=>a.map((x,i)=>sub(x,b[i])),vneg=a=>a.map(neg);
const fmt=a=>a[1]===1n?String(a[0]):`${a[0]}/${a[1]}`;
const key=p=>p.map(fmt).join(',');
const assert=(v,m)=>{if(!v)throw Error(m);};
function det(A){
 const n=A.length,M=A.map(r=>r.slice());let d=Q(1);
 for(let j=0;j<n;j++){let p=j;while(p<n&&!M[p][j][0])p++;if(p===n)return Q(0);if(p!==j){[M[p],M[j]]=[M[j],M[p]];d=neg(d);}
 const pivot=M[j][j];d=mul(d,pivot);for(let i=j+1;i<n;i++){const t=div(M[i][j],pivot);for(let k=j+1;k<n;k++)M[i][k]=sub(M[i][k],mul(t,M[j][k]));M[i][j]=Q(0);}}
 return d;
}
function* choose(n,k,start=0,p=[]){if(k===0){yield p;return;}for(let i=start;i<=n-k;i++)yield* choose(n,k-1,i+1,[...p,i]);}
function facetSupportSquared(points){
 if(!points.length)throw Error('empty cloud');const n=points[0].length;
 if(n<2||points.some(p=>p.length!==n||!eq(norm2(p),Q(1))))throw Error('expected rational unit points in common dimension >=2');
 const P=[...new Map(points.map(p=>[key(p),p])).values()],keys=new Set(P.map(key));
 if(P.some(p=>!keys.has(key(vneg(p)))))throw Error('cloud must be antipodal');
 let spanning=false;for(const I of choose(P.length,n)){if(det(I.map(i=>P[i]))[0]){spanning=true;break;}}
 if(!spanning)throw Error('cloud does not span');
 let best=null,facets=0,tuples=0;
 for(const I of choose(P.length,n)){
 tuples++;const p=P[I[0]],D=I.slice(1).map(i=>vsub(P[i],p));
 const v=Array.from({length:n},(_,j)=>mul(Q(j%2?-1:1),det(D.map(r=>r.filter((_,k)=>k!==j)))));
 const vv=norm2(v);if(!vv[0])continue;const b=dot(v,p);if(!b[0])continue;
 const w=b[0]>0n?v:vneg(v),h=b[0]>0n?b:neg(b);
 if(P.some(q=>!le(dot(w,q),h)))continue;
 const a2=div(sq(h),vv);if(best===null||le(a2,best))best=a2;facets++;
 }
 assert(best!==null&&cmp(best,Q(0))>0,'no supporting facet');return {a2:best,facets,tuples};
}
function compatible(a2,delta,R){if(cmp(R,Q(0))<=0||cmp(delta,Q(0))<0)return false;const lhs=sub(add(sq(R),Q(1)),sq(delta));return cmp(lhs,Q(0))<=0||le(sq(lhs),mul(Q(4),mul(sq(R),a2)));}
const rational=r=>({kind:'rational',value:fmt(r)});
const radical=(a2,D,sign)=>({kind:'radical',sqrt:fmt(a2),sign,sqrt2:fmt(D)});
function selectInterval(a2,delta,L,U){
 if(cmp(a2,Q(0))<=0||cmp(a2,Q(1))>0||cmp(delta,Q(0))<0||cmp(L,Q(0))<=0||cmp(U,L)<0)throw Error('invalid radius input');
 const D=sub(add(a2,sq(delta)),Q(1));if(cmp(D,Q(0))<0)return null;
 const lOK=compatible(a2,delta,L),uOK=compatible(a2,delta,U),lLeft=cmp(sq(L),a2)<0,uRight=cmp(sq(U),a2)>=0;
 if(!lOK&&(!lLeft||(!uOK&&!uRight)))return null;
 const left=lOK?rational(L):radical(a2,D,-1);
 const right=uOK?rational(U):radical(a2,D,1);
 return {left,right,selected:left};
}
function circlePoint(t){return [div(sub(Q(1),sq(t)),add(Q(1),sq(t))),div(mul(Q(2),t),add(Q(1),sq(t)))];}
const rot=p=>[neg(p[1]),p[0]];
function circleCloud(d){const out=[];for(let i=0;i<d;i++){let p=circlePoint(Q(i,d));for(let j=0;j<4;j++){out.push(p);p=rot(p);}}return out;}
function angularOracle(P){const upper=p=>p[1][0]>0n||(!p[1][0]&&p[0][0]>=0n);const cross=(p,q)=>sub(mul(p[0],q[1]),mul(p[1],q[0]));const s=P.slice().sort((p,q)=>upper(p)!==upper(q)?upper(p)?-1:1:-cmp(cross(p,q),Q(0)));let a2=Q(1);for(let i=0;i<s.length;i++){const z=div(add(Q(1),dot(s[i],s[(i+1)%s.length])),Q(2));if(le(z,a2))a2=z;}return a2;}
function axes(n){const P=[];for(let j=0;j<n;j++){const p=Array.from({length:n},(_,i)=>Q(i===j?1:0));P.push(p,vneg(p));}return P;}
function signedPermutations3(){const P=[];for(let j=0;j<3;j++)for(let s=0;s<8;s++)P.push(Array.from({length:3},(_,i)=>Q((s>>i&1?-1:1)*(i===j?1:2),3)));return P;}
function independentExists(a2,delta,L,U){if(cmp(sq(U),a2)<0)return compatible(a2,delta,U);if(cmp(sq(L),a2)>0)return compatible(a2,delta,L);return cmp(add(a2,sq(delta)),Q(1))>=0;}
let circleChecks=0,facetTuples=0,intervalChecks=0,empty=0,algebraicSelections=0,rationalSelections=0;const inputs=[];
for(let d=1;d<=16;d++){const P=circleCloud(d),x=facetSupportSquared(P),a=angularOracle(P);assert(eq(x.a2,a),'angular oracle disagreement');circleChecks++;facetTuples+=x.tuples;inputs.push(x.a2);}
const solid=[];for(let n=2;n<=5;n++){const x=facetSupportSquared(axes(n));assert(eq(x.a2,Q(1,n)),'cross polytope oracle');facetTuples+=x.tuples;solid.push({dimension:n,a2:fmt(x.a2),facets:x.facets});inputs.push(x.a2);}
const poly=facetSupportSquared(signedPermutations3());assert(eq(poly.a2,Q(4,9)),'signed permutation oracle');facetTuples+=poly.tuples;solid.push({dimension:3,a2:fmt(poly.a2),facets:poly.facets,cloud:'signed permutations of (1,2,2)/3'});inputs.push(poly.a2);
for(const a2 of inputs)for(let e=0;e<=15;e++)for(let l=1;l<=15;l++)for(let u=l;u<=15;u++){
 const delta=Q(e,10),L=Q(l,10),U=Q(u,10),sel=selectInterval(a2,delta,L,U),exist=independentExists(a2,delta,L,U);assert(!!sel===exist,'prior feasibility disagreement');intervalChecks++;
 if(!sel){empty++;continue;}if(sel.selected.kind==='rational'){assert(compatible(a2,delta,L),'selected L not compatible');rationalSelections++;}else{assert(!compatible(a2,delta,L)&&cmp(sq(L),a2)<0,'lower root not selected correctly');algebraicSelections++;}
}
const a2=facetSupportSquared(circleCloud(16)).a2,example=selectInterval(a2,Q(1,10),Q(9,10),Q(11,10));assert(eq(a2,Q(256,257)),'64-point oracle');assert(example.selected.kind==='radical','expected irrational endpoint');
const D=sub(add(a2,Q(1,100)),Q(1));assert(eq(D,Q(157,25700)),'discriminant');
return {circleChecks,facetTuples,intervalChecks,empty,rationalSelections,algebraicSelections,solid,example:{a2:fmt(a2),delta:'1/10',prior:['9/10','11/10'],interval:example}};
}
if(require.main===module)console.log(JSON.stringify(radialAudit(),null,2));
