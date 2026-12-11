// Exact bounded rational LP and point-sample Bernstein certificate.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function Q(n,d=1n){if([n,d].some(x=>typeof x==='number'&&!Number.isSafeInteger(x)))throw Error('use exact integer or rational strings');if(typeof n==="string"&&n.includes("/")){const v=n.split("/");if(v.length!==2)throw Error("rational");return Q(v[0],v[1])}n=BigInt(n);d=BigInt(d);if(!d)throw Error("division by zero");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}
function add(a,b){return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){return Q(a[0]*b[0],a[1]*b[1])}
function div(a,b){return Q(a[0]*b[1],a[1]*b[0])}
function cmp(a,b){const z=a[0]*b[1]-b[0]*a[1];return z<0n?-1:z>0n?1:0}
function fmt(a){return a[1]===1n?String(a[0]):a.join("/")}
function dot(a,b){return a.reduce((s,x,i)=>add(s,mul(x,b[i])),Q(0))}
function solve(A,b){const n=b.length,M=A.map((r,i)=>[...r,b[i]]);for(let j=0;j<n;j++){let p=M.findIndex((r,i)=>i>=j&&r[j][0]!==0n);if(p<0)return null;[M[p],M[j]]=[M[j],M[p]];const q=M[j][j];M[j]=M[j].map(x=>div(x,q));for(let i=0;i<n;i++)if(i!==j){const t=M[i][j];M[i]=M[i].map((x,k)=>sub(x,mul(t,M[j][k])))}}return M.map(r=>r[n])}
function combinations(n,k,fn){function go(i,a){if(a.length===k){fn(a);return}for(let j=i;j<=n-(k-a.length);j++)go(j+1,[...a,j])}go(0,[])}
function vertices(H,n){const V=new Map();combinations(H.length,n,S=>{const x=solve(S.map(i=>H[i].a),S.map(i=>H[i].b));if(x&&H.every(h=>cmp(dot(h.a,x),h.b)<=0))V.set(x.map(fmt).join(","),x)});return [...V.values()]}
function clip(poly,h){const out=[];for(let i=0;i<poly.length;i++){const p=poly[i],q=poly[(i+1)%poly.length],s=sub(h.b,dot(h.a,p)),t=sub(h.b,dot(h.a,q));if(s[0]>=0n)out.push(p);if((s[0]>=0n)!==(t[0]>=0n)){const z=div(s,sub(s,t));out.push(p.map((x,j)=>add(x,mul(z,sub(q[j],x)))))}}return out}
function evaluateMon(exp,p){return exp.reduce((s,e,i)=>{for(let j=0;j<e;j++)s=mul(s,p[i]);return s},Q(1))}
function setup(model,measurements,makeTests){
 if(model.correlated)throw Error("use explicit linear constraints, not opaque correlations");
 const P=makeTests(model),free=P.terms.flatMap((t,i)=>t.lo!==t.hi?[i]:[]),n=free.length;
 const unit=j=>free.map((_,i)=>Q(i===j?1:0));
 const box=[];for(let j=0;j<n;j++){let t=P.terms[free[j]];box.push({a:unit(j),b:Q(t.hi)},{a:unit(j).map(neg),b:Q(-t.lo)})}
 const groups=measurements.map(m=>{
 if(m.point.length!==3||!Number.isSafeInteger(m.cost)||m.cost<=0)throw Error("measurement");
 const p=m.point.map(x=>Q(x)),c=P.terms.map(t=>evaluateMon(t.exp,p));
 const center=mul(Q(m.value),Q(model.coefficientScale)),e=mul(Q(m.error),Q(model.coefficientScale));if(e[0]<0n)throw Error("negative error");
 const fixed=P.terms.reduce((s,t,i)=>free.includes(i)?s:add(s,mul(c[i],Q(t.lo))),Q(0));
 const a=free.map(i=>c[i]),b=sub(center,fixed);const actual=free.map(i=>Q(P.terms[i].actual));
 const H=[{a,b:add(b,e)},{a:a.map(neg),b:add(neg(b),e)}];if(H.some(h=>cmp(dot(h.a,actual),h.b)>0))throw Error("actual outside measurements");
 return {...m,H}
 });
 return {P,free,n,box,groups}
}
function fullVertices(S,V){return V.map(v=>S.P.terms.map((t,i)=>S.free.includes(i)?v[S.free.indexOf(i)]:Q(t.lo)))}
function scaled(v){let d=1n;for(const x of v)d=d*x[1]/gcd(d,x[1]);return {d,v:v.map(x=>x[0]*(d/x[1]))}}
function passes(S,V){if(!V.length)throw Error("empty data: inconsistent, not success");const cv=fullVertices(S,V).map(scaled);return S.P.tests.every(t=>t.alternatives.some(a=>a.every(row=>cv.every(c=>row.reduce((s,w,i)=>s+w*c.v[i],0n)>0n))))}
function minRow(S,V,row){const vv=fullVertices(S,V).map(v=>dot(row.map(x=>Q(x)),v));return vv.reduce((a,b)=>cmp(a,b)<=0?a:b)}
function optimize(S){if(!Number.isSafeInteger(S.groups.reduce((s,m)=>s+m.cost,0)))throw Error("cost overflow");let best=null,reads=[],comparisons=0;function go(i,H,R,c){if(i===S.groups.length){comparisons++;let V=vertices(H,S.n);if(!V.length)throw Error("inconsistent");if(passes(S,V)&&(best===null||c<best)){best=c;reads=R.slice()}return}go(i+1,H,R,c);const m=S.groups[i];go(i+1,[...H,...m.H],[...R,i],c+m.cost)}go(0,S.box,[],0);return {cost:best,reads,comparisons}}

function geometryAudit(){
 // At a transverse intersection of the two spheres centered at +/-e1,
 // x=(c-d)/4, y²+z²=(c+d)/2-1-x²; determinant Gram =64(y²+z²).
 // A verified rational bound is uniform over the whole parameter box.
 const lo=Q("3/2"),hi=Q("5/2"),xMax=div(sub(hi,lo),Q(4)),radial=sub(sub(lo,Q(1)),mul(xMax,xMax)),gram=mul(Q(64),radial);
 if(cmp(radial,Q("7/16"))!==0||cmp(gram,Q(28))!==0)throw Error("transverse sphere bound");
 // Exact oriented tetrahedral determinants for the four cells obtained by
 // starring the unit simplex at its barycenter; move only the center.
 const outer=[[0,0,0],[1,0,0],[0,1,0],[0,0,1]].map(p=>p.map(x=>Q(x)));
 function det(a,b,c){return add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))))}
 const center=[Q("1/4"),Q("1/4"),Q("1/4")];
 function ratios(h){return outer.map((_,i)=>{const face=outer.filter((_,j)=>j!==i),old=det(...face.map(p=>p.map((v,k)=>sub(v,center[k])))),next=[add(center[0],h),center[1],center[2]],now=det(...face.map(p=>p.map((v,k)=>sub(v,next[k]))));return div(now,old)})}
 const small=ratios(Q("1/16")),degenerate=ratios(Q("1/4")),L=mul(Q(12),Q("1/16"));
 if(small.some(x=>x[0]<=0n)||!degenerate.some(x=>x[0]===0n)||cmp(L,Q(1))>=0)throw Error("mesh displacement test");
 // Six axis points on unit sphere form a 1-net: every unit point has
 // some coordinate magnitude >=1/sqrt(3)>1/2. Extra sphere of radius
 // 1/32 centered 1+2r above north pole is disjoint and within 3r of it.
 const r=Q("1/32"),gap=r,cloudDist=mul(Q(3),r);
 if(cmp(cloudDist,Q(1))>=0||gap[0]<=0n)throw Error("hidden component");
 const scale=Q("5/4"),x=Q("9/16"),y=Q("27/64"),X=mul(scale,x);
 if(cmp(mul(mul(mul(scale,scale),scale),mul(y,y)),mul(mul(X,X),X))!==0||cmp(sub(X,x),Q("1/4"))>0)throw Error("cusp template identity");
 return {cusp:{scale:fmt(scale),mappedPoint:[fmt(X),fmt(y)],diameterBound:"1/4"},crossingSphere:{radialLower:fmt(radial),gramLower:fmt(gram),tangentAmbiguity:["3/4","1","5/4"]},mesh:{lipschitzUpper:fmt(L),determinantRatios:small.map(fmt),degenerateRatios:degenerate.map(fmt)},hiddenComponent:{radius:fmt(r),gap:fmt(gap),extraCloudDistanceBound:fmt(cloudDist)}}
}

function audit(makeTests){
 const t=(exp,lo,hi=lo,actual=lo,cost=1)=>({exp,lo,hi,actual,cost,offered:lo!==hi});
 const grid=[-12,-5,-3,-1,1,5,12],model=(a,b,actualA,actualB,mixed=[])=>({degree:2,coordinateScale:4,coefficientScale:1,grid,terms:[t([2,0,0],1),t([0,2,0],1),t([0,0,2],1),t([1,0,0],...a,actualA),t([0,0,0],...b,actualB)],mixed});
 const M=model([0,2],[-1,0],0,-1,[[-2,-1,0,0],[-2,1,0,0]]);
 const samples=[{point:["-1/2",0,0],value:"-3/4",error:0,cost:3},{point:[0,0,0],value:-1,error:"1/4",cost:5}];
 const S=setup(M,samples,makeTests);const lo=S.free.map(i=>Q(M.terms[i].lo)),hi=S.free.map(i=>Q(M.terms[i].hi));
 const initial=[[lo[0],lo[1]],[hi[0],lo[1]],[hi[0],hi[1]],[lo[0],hi[1]]];
 let best=null,table=[],rowChecks=0;
 for(let mask=0;mask<4;mask++){const picked=S.groups.filter((_,i)=>mask&(1<<i)),H=[...S.box,...picked.flatMap(m=>m.H)],V=vertices(H,S.n);let poly=initial;for(const h of picked.flatMap(m=>m.H))poly=clip(poly,h);
 const a=passes(S,V),b=passes(S,poly);if(a!==b)throw Error("independent polygon mismatch");
 for(const t of S.P.tests.filter((_,i)=>i%37===0))for(const alt of t.alternatives)for(const row of alt){if(cmp(minRow(S,V,row),minRow(S,poly,row))!==0)throw Error("row minimum mismatch");rowChecks++}
 const c=picked.reduce((s,m)=>s+m.cost,0);if(b&&(best===null||c<best))best=c;
 table.push({mask,vertices:V.map(v=>v.map(fmt)),pass:a,cost:c});
 }
 const corr=vertices([...S.box,...S.groups[0].H],2);
 const projected=corr[0].map((_,i)=>[corr.map(v=>v[i]).reduce((x,y)=>cmp(x,y)<=0?x:y),corr.map(v=>v[i]).reduce((x,y)=>cmp(x,y)>=0?x:y)]);
 if(JSON.stringify(projected.map(v=>v.map(fmt)))!==JSON.stringify([["0","2"],["-1","0"]]))throw Error("hull changed");
 const opt=optimize(S);
 if(!table[1].pass||table[0].pass||best!==3||opt.cost!==best)throw Error("correlation test "+JSON.stringify(table));
 const badM=model([-1,1],[-1,1],1,-1,[]);
 const bad=setup(badM,[{point:[1,0,0],value:1,error:0,cost:1}],makeTests),BV=vertices([...bad.box,...bad.groups[0].H],2);
 if(passes(bad,BV))throw Error("singular ambiguity");
 const u=setup(M,[{point:[0,0,0],value:-1,error:"1/10",cost:1},{point:[1,0,0],value:0,error:"1/10",cost:1}],makeTests);
 const UV=vertices([...u.box,...u.groups.flatMap(m=>m.H)],2);
 const widths=UV[0].map((_,i)=>sub(UV.map(v=>v[i]).reduce((x,y)=>cmp(x,y)>=0?x:y),UV.map(v=>v[i]).reduce((x,y)=>cmp(x,y)<=0?x:y)));
 if(cmp(widths[0],Q("2/5"))>0||cmp(widths[1],Q("1/5"))>0)throw Error("inverse bound");
 // Degenerate dimension, infeasible and full-rank 3-dimensional active sets.
 const H3=[0,1,2].flatMap(j=>[{a:[0,1,2].map(i=>Q(i===j?1:0)),b:Q(1)},{a:[0,1,2].map(i=>Q(i===j?-1:0)),b:Q(0)}]);
 const V3=vertices([...H3,{a:[Q(1),Q(1),Q(1)],b:Q(1)}],3);
 if(V3.length!==4||vertices([...H3,{a:[Q(1),Q(0),Q(0)],b:Q(-1)}],3).length!==0||vertices([],0).length!==1)throw Error("LP degeneracy");
 return {table,optimum:opt,rowChecks,rankDeficientAmbiguity:{vertices:BV.map(v=>v.map(fmt)),oneSphere:[1,-1],empty:[-1,1]},unisolvent:{vertices:UV.map(v=>v.map(fmt)),widths:widths.map(fmt)},independentHullFails:!table[0].pass,simplex3Vertices:V3.length,geometry:geometryAudit()};
}
module.exports={vertices,setup,passes,optimize,audit};
if(require.main===module)console.log(JSON.stringify(audit(require('./ch49-ambient-homotopy.js').makeTests),null,2));
