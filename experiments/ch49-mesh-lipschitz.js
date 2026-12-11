// Object-only mesh certificate: exact rational edge-pair quadratic maximization and oracle.
function audit(){
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,sq=a=>mul(a,a),z=Q(0),one=Q(1),two=Q(2),max=(a,b)=>cmp(a,b)>=0?a:b,min=(a,b)=>cmp(a,b)<=0?a:b;
function sum(...v){return v.reduce(add,z)}
function in01(x){return cmp(x,z)>=0&&cmp(x,one)<=0}
function max1(a,b,c,l=z,r=one){let f=x=>sum(mul(a,sq(x)),mul(b,x),c),m=max(f(l),f(r));if(cmp(a,z)<0){let x=div(neg(b),mul(two,a));if(cmp(x,l)>=0&&cmp(x,r)<=0)m=max(m,f(x))}return m}
function value(q,s,t){let [A,B,C,D,E,F]=q;return sum(mul(A,sq(s)),mul(B,mul(s,t)),mul(C,sq(t)),mul(D,s),mul(E,t),F)}
function stationary(q){let [A,B,C,D,E,F]=q;let m=max(max1(C,E,F),max1(C,add(B,E),sum(A,D,F)));m=max(m,max1(A,D,F));m=max(m,max1(A,add(B,D),sum(C,E,F)));let det=sub(mul(Q(4),mul(A,C)),sq(B));if(cmp(det,z)!==0){let s=div(sub(mul(B,E),mul(two,mul(C,D))),det),t=div(sub(mul(B,D),mul(two,mul(A,E))),det);if(in01(s)&&in01(t))m=max(m,value(q,s,t))}return m}
function eliminate(q){let [A,B,C,D,E,F]=q;let m=max(max1(A,D,F),max1(A,add(B,D),sum(C,E,F)));if(cmp(C,z)>=0)return m;let a=div(neg(B),mul(two,C)),b=div(neg(E),mul(two,C)),l=z,r=one;if(cmp(a,z)===0){if(!in01(b))return m}else{let x=div(neg(b),a),y=div(sub(one,b),a);l=max(l,min(x,y));r=min(r,max(x,y));if(cmp(l,r)>0)return m}return max(m,max1(sum(A,mul(B,a),mul(C,sq(a))),sum(D,mul(B,b),mul(two,mul(C,mul(a,b))),mul(E,a)),sum(F,mul(C,sq(b)),mul(E,b)),l,r))}
let quadratics=0;function enumQ(v){if(v.length===6){if(cmp(stationary(v),eliminate(v))!==0)throw Error("quadratic oracle mismatch");quadratics++;return}for(let n=-1;n<=1;n++)enumQ([...v,Q(n)])}enumQ([]);
function diff(p,q){return p.map((x,i)=>sub(x,q[i]))}
function dot(p,q){return p.reduce((s,x,i)=>add(s,mul(x,q[i])),z)}
function rows(model,reads,oracle=false){const {points,edges,ell,nodes}=model,N=ell.length;for(let j=0;j<N;j++)for(let i=0;i<edges.length;i++)for(let k=i;k<edges.length;k++){let [a,b]=edges[i],[c,d]=edges[k],ids=[...new Set([a,b,c,d])],pp=diff(points[a],points[c]),ss=diff(points[b],points[a]),tt=diff(points[c],points[d]),L=sq(ell[j]),vals=new Map();
function test(){let x=sub(vals.get(a),vals.get(c)),y=sub(vals.get(b),vals.get(a)),w=sub(vals.get(c),vals.get(d));let coeff=[sub(sq(y),mul(L,dot(ss,ss))),mul(two,sub(mul(y,w),mul(L,dot(ss,tt)))),sub(sq(w),mul(L,dot(tt,tt))),mul(two,sub(mul(x,y),mul(L,dot(pp,ss)))),mul(two,sub(mul(x,w),mul(L,dot(pp,tt)))),sub(sq(x),mul(L,dot(pp,pp)))];return cmp((oracle?eliminate:stationary)(coeff),z)<=0}
function all(i){if(i===ids.length)return test();let v=ids[i],id=v*N+j,n=nodes[id],values=reads.has(id)?[n.f]:cmp(n.lo,n.hi)===0?[n.lo]:[n.lo,n.hi];for(const x of values){vals.set(v,x);if(!all(i+1))return false}return true}if(!all(0))return false}return true}
const points=[[z,z],[one,z],[z,Q(1,4)],[one,Q(1,4)]],edges=[[0,1],[2,3]],ell=[z,Q(1,2)],fixed=(f=z)=>({lo:f,hi:f,f,cost:1,offered:false}),unc=(cost,offered=true)=>({lo:Q(-1,10),hi:Q(1,10),f:z,cost,offered});
const model={points,edges,ell,nodes:Array.from({length:4},(_,i)=>[fixed(),unc(i+1)]).flat()};
const restricted={...model,nodes:model.nodes.map((n,i)=>({...n,offered:i===1}))};
const shifted={...model,nodes:Array.from({length:4},(_,i)=>[fixed(),fixed(Q(i<2?1:-1,10))]).flat()};
const small={...model,nodes:Array.from({length:4},(_,i)=>[fixed(),{lo:Q(-1,100),hi:Q(1,100),f:z,cost:i+1,offered:true}]).flat()};
function check(name,m){let ids=m.nodes.flatMap((n,i)=>n.offered?[i]:[]),best=null,reads=new Set(),visited=0;function dfs(i,c){visited++;if(best&&c>=best.cost)return;if(rows(m,reads)){best={cost:c,reads:[...reads]};return}if(i===ids.length)return;dfs(i+1,c);reads.add(ids[i]);dfs(i+1,c+m.nodes[ids[i]].cost);reads.delete(ids[i])}dfs(0,0);let expected=null,valid=0,comparisons=0;for(let mask=0;mask<2**ids.length;mask++){let R=new Set(ids.filter((_,j)=>mask&(1<<j))),v=rows(m,R,true);if(v!==rows(m,R))throw Error("certificate mismatch");comparisons++;if(v){valid++;let c=[...R].reduce((s,i)=>s+m.nodes[i].cost,0);expected=expected===null?c:Math.min(expected,c)}}if((best?.cost??null)!==expected)throw Error("cost mismatch");return {name,comparisons,valid,cost:expected,reads:best?.reads??[],visited}}
const cases=[check("parallel edges minimum",model),check("restricted readings",restricted),check("embedded but finite test fails",shifted),check("small uncertainty",small)];if(cases[0].cost!==3||cases[1].cost!==null||cases[2].cost!==null||cases[3].cost!==0)throw Error("expected tests");return {quadraticComparisons:quadratics,cases,certificateComparisons:cases.reduce((s,x)=>s+x.comparisons,0),scope:"exact finite object-only Lipschitz predicate, not all isotopy certificates"}}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
