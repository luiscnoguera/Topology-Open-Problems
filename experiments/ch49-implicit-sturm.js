function sturmAudit(){
const absI=x=>x<0n?-x:x;
function gcd(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a;}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const sg=a=>a[0]<0n?-1:a[0]>0n?1:0,cmp=(a,b)=>sg(sub(a,b)),eq=(a,b)=>cmp(a,b)===0,le=(a,b)=>cmp(a,b)<=0,sq=a=>mul(a,a),fmt=a=>a[1]===1n?String(a[0]):`${a[0]}/${a[1]}`,mid=(a,b)=>div(add(a,b),Q(2));
const assert=(v,m)=>{if(!v)throw Error(m);};
function trim(p){p=p.slice();while(p.length&&!sg(p.at(-1)))p.pop();return p;}
function evaluate(p,x){let v=Q(0);for(let i=p.length-1;i>=0;i--)v=add(mul(v,x),p[i]);return v;}
function deriv(p){return trim(p.slice(1).map((a,i)=>mul(a,Q(i+1))));}
function rem(p,q){if(!q.length)throw Error('zero polynomial');let r=trim(p);while(r.length>=q.length){const k=r.length-q.length,t=div(r.at(-1),q.at(-1));for(let i=0;i<q.length;i++)r[i+k]=sub(r[i+k],mul(t,q[i]));r=trim(r);}return r;}
function sturm(p){p=trim(p);assert(p.length>=2,'constant polynomial unsupported');const seq=[p,deriv(p)];while(seq.at(-1).length){const r=rem(seq.at(-2),seq.at(-1)).map(neg);if(!r.length)break;seq.push(r);}return seq;}
function variations(signs){const s=signs.filter(Boolean);let v=0;for(let i=1;i<s.length;i++)if(s[i]!==s[i-1])v++;return v;}
function infinitySign(p,side){return sg(p.at(-1))*(side<0&&(p.length-1)%2?-1:1);}
function sideSign(p,x,side){let d=p,k=0;while(d.length){const s=sg(evaluate(d,x));if(s)return s*(side<0&&k%2?-1:1);d=deriv(d);k++;}return 0;}
function totalRoots(seq){return variations(seq.map(p=>infinitySign(p,-1)))-variations(seq.map(p=>infinitySign(p,1)));}
function countClosed(seq,a,b){if(eq(a,b))return sg(evaluate(seq[0],a))===0?1:0;assert(le(a,b),'reversed interval');const open=variations(seq.map(p=>sideSign(p,a,1)))-variations(seq.map(p=>sideSign(p,b,-1)));return open+(sg(evaluate(seq[0],a))===0?1:0)+(sg(evaluate(seq[0],b))===0?1:0);}
function unionIntervals(list){const s=list.slice().sort((a,b)=>cmp(a[0],b[0])||cmp(a[1],b[1])),out=[];for(const [a,b] of s){if(!out.length||cmp(a,out.at(-1)[1])>0)out.push([a,b]);else if(cmp(b,out.at(-1)[1])>0)out.at(-1)[1]=b;}return out;}
const intervals=(P,d)=>P.map(p=>[sub(p,d),add(p,d)]);
function poly(f,g,c){return trim(Array.from({length:Math.max(f.length,g.length)},(_,i)=>add(f[i]??Q(0),mul(c,g[i]??Q(0)))));}
function compatible(f,g,c,P,d){const seq=sturm(poly(f,g,c)),I=intervals(P,d);return I.every(([a,b])=>countClosed(seq,a,b)>0)&&unionIntervals(I).reduce((s,[a,b])=>s+countClosed(seq,a,b),0)===totalRoots(seq);}
// Sufficient global validation: reject every complex multiple root, not only real ones.
function det(A){const n=A.length,M=A.map(r=>r.slice());let v=Q(1);for(let j=0;j<n;j++){let i=j;while(i<n&&!sg(M[i][j]))i++;if(i===n)return Q(0);if(i!==j){[M[i],M[j]]=[M[j],M[i]];v=neg(v);}const pivot=M[j][j];v=mul(v,pivot);for(let k=j+1;k<n;k++){const t=div(M[k][j],pivot);for(let l=j+1;l<n;l++)M[k][l]=sub(M[k][l],mul(t,M[j][l]));M[k][j]=Q(0);}}return v;}
function polyAdd(p,q){return trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(p[i]??Q(0),q[i]??Q(0))));}
function polyMul(p,q){if(!p.length||!q.length)return [];const r=Array.from({length:p.length+q.length-1},()=>Q(0));for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return trim(r);}
function sylvesterAt(f,g,c,d){const p=Array.from({length:d+1},(_,i)=>add(f[i]??Q(0),mul(c,g[i]??Q(0)))).reverse();const q=p.slice(0,-1).map((a,i)=>mul(a,Q(d-i)));const n=2*d-1;const M=Array.from({length:n},()=>Array.from({length:n},()=>Q(0)));for(let i=0;i<d-1;i++)for(let j=0;j<p.length;j++)M[i][i+j]=p[j];for(let i=0;i<d;i++)for(let j=0;j<q.length;j++)M[d-1+i][i+j]=q[j];return det(M);}
function resultantPoly(f,g,d){const n=2*d;let r=[];for(let i=0;i<n;i++){let basis=[Q(1)],den=Q(1);for(let j=0;j<n;j++)if(i!==j){basis=polyMul(basis,[Q(-j),Q(1)]);den=mul(den,Q(i-j));}const scale=div(sylvesterAt(f,g,Q(i),d),den);r=polyAdd(r,basis.map(x=>mul(x,scale)));}return r;}
function validate(f,g,L,U){if(!le(L,U))return {ok:false,reason:'invalid prior'};const d=Math.max(trim(f).length,trim(g).length)-1;if(d<1)return {ok:false,reason:'degree below one'};const a=c=>add(f[d]??Q(0),mul(c,g[d]??Q(0)));if(!sg(a(L))||sg(a(L))!==sg(a(U)))return {ok:false,reason:'leading coefficient can vanish'};const R=resultantPoly(f,g,d);if(!R.length||(R.length>1&&countClosed(sturm(R),L,U)>0))return {ok:false,reason:'resultant may vanish',resultant:R.map(fmt)};const count=totalRoots(sturm(poly(f,g,mid(L,U))));return {ok:count>0,reason:count?'certified':'empty real fiber',count,resultant:R.map(fmt)};}

function select(f,g,L,U,P,d){assert(P.length>0&&sg(d)>=0&&le(L,U),'invalid input');const points=[L,U];for(const [a,b] of intervals(P,d))for(const x of [a,b]){const v=evaluate(g,x);if(!sg(v))continue;const c=div(neg(evaluate(f,x)),v);if(le(L,c)&&le(c,U))points.push(c);}const knots=[...new Map(points.map(x=>[fmt(x),x])).values()].sort(cmp),pieces=[],cells=[];
 for(let i=0;i<knots.length;i++){const a=knots[i],ok=compatible(f,g,a,P,d);cells.push({a,b:a,c:a,ok});if(ok)pieces.push([a,a]);if(i+1<knots.length){const b=knots[i+1],c=mid(a,b),o=compatible(f,g,c,P,d);cells.push({a,b,c,ok:o});if(o){assert(ok&&compatible(f,g,b,P,d),'feasible set not closed: input contract violated');pieces.push([a,b]);}}}
 const feasible=unionIntervals(pieces);return {feasible,selected:feasible.length?feasible[0][0]:null,cells};
}
function quadRootCmp(x,c,root){if(root===1){if(sg(x)<0)return 1;return -cmp(sq(x),c);}if(sg(x)>0)return -1;return cmp(sq(x),c);}
function compareCritical(x,side){if(side===1){if(sg(x)<0)return -1;return cmp(sq(x),Q(1,3));}if(sg(x)>0)return 1;return -cmp(sq(x),Q(1,3));}
function cubicRootCmp(x,c,root){const f=sub(sub(mul(sq(x),x),x),c),left=compareCritical(x,-1),right=compareCritical(x,1);if(root===0)return left>=0?-1:-sg(f);if(root===2)return right<=0?1:-sg(f);return left<=0?1:right>=0?-1:sg(f);}
function oracle(kind,c,P,d){const roots=kind==='quadratic'?[-1,1]:[0,1,2],compare=(x,r)=>kind==='quadratic'?quadRootCmp(x,c,r):cubicRootCmp(x,c,r),I=intervals(P,d),contains=([a,b],r)=>compare(a,r)>=0&&compare(b,r)<=0;return I.every(i=>roots.some(r=>contains(i,r)))&&roots.every(r=>I.some(i=>contains(i,r)));}
let cases=0,cellChecks=0,rootCountChecks=0,empty=0,nonempty=0,components=0;const examples=[];
const families=[{kind:'quadratic',f:[Q(0),Q(0),Q(1)],g:[Q(-1)],L:Q(1,4),U:Q(1)},{kind:'cubic',f:[Q(0),Q(-1),Q(0),Q(1)],g:[Q(-1)],L:Q(-1,4),U:Q(1,4)}];
const grid=[Q(-3,2),Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1),Q(3,2)];
for(const fam of families){const {kind,f,g,L,U}=fam;for(let i=0;i<=16;i++){const c=add(L,mul(Q(i,16),sub(U,L))),seq=sturm(poly(f,g,c));assert(totalRoots(seq)===(kind==='quadratic'?2:3),'total roots');for(let a=0;a<grid.length;a++)for(let b=a;b<grid.length;b++){const roots=kind==='quadratic'?[-1,1]:[0,1,2],compare=(x,r)=>kind==='quadratic'?quadRootCmp(x,c,r):cubicRootCmp(x,c,r);const count=roots.filter(r=>compare(grid[a],r)>=0&&compare(grid[b],r)<=0).length;assert(countClosed(seq,grid[a],grid[b])===count,'independent root count');rootCountChecks++;}}
for(let mask=1;mask<1<<grid.length;mask++){const P=grid.filter((_,i)=>mask>>i&1);for(let j=0;j<=4;j++){const d=Q(j,8),sol=select(f,g,L,U,P,d);cases++;for(const cell of sol.cells){const samples=[cell.c];if(!eq(cell.a,cell.b))samples.push(mid(cell.a,cell.c),mid(cell.c,cell.b));for(const c of samples){assert(oracle(kind,c,P,d)===cell.ok,'independent cell oracle');assert(sol.feasible.some(([a,b])=>le(a,c)&&le(c,b))===cell.ok,'union membership');cellChecks++;}}
if(sol.selected===null)empty++;else{nonempty++;components+=sol.feasible.length;assert(oracle(kind,sol.selected,P,d),'selected root fiber incompatible');}
}}
const P=kind==='quadratic'?[Q(-1),Q(1)]:[Q(-1),Q(0),Q(1)],d=Q(1,10),sol=select(f,g,L,U,P,d);assert(sol.selected!==null,'example unexpectedly empty');examples.push({kind,P:P.map(fmt),delta:fmt(d),feasible:sol.feasible.map(i=>i.map(fmt)),selected:fmt(sol.selected)});}
const certs=families.map(({kind,f,g,L,U})=>({kind,...validate(f,g,L,U)}));assert(certs.every(x=>x.ok),'expected valid priors');assert(JSON.stringify(certs[0].resultant)==='["0","-4"]','quadratic resultant');assert(JSON.stringify(certs[1].resultant)==='["-4","0","27"]','cubic resultant');
const casesV=[['rank loss',[0,0,1],[-1],0,1,false],['leading loss',[-1],[0,0,1],0,1,false],['empty',[0,0,1],[1],1,2,false],['fixed simple root',[0,-1,1],[1,-1],2,3,true],['repeated complex factor',[0,1,0,2,0,1],[-1,0,-2,0,-1],0,1,false],['linear',[0,1],[-1],0,1,true],['nonzero leading variation',[-1,0,1],[0,0,1],0,1,true]];
const other=casesV.map(([name,f,g,L,U,ok])=>{const v=validate(f.map(x=>Q(x)),g.map(x=>Q(x)),Q(L),Q(U));assert(v.ok===ok,'prior validation '+name);return {name,...v};});
return {cases,cellChecks,rootCountChecks,empty,nonempty,components,examples,certs,other};
}
if(require.main===module)console.log(JSON.stringify(sturmAudit(),null,2));
