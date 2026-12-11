// Exact Bernstein bounds for robust ambient isotopy. Run with Node.
function choose(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
function fact(n){let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v}
function power(a,n){return BigInt(a)**BigInt(n)}
function bern1(lo,hi,e,j,n,D){
 // All rows share the positive scale D^n*n! per coordinate.
 let s=0n;for(let r=0;r<=Math.min(e,j);r++)s+=choose(e,r)*power(lo,e-r)*power(BigInt(hi)-BigInt(lo),r)*choose(j,r)*(fact(n)/choose(n,r));
 return s*power(D,n-e)
}
function makeTests(model){
 if(model.correlated)throw Error("independent coefficient intervals only");
 const {terms,degree:n,grid,coordinateScale:D,coefficientScale:C}=model;
 if(!Number.isSafeInteger(n)||n<1||n>8||![D,C].every(x=>Number.isSafeInteger(x)&&x>0)||grid.length<2||grid.some((x,i)=>!Number.isSafeInteger(x)||(i&&x<=grid[i-1])))throw Error("invalid model");
 let total=0;const seen=new Set();
 for(const t of terms){if(t.exp.length!==3||t.exp.some(e=>!Number.isSafeInteger(e)||e<0)||t.exp.reduce((a,b)=>a+b,0)>n||![t.lo,t.hi,t.actual,t.cost].every(Number.isSafeInteger)||t.lo>t.actual||t.actual>t.hi||t.cost<=0||typeof t.offered!=="boolean")throw Error("invalid coefficient");if(seen.has(t.exp.join(",")))throw Error("duplicate monomial");seen.add(t.exp.join(","));total+=t.cost;if(!Number.isSafeInteger(total))throw Error("cost overflow")}
 const mixed=model.mixed??[];
 if(mixed.some(v=>v.length!==4||!v.some(Boolean)||v.some(z=>!Number.isSafeInteger(z))))throw Error("invalid mixed direction");
 const dirs=model.directions??[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
 if(dirs.some(v=>v.length!==3||!v.some(Boolean)||v.some(z=>!Number.isSafeInteger(z))))throw Error("invalid direction");
 const box=[],boundary=[],intervals=grid.slice(1).map((x,i)=>[grid[i],x]),cache=new Map();
 function b(lo,hi,e,j){const key=[lo,hi,e,j].join(",");if(!cache.has(key))cache.set(key,bern1(lo,hi,e,j,n,D));return cache.get(key)}
 function row(B,J,v,sign,lambda=0){
  return terms.map(t=>{
   const mon=e=>e.reduce((p,a,k)=>p*b(B[k][0],B[k][1],a,J[k]),1n);
   if(v===null)return BigInt(sign)*mon(t.exp);
   let w=BigInt(lambda)*mon(t.exp);for(let k=0;k<3;k++)if(v[k]&&t.exp[k]){let e=t.exp.slice();e[k]--;w+=BigInt(v[k])*BigInt(t.exp[k])*mon(e)}return w;
  })
 }
 function alternative(B,v,sign,lambda=0){const rows=[];for(let i=0;i<=n;i++)for(let j=0;j<=n;j++)for(let k=0;k<=n;k++)rows.push(row(B,[i,j,k],v,sign,lambda));return rows}
 function test(B,bd){return {B,boundary:bd,alternatives:[alternative(B,null,1),alternative(B,null,-1),...(!bd?[...dirs.map(v=>alternative(B,v,1)),...mixed.map(w=>alternative(B,w.slice(1),1,w[0]))]:[])]}}
 for(const x of intervals)for(const y of intervals)for(const z of intervals)box.push(test([x,y,z],false));
 for(let k=0;k<3;k++)for(const h of [grid[0],grid.at(-1)])for(const x of intervals)for(const y of intervals){const B=[];let j=0;for(let l=0;l<3;l++)B.push(l===k?[h,h]:[x,y][j++]);boundary.push(test(B,true))}
 return {tests:[...boundary,...box],boundaryCount:boundary.length,boxCount:box.length,terms,scale:power(D,n)**3n*fact(n)**3n*BigInt(C),dirs}
}
function rowLower(row,terms,R){
 let s=0n;for(let i=0;i<row.length;i++){let t=terms[i];s+=row[i]*BigInt(R.has(i)?t.actual:row[i]>=0n?t.lo:t.hi)}return s
}
function passes(P,R){return P.tests.every(t=>t.alternatives.some(a=>a.every(row=>rowLower(row,P.terms,R)>0n)))}
function optimize(P){
 const items=P.terms.flatMap((t,i)=>t.offered?[i]:[]),R=new Set(),res={cost:null,reads:[],visited:0};
 // Exhaustive include/skip with two safe monotonicity/cost shortcuts.
 function go(i,c){res.visited++;if(res.cost!==null&&c>=res.cost)return;
  if(passes(P,R)){res.cost=c;res.reads=[...R];return}
  if(i===items.length)return;
  go(i+1,c);const q=items[i];R.add(q);go(i+1,c+P.terms[q].cost);R.delete(q);
 }
 go(0,0);return res;
}
function cornerPasses(P,R){
 // Independent oracle for the SAME finite Bernstein predicate: enumerate
 // all coefficient corners for each alternative, not the row-min formula.
 const ts=P.terms,vals=[];
 function rec(i,a){if(i===ts.length){vals.push(a);return}const t=ts[i];for(const x of R.has(i)?[t.actual]:t.lo===t.hi?[t.lo]:[t.lo,t.hi])rec(i+1,[...a,BigInt(x)])}rec(0,[]);
 return P.tests.every(t=>t.alternatives.some(alt=>vals.every(v=>alt.every(row=>row.reduce((s,w,j)=>s+w*v[j],0n)>0n))));
}
function audit(){
 const t=(exp,lo,hi=lo,actual=lo,cost=1,offered=lo!==hi)=>({exp,lo,hi,actual,cost,offered});
 const grid=[-4,-2,-1,1,2,4],base=[t([2,0,0],8),t([0,2,0],8),t([0,0,2],8)];
 const M=(extra)=>({degree:2,coordinateScale:2,coefficientScale:8,grid,terms:[...base,...extra]});
 const sphere=M([t([0,0,0],-12,-8,-10,3),t([1,0,0],-1,1,0,2),t([0,1,0],-1,1,1,4),t([1,1,0],-1,1,0,5)]);
 const ambiguity=M([t([0,0,0],-8,8,-8,4)]);
 const singular=M([t([0,0,0],-8,8,0,4)]);
 const restricted=M([t([0,0,0],-8,8,-8,4,false)]);
 const two=M([t([0,0,0],-16,0,-8,4),t([1,0,0],-24,24,0,7)]);
 const wide=M([t([0,0,0],-16,0,-8,4),t([1,0,0],-16,16,0,7),t([0,1,0],-8,8,0,2)]);
 const boundaryFail=M([t([0,0,0],-40,-40)]);
 const conservative=M([t([0,0,0],1)]);
 const refined={...conservative,grid:[-4,-2,-1,0,1,2,4]};
 const translated={degree:2,coordinateScale:4,coefficientScale:1,grid:[-12,-8,-4,-2,-1,1,2,4,6,8,12],terms:[t([2,0,0],1),t([0,2,0],1),t([0,0,2],1),t([0,0,0],-1),t([1,0,0],-2,0,0,5)]};
 const translatedMixed={...translated,mixed:[[-1,1,0,0]]};
 const cases=[];
 for(const [name,m] of [["perturbed spheres",sphere],["ambiguity resolved",ambiguity],["singular actual",singular],["restricted offer",restricted],["two required coefficients",two],["wide three coefficients",wide],["boundary intersection",boundaryFail],["conservative finite failure",conservative],["refinement rescues positive field",refined],["translated sphere pure directions",translated],["translated sphere mixed value-gradient",translatedMixed]]){
  const P=makeTests(m),items=P.terms.flatMap((t,i)=>t.offered?[i]:[]),res=optimize(P);let best=null,comparisons=0,valid=0;
  for(let mask=0;mask<2**items.length;mask++){const R=new Set(items.filter((_,i)=>mask&(1<<i)));const a=passes(P,R),b=cornerPasses(P,R);if(a!==b)throw Error("corner mismatch "+name);comparisons++;if(b){valid++;let c=[...R].reduce((s,i)=>s+P.terms[i].cost,0);if(best===null||c<best)best=c}}
  if(best!==res.cost||(best!==null&&!passes(P,new Set(res.reads))))throw Error("minimum mismatch "+name);
  const boundaryBefore=P.tests.slice(0,P.boundaryCount).every(t=>t.alternatives.some(a=>a.every(row=>rowLower(row,P.terms,new Set())>0n)));
  cases.push({name,boxes:P.boxCount,boundaryPatches:P.boundaryCount,offered:items.length,comparisons,valid,cost:res.cost,reads:res.reads,visited:res.visited,boundaryBefore});
 }
 if(cases[0].cost!==0||cases[1].cost!==4||!cases[1].boundaryBefore||cases[2].cost!==null||cases[3].cost!==null||cases[4].cost!==11||cases[6].cost!==null||cases[7].cost!==null||!cases[7].boundaryBefore||cases[8].cost!==0||cases[9].cost!==5||cases[10].cost!==0)throw Error("mandatory tests "+JSON.stringify(cases));
 // Independent point-evaluation identities at each tensor grid corner:
 // Bernstein corner rows equal actual signed polynomial/derivative values.
 const P=makeTests(sphere);let cornerIdentities=0;
 for(const test of P.tests)for(let a=0;a<test.alternatives.length;a++)for(let mask=0;mask<8;mask++){
  const j=[0,1,2].map(k=>mask&(1<<k)?2:0),idx=j[0]*9+j[1]*3+j[2],p=test.B.map((b,k)=>b[j[k]===0?0:1]);
  const mon=e=>e.reduce((v,n,k)=>v*power(p[k],n)*power(2,2-n),1n)*fact(2)**3n;
  const row=test.alternatives[a][idx];
  sphere.terms.forEach((t,i)=>{let w=0n;if(a<2)w=BigInt(a===0?1:-1)*mon(t.exp);else for(let k=0;k<3;k++)if(P.dirs[a-2][k]&&t.exp[k]){let e=t.exp.slice();e[k]--;w+=BigInt(P.dirs[a-2][k]*t.exp[k])*mon(e)}if(w!==row[i])throw Error("Bernstein corner identity");cornerIdentities++})
 }
 let rejected=false;try{makeTests({...sphere,correlated:true})}catch(e){rejected=String(e).includes("independent")}if(!rejected)throw Error("correlation guard");
 return {cases,comparisons:cases.reduce((s,c)=>s+c.comparisons,0),minimumComparisons:cases.length,cornerIdentities,correlatedRejected:rejected};
}
module.exports={makeTests,passes,optimize,cornerPasses,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
