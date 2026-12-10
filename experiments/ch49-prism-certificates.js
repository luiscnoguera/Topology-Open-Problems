// Run: node experiments/ch49-prism-certificates.js
function localOK(node,prev,p,b,first,last){
 const low=(n,r)=>r?n.actual:n.lo,high=(n,r)=>r?n.actual:n.hi;
 return (!b||node.offered)&&(!first||high(node,b)<0)&&(!last||low(node,b)>0)&&(!prev||high(prev,p)<low(node,b));
}
function stages(model,actual){
 if(model.correlated)throw Error("independent intervals only");
 if(!model.columns.length||model.columns.some(c=>c.length!==model.columns[0].length))throw Error("uniform prism layers required");
 if(actual.length!==model.columns.reduce((n,c)=>n+c.length,0))throw Error("wrong number of nodal values");
 const out=[];let j=0,total=0;
 for(const col of model.columns){if(col.length<2)throw Error("at least two layers");let prev=null;
  col.forEach((n,i)=>{const node={...n,actual:actual[j++]};if(![node.lo,node.hi,node.actual,node.cost].every(Number.isSafeInteger)||!(node.lo<=node.actual&&node.actual<=node.hi)||node.cost<=0)throw Error("invalid integer node");
   total+=node.cost;if(!Number.isSafeInteger(total))throw Error("cost sum outside exact integer range");
   const first=i===0,last=i===col.length-1;
   const old=prev;out.push({cost:node.cost,allowed:(p,b)=>localOK(node,old,p,b,first,last)});prev=node;
  });
 }return out;
}
function optimize(model,actual){
 const ss=stages(model,actual),n=ss.length,chosen=Array.from({length:n},()=>[null,null]);let tail=[0,0];
 for(let i=n-1;i>=0;i--){const s=ss[i],next=[Infinity,Infinity];for(let p=0;p<2;p++)for(let b=0;b<2;b++)if(s.allowed(p,b)){const c=b*s.cost+tail[b];if(c<next[p]){next[p]=c;chosen[i][p]=b}}tail=next}
 if(!Number.isFinite(tail[0]))return {cost:null,reads:[]};
 const reads=[];let p=0;for(let i=0;i<n;i++){const b=chosen[i][p];if(b===1)reads.push(i);p=b}return {cost:tail[0],reads};
}
function audit(){
 const nd=(lo,hi,cost=1,offered=lo!==hi)=>({lo,hi,cost,offered});
 const model=(...columns)=>({columns});
 const joint=model([nd(-4,-4),nd(-3,2,2),nd(-2,3,7),nd(4,4)]);
 const restricted=model([nd(-4,-4),nd(-3,2,2),nd(-2,3,7,false),nd(4,4)]);
 const either=model([nd(-4,-4),nd(-3,0,6),nd(-1,3,2),nd(4,4)]);
 const multi=model([nd(-2,-2),nd(-2,0,3),nd(0,2,5)],[nd(-2,-1,2),nd(-1,1,4),nd(2,2)],[nd(-2,-2),nd(0,0),nd(2,2)],[nd(-3,-3),nd(-1,0,7),nd(2,2)]);
 const crossing=model([nd(-1,-1),nd(1,1),nd(-1,-1),nd(1,1)]);
 const flat=model([nd(-2,-2),nd(-1,-1),nd(-1,-1),nd(1,1)]);
 function truth(m,v){let j=0;for(const col of m.columns){let a=v.slice(j,j+col.length);j+=col.length;if(!(a[0]<0&&a.at(-1)>0))return false;for(let k=1;k<a.length;k++)if(!(a[k-1]<a[k]))return false}return true}
 function check(name,m){
  const ns=m.columns.flat(), offered=ns.flatMap((x,i)=>x.offered?[i]:[]),A=[];
  function gen(v){if(v.length===ns.length){A.push(v);return}const n=ns[v.length];for(let x=n.lo;x<=n.hi;x++)gen([...v,x])}gen([]);
  const good=A.map(v=>truth(m,v)),opt=A.map(()=>Infinity),ss=A.map(v=>stages(m,v));let comparisons=0;
  for(let mask=0;mask<2**offered.length;mask++){
   const reads=offered.filter((_,i)=>mask&(1<<i)),set=new Set(reads),key=v=>reads.map(i=>v[i]).join(","),groups=new Map(),c=reads.reduce((s,i)=>s+ns[i].cost,0);
   A.forEach((v,i)=>groups.set(key(v),(groups.get(key(v))??true)&&good[i]));
   A.forEach((v,i)=>{const expected=groups.get(key(v));let p=0,ok=true;ss[i].forEach((s,j)=>{const b=Number(set.has(j));ok=ok&&s.allowed(p,b);p=b});if(ok!==expected)throw Error("criterion mismatch "+name);comparisons++;if(expected)opt[i]=Math.min(opt[i],c)});
  }
  const hist={};A.forEach((v,i)=>{const ans=optimize(m,v),expected=Number.isFinite(opt[i])?opt[i]:null;if(ans.cost!==expected)throw Error("cost mismatch "+name);if(ans.cost!==null){const set=new Set(ans.reads);let p=0,c=0;for(let j=0;j<ns.length;j++){const b=Number(set.has(j));if(!ss[i][j].allowed(p,b))throw Error("invalid reconstructed witness");c+=b*ns[j].cost;p=b}if(c!==ans.cost)throw Error("witness cost")}hist[String(expected)]=(hist[String(expected)]??0)+1});
  return {name,nodes:ns.length,offered:offered.length,completions:A.length,comparisons,validRealizations:good.filter(Boolean).length,hist};
 }
 const cases=[check("jointly necessary reads",joint),check("restricted offers",restricted),check("either read works",either),check("four columns tetrahedral base",multi),check("three crossings despite endpoint signs",crossing),check("unique zero but flat negative slab",flat)];
 const tests={both:optimize(joint,[-4,-1,1,4]),restricted:optimize(restricted,[-4,-1,1,4]),either:optimize(either,[-4,-2,1,4]),crossings:optimize(crossing,[-1,1,-1,1])};
 if(tests.both.cost!==9||tests.restricted.cost!==null||tests.either.cost!==2||tests.crossings.cost!==null)throw Error("mandatory tests");
 const cm=model([nd(-2,-2),nd(-1,1),nd(1,2)]),corr=[[-2,-1,1],[-2,1,2]];
 if(!corr.every(v=>truth(cm,v))||truth(cm,[-2,1,1]))throw Error("correlation example");
 let rejected=false;try{optimize({...cm,correlated:true},corr[0])}catch(e){rejected=String(e).includes("independent intervals")}
 if(!rejected)throw Error("correlation guard");
 return {cases,tests,totalComparisons:cases.reduce((s,c)=>s+c.comparisons,0),totalOptima:cases.reduce((s,c)=>s+c.completions,0),correlated:{allowed:corr,boxCounterexample:[-2,1,1],rejected}};
}
module.exports={optimize,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
