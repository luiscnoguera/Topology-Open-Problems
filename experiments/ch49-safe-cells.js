// Exact safe-cell graph for a nonconvex compatible polynomial family.
const lp=require('./ch49-sample-polytope.js');
function audit(lp){
 const row=(a,b,c)=>[BigInt(a),BigInt(b),BigInt(c)],base=[row(1,0,1),row(-1,0,1),row(0,1,1),row(0,-1,1)];
 const cells=[...[[1,0],[-1,0],[0,1],[0,-1]].map(([a,b])=>[...base,row(-a,-b,-1)]),[row(4,0,1),row(-4,0,1),row(0,4,1),row(0,-4,1)]];
 const A=(i,j)=>lp.vertices([...cells[i],...cells[j]],2).length>0;
 const n=cells.length,edge=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>A(i,j)));
 let oracleChecks=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){if(edge[i][j]!==lp.feasible([...cells[i],...cells[j]],2))throw Error("edge feasibility mismatch");oracleChecks++}
 const closure=edge.map(r=>r.slice());for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)closure[i][j]||=closure[i][k]&&closure[k][j];
 function reach(i,allowed){const seen=new Set([i]),q=[i];while(q.length){let v=q.pop();for(let j of allowed)if(edge[v][j]&&!seen.has(j)){seen.add(j);q.push(j)}}return seen}
 for(let i=0;i<n;i++)if(Array.from({length:n},(_,j)=>reach(i,Array.from({length:n},(_,k)=>k)).has(j)).some((b,j)=>b!==closure[i][j]))throw Error("graph oracle");
 const obs=[{name:"a+b",cost:2,rows:[row(-2,-2,-1),row(2,2,3)]},{name:"a-b",cost:7,rows:[row(-2,2,-1),row(2,-2,3)]},{name:"a",cost:10,rows:[row(1,0,1),row(-1,0,-1)]}];
 const full=Array.from({length:n},(_,i)=>i),component=reach(0,full),table=[];let best=null;
 for(let mask=0;mask<8;mask++){
  const R=obs.filter((_,i)=>mask&(1<<i)),H=R.flatMap(o=>o.rows),active=full.filter(i=>lp.vertices([...cells[i],...H],2).length);
  const expected=full.filter(i=>lp.feasible([...cells[i],...H],2));
  if(active.join()!==expected.join()||!active.includes(0))throw Error("active mismatch");
  oracleChecks+=n;
  const valid=active.every(i=>component.has(i)),expectedValid=expected.every(i=>closure[0][i]);if(valid!==expectedValid)throw Error("type certificate");
  const cost=R.reduce((s,o)=>s+o.cost,0);if(valid&&(best===null||cost<best))best=cost;
  table.push({reads:R.map(o=>o.name),active,cost,valid});
 }
 // Check maximal-bad complement obligations independently of the optimum.
 const bad=table.flatMap((t,i)=>t.valid?[]:[i]),maxbad=bad.filter(i=>!bad.some(j=>i!==j&&(i&j)===i)),clauses=maxbad.map(i=>7^i);
 for(let i=0;i<8;i++)if(table[i].valid!==clauses.every(c=>(c&i)!==0))throw Error("clause mismatch");
 const activeB=full.filter(i=>i!==4&&lp.feasible([...cells[i],row(0,1,0),row(0,-1,0)],2));
 if(activeB.join()!=="0,1"||reach(0,activeB).has(1)||!component.has(1)||best!==9||table[1].valid||table[2].valid||!table[3].valid)throw Error("mandatory graph tests");
 const restricted=table.filter(t=>!t.reads.includes("a-b")&&!t.reads.includes("a"));if(restricted.some(t=>t.valid))throw Error("restricted failure");
 return {edge,table,minimum:best,clauses:clauses.map(c=>obs.flatMap((o,i)=>c&(1<<i)?[o.name]:[])),LPComparisons:oracleChecks,graphComparisons:n*n,activeOnlyDisconnected:activeB,restrictedImpossible:true,componentCounts:{outer:2,inner:1}};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(lp),null,2));
