const maps=(n,m)=>Array.from({length:m**n},(_,i)=>Array.from({length:n},()=>{let v=i%m;i=Math.floor(i/m);return v}));
const orders=[];
const ar=n=>Array.from({length:n},(_,i)=>i);
for(let n=1;n<=3;n++)for(let mask=0;mask<2**(n*(n-1));mask++){
 let b=0;const R=ar(n).map(i=>ar(n).map(j=>i===j||!!(mask & (1<<b++))));
 if(R.every((row,i)=>row.every((a,j)=>!a||R[j].every((c,k)=>!c||row[k]))))orders.push({n,R,mask});
}
const mono=(X,Y,f)=>X.R.every((row,i)=>row.every((x,j)=>!x||Y.R[f[i]][f[j]]));
const homes=new Map(orders.map(Y=>[Y,new Map(orders.map(Z=>[Z,maps(Y.n,Z.n).filter(f=>mono(Y,Z,f))]))]));
let qs=0, split=0, pairs=0, iso=0, justRetract=0, qNonSplit=0, nonsplitPairs=0, nonsplitIso=0, noEvenSetDescent=0;
const examples={};
for(const Y of orders)for(const X of orders)for(const q of homes.get(Y).get(X)){
 if(new Set(q).size!==X.n)continue;
 qs++; const s=homes.get(X).get(Y).find(s=>s.every((y,x)=>q[y]===x));
 if(!s)qNonSplit++;else split++;
 for(const Z of orders){
  const down=homes.get(X).get(Z), up=homes.get(Y).get(Z);
  const pull=down.map(f=>q.map(x=>f[x]));
  const allConstant=up.every(f=>f.every((v,i)=>f.every((w,j)=>q[i]!==q[j]||v===w)));
  if(!s){
   nonsplitPairs++;
   if(pull.length===up.length)nonsplitIso++;
   if(allConstant&&pull.length!==up.length){noEvenSetDescent++;examples.nonquotient??={X,Y,Z,q,witness:up.find(f=>!pull.some(g=>g.join()===f.join()))};}
   continue;
  }
  pairs++;
  if(!down.every(f=>s.map(y=>f[q[y]]).join()===f.join()))throw Error("section failed");
  if(allConstant!==(pull.length===up.length))throw Error("iff failed");
  if(allConstant)iso++;else{
   justRetract++;examples.strict??={X,Y,Z,q,s,witness:up.find(f=>!pull.some(g=>g.join()===f.join()))};
  }
 }
}
console.log({spaces:orders.length,qs,split,qNonSplit,pairs,iso,justRetract,nonsplitPairs,nonsplitIso,noEvenSetDescent,examples});
