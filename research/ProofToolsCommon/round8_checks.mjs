// Exact finite regression for leaf-hull recovery under trivalent tree contractions.
let contractions=0,trivalent=0,checks=0;
for(let n=2;n<=6;n++){
 let N=n**(n-2);
 for(let k=0;k<N;k++){
  let q=k,code=Array.from({length:n-2},()=>{let v=q%n;q=Math.floor(q/n);return v}),d=Array(n).fill(1),edges=[];
  code.forEach(v=>d[v]++);for(let v of code){let w=d.indexOf(1);edges.push([v,w]);d[v]--;d[w]--}edges.push(d.map((v,i)=>v===1?i:-1).filter(i=>i>=0));
  for(let mask=0;mask<2**(n-1);mask++){
   let p=Array.from({length:n},(_,i)=>i);const root=x=>p[x]===x?x:root(p[x]);edges.forEach(([a,b],i)=>{if(mask>>i&1)p[root(a)]=root(b)});
   let vertices=[...new Set(p.map((_,i)=>root(i)))],deg=new Map(vertices.map(v=>[v,0]));let adj=Array.from({length:n},()=>[]);edges.forEach(([a,b])=>{adj[a].push(b);adj[b].push(a);if(root(a)!==root(b)){deg.set(root(a),deg.get(root(a))+1);deg.set(root(b),deg.get(root(b))+1)}});contractions++;
   if(vertices.length<2||Math.max(...deg.values())>3)continue;
   trivalent++;
   let leaves=vertices.filter(v=>deg.get(v)===1),keep=new Set(leaves.map(v=>p.findIndex((_,i)=>root(i)===v))),live=new Set(p.map((_,i)=>i)),dd=adj.map(a=>a.length);
   while(true){let x=[...live].find(i=>dd[i]===1&&!keep.has(i));if(x===undefined)break;live.delete(x);for(let j of adj[x])if(live.has(j))dd[j]--}
   let l=[...live].filter(i=>dd[i]===1).length,b=[...live].filter(i=>dd[i]>=3),target=vertices.filter(v=>deg.get(v)===3);
   if(l!==leaves.length||b.length!==target.length||b.some(i=>dd[i]!==3)||new Set(b.map(root)).size!==b.length||b.some(i=>deg.get(root(i))!==3))throw Error("branch recovery");
   checks++;
  }
 }
}
console.log({contractions,trivalent,checks});
