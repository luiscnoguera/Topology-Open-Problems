// Exhaustive finite abstraction audit; not a proof of ordinal or metric claims.
function runAudit() {
  const n=4, end=1<<n, universe=end-1;
  const has=(F,s)=>Boolean(F&(1<<s));
  const list=s=>Array.from({length:n},(_,i)=>i).filter(i=>s&(1<<i));
  const families=[];
  for(let F=1;F<(1<<end);F+=2){
    let ok=true;
    for(let s=1;s<end&&ok;s++)if(has(F,s)){
      for(let i of list(s))if(!has(F,s^(1<<i))){ok=false;break;}
    }
    if(ok)families.push(F);
  }
  const spreading=F=>Array.from({length:end},(_,s)=>s).every(s=>!has(F,s)||Array.from({length:end},(_,t)=>t).every(t=>{
    const a=list(s),b=list(t);return a.length!==b.length||!a.every((v,i)=>v<=b[i])||has(F,t);
  }));
  const ranks=F=>{
    const r=Array(end).fill(-1);
    for(let s=end-1;s>=0;s--)if(has(F,s)){
      r[s]=0;let start=list(s).at(-1)??-1;
      for(let i=start+1;i<n;i++)if(has(F,s|(1<<i)))r[s]=Math.max(r[s],1+r[s|(1<<i)]);
    }
    return r;
  };
  const data=families.map(F=>({F,r:ranks(F),spread:spreading(F)}));
  function state(F,G,s){
    let endpoints=0,tail=0;
    for(const i of list(s)){
      tail|=1<<i;
      if(!has(F,tail)){endpoints|=1<<i;tail=0;}
    }
    return {endpoints,tail,bad:has(G,endpoints)};
  }
  function anyPartition(F,G,s){
    const a=list(s);
    function visit(i,E){
      if(E&&!has(G,E))return true;
      let block=0;
      for(let j=i;j<a.length;j++){
        block|=1<<a[j];
        if(!has(F,block)&&visit(j+1,E|(1<<a[j])))return true;
      }
      return false;
    }
    return visit(0,0);
  }
  let pairs=0,nodes=0,edges=0,partitionChecks=0,maxSlack=0;
  for(const {F,r:rx,spread:sf} of data)for(const {F:G,r:ry,spread:sg} of data){
    pairs++;let H=0;const p=Array(end).fill(-1);
    for(let s=0;s<end;s++){
      const v=state(F,G,s);
      if(sf&&sg){partitionChecks++;if(v.bad===anyPartition(F,G,s))throw Error("partition equivalence");}
      if(v.bad){
        H|=1<<s;nodes++;
        if(rx[v.tail]<0||ry[v.endpoints]<0)throw Error("state not obstructed");
        p[s]=(rx[0]+1)*ry[v.endpoints]+rx[v.tail];
      }
    }
    for(let s=0;s<end;s++)if(has(H,s)){
      for(let i=(list(s).at(-1)??-1)+1;i<n;i++){
        let t=s|(1<<i);if(has(H,t)){edges++;if(p[t]>=p[s])throw Error("nondecreasing potential");}
      }
    }
    const root=ranks(H)[0], bound=(rx[0]+1)*ry[0]+rx[0];
    if(root>bound)throw Error("rank bound");
    maxSlack=Math.max(maxSlack,bound-root);
  }
  return {scales:n,hereditary_families:data.length,spreading_families:data.filter(x=>x.spread).length,pairs,obstructed_nodes:nodes,checked_edges:edges,partition_equivalence_checks:partitionChecks,max_finite_slack:maxSlack};
}
console.log(JSON.stringify(runAudit(), null, 2));
