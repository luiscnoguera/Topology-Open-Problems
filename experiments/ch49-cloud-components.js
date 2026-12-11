function circle(r,N){
 const p=[],seen=new Set();for(let j=0;j<=N;j++){let t=BigInt(j),n=BigInt(N),den=n*n+t*t,a=BigInt(r)*(n*n-t*t),b=BigInt(r)*2n*t*n;
 for(const [x,y] of [[a,b],[-b,a],[-a,-b],[b,-a]]){
 const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){[x,y]=[y,x%y]}return x};
 const g=gcd(gcd(x,y),den),key=[x/g,y/g,den/g].join(",");if(!seen.has(key)){seen.add(key);p.push([x/g,y/g,den/g])}
 }
 }return p
}
function near(p,q,tNum,tDen){
 const [a,b,d]=p,[x,y,e]=q,D=d*e;return ((a*e-x*d)**2n+(b*e-y*d)**2n)*tDen*tDen<=tNum*tNum*D*D
}
function clusters(points,tNum,tDen){
 const parent=points.map((_,i)=>i);
 function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
 for(let i=0;i<points.length;i++)for(let j=0;j<i;j++)if(near(points[i],points[j],tNum,tDen)){let a=root(i),b=root(j);parent[a]=b}
 return points.map((_,i)=>root(i))
}
function audit(){
 const inner=circle(1,50),outer=circle(4,50),points=[...inner,...outer],labels=points.map((_,i)=>i<inner.length?0:1);
 // tau=1, delta=9/100. Arc parametrization speed <=2r;
 // every t is within 1/(2N) of a sampled parameter, error <= r/N.
 if(!(4*100<9*50))throw Error("coverage bound");
 let cs=clusters(points,1n,1n);
 let pairs=0;for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
 if((cs[i]===cs[j])!==(labels[i]===labels[j]))throw Error("incorrect nested cluster");pairs++;
 }
 // Deliberately violate the separation/threshold hypotheses.
 const low=clusters(points,1n,100n),high=clusters(points,4n,1n);
 if(new Set(low).size<=2||new Set(high).size!==1)throw Error("negative tests");
 // Independently enumerate finite undirected graphs and 2-label assignments;
 // check the exact abstract theorem by BFS versus union-find style closure.
 let graphCases=0,validHypotheses=0;
 const n=4,edges=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)edges.push([i,j]);
 for(let mask=0;mask<(1<<edges.length);mask++)for(let bits=0;bits<(1<<n);bits++){
 const lab=Array.from({length:n},(_,i)=>(bits>>i)&1);
 const ed=edges.filter((_,i)=>(mask>>i)&1);
 const bfs=(s,only)=>{let seen=new Set([s]),q=[s];while(q.length){let u=q.shift();for(const [a,b] of ed){const v=a===u?b:b===u?a:-1;if(v>=0&&!seen.has(v)&&(!only||lab[v]===lab[s])){seen.add(v);q.push(v)}}}return seen};
 const sep=ed.every(([i,j])=>lab[i]===lab[j]);const inside=lab.every((l,i)=>lab.every((m,j)=>l!==m||bfs(i,true).has(j)));
 graphCases++;if(sep&&inside){validHypotheses++;if(!lab.every((l,i)=>lab.every((m,j)=>(l===m)===bfs(i,false).has(j))))throw Error("abstract graph theorem");}
 }
 return {nested:{inner:inner.length,outer:outer.length,pairComparisons:pairs,components:new Set(cs).size,tooSmallThreshold:new Set(low).size,tooLargeThreshold:new Set(high).size,reachLower:1,hausdorffUpper:"2/25",declaredDelta:"9/100"},graphCases,validHypotheses};
}
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
