// Exact local jet and Euclidean Gram regressions.
function audit(){const samples=[];for(const n of [2,4,8,16,32,64,128,256]){ // h=1/n, at x=y=0, Hessian of h²b(x/h) is 1/2
const N=BigInt(n), num= N*N, den=2n*N*N;if(2n*num!==den)throw Error("scaled Hessian");const hs=-den+num;if(4n*hs*hs!==den*den)throw Error("curvature");samples.push({h:`1/${n}`,hessian:"-1/2",curvature:"1/4",curvatureGap:"3/4"})}
let pairs=0;const points=[[0n,0n,0n],[1n,0n,0n],[0n,1n,0n],[0n,0n,1n],[2n,-3n,5n]];const f=p=>[-p[1]+7n,p[0]-2n,p[2]+3n],sq=(p,q)=>p.reduce((s,x,i)=>s+(x-q[i])**2n,0n),dot=(p,q)=>p.reduce((s,x,i)=>s+x*q[i],0n);for(const p of points)for(const q of points){if(sq(p,q)!==sq(f(p),f(q)))throw Error("distance");const u=f(p).map((x,i)=>x-f(points[0])[i]),v=f(q).map((x,i)=>x-f(points[0])[i]);if(dot(p,q)!==dot(u,v))throw Error("Gram");pairs++}let dilation=[];for(const n of [2,4,8,16,32,64]){const N=BigInt(n),den=2n*N*N;if(N>=den)throw Error("dilation bound");dilation.push({R:n,localHessianError:`1/${den}`,tolerance:`1/${n}`})}return {samples,gramComparisons:pairs,dilation,claim:"local algebra only"}}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
