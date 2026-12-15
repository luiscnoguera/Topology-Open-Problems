// Exact finite regression: Gromov–Hausdorff correspondences and local permutations.
function* perm(a){if(!a.length){yield [];return}for(let i=0;i<a.length;i++)for(const t of perm(a.filter((_,j)=>i!==j)))yield[a[i],...t]}
function relations(n){const out=[],full=(1<<n)-1;for(let m=1;m<2**(n*n);m++){let R=[],a=0,b=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(m>>(n*i+j)&1){R.push([i,j]);a|=1<<i;b|=1<<j}if(a===full&&b===full)out.push(R)}return out}
function distortion(A,B,R){let d=0;for(const [i,j] of R)for(const [k,l] of R)d=Math.max(d,Math.abs(A[i][k]-B[j][l]));return d}
function bij(A,B){let v=Infinity;for(const p of perm(A.map((_,i)=>i)))v=Math.min(v,distortion(A,B,p.map((j,i)=>[i,j])));return v}
const triples=[];for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=1;c<=4;c++)if(a<=b+c&&b<=a+c&&c<=a+b)triples.push([[0,a,b],[a,0,c],[b,c,0]]);
const rs=relations(3);let pairs=0,correspondences=0,local=0;
for(const A of triples)for(const B of triples){let opt=Infinity;for(const R of rs){opt=Math.min(opt,distortion(A,B,R));correspondences++}let b=bij(A,B),sep=Math.min(A[0][1],A[0][2],A[1][2],B[0][1],B[0][2],B[1][2]);if(opt>b)throw Error("bound");if(opt<sep){if(opt!==b)throw Error("local formula");local++}pairs++}
const A=[[0,1,1,10],[1,0,1,10],[1,1,0,10],[10,10,10,0]],B=[[0,1,10,10],[1,0,10,10],[10,10,0,1],[10,10,1,0]],r4=relations(4);let opt=Infinity;for(const R of r4)opt=Math.min(opt,distortion(A,B,R));if(opt!==1||bij(A,B)!==9)throw Error("counterexample");console.log({metricTables:triples.length,pairs,correspondences,local,counterexampleCorrespondences:r4.length,optimalDistortion:opt,bijectionDistortion:bij(A,B),total:correspondences+r4.length});
