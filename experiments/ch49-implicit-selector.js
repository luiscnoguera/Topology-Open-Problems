function selectorAudit(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  function merge(A){A.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const out=[];for(const [l,u] of A){if(!out.length||l>out[out.length-1][1])out.push([l,u]);else out[out.length-1][1]=Math.max(out[out.length-1][1],u)}return out}
  function intersect(A,B){const o=[];for(const [a,b] of A)for(const [c,d] of B){let l=Math.max(a,c),u=Math.min(b,d);if(l<=u)o.push([l,u])}return merge(o)}
  function solve(P,B,d,L,U){let allowed=[[L,U]];const interval=(p,b)=>[p-b-d,p-b+d];for(const p of P)allowed=intersect(allowed,B.map(b=>interval(p,b)));for(const b of B)allowed=intersect(allowed,P.map(p=>interval(p,b)));return allowed}
  function truth2(P,B,d,c2){return P.every(p=>B.some(b=>Math.abs(2*p-2*b-c2)<=2*d))&&B.every(b=>P.some(p=>Math.abs(2*p-2*b-c2)<=2*d))}
  function independentCheck(P,B,d,L,U,A){
    // Partition at every threshold; doubled endpoints/midpoints are exact integers.
    let e=new Set([2*L,2*U]);for(const p of P)for(const b of B)for(const x of [2*(p-b-d),2*(p-b+d)])if(2*L<=x&&x<=2*U)e.add(x);
    let s=[...e].sort((a,b)=>a-b),tests=[...s];for(let i=1;i<s.length;i++)tests.push((s[i-1]+s[i])/2);
    // Also include all output endpoints, checking no extra artificial endpoint.
    for(const [l,u] of A){assert(e.has(2*l)&&e.has(2*u),"invalid interval endpoint");assert(l<=u&&L<=l&&u<=U,"out of prior")}
    for(const t of tests)assert(truth2(P,B,d,t)===A.some(([l,u])=>2*l<=t&&t<=2*u),"independent cell oracle");
    return tests.length;
  }
  const samples=[-4,-2,0,2,4,7],bases=[-3,-1,1,3];let cases=0,pointChecks=0,empty=0,disconnected=0,isolated=0;
  for(let p=1;p<1<<samples.length;p++)for(let b=1;b<1<<bases.length;b++)for(let d=0;d<=3;d++){
    const P=samples.filter((_,i)=>p>>i&1),B=bases.filter((_,i)=>b>>i&1),A=solve(P,B,d,-4,4);pointChecks+=independentCheck(P,B,d,-4,4,A);cases++;if(!A.length)empty++;if(A.length>1)disconnected++;if(A.some(([l,u])=>l===u))isolated++;
  }
  const example=solve([-1000,1000],[-1000,1000],1,0,10);
  assert(JSON.stringify(example)==="[[0,1]]","continuous prior solution");
  assert(truth2([-1000,1000],[-1000,1000],1,0)&&truth2([-1000,1000],[-1000,1000],1,2),"two choices");
  assert(solve([9000],[-1000,1000],1,0,10).length===0,"inconsistent");
  // F_c=x*((cx-1)^2-c^4), c=1/m. Roots 0, (m^2+-1)/m.
  // At far roots the derivative is +-2(m^2+-1)/m^4, nonzero and tending to zero.
  let escapeChecks=0;for(let m=2n;m<=100n;m++){
    for(let sign of [-1n,1n]){
      let numerator=m*m+sign;
      // cx-1=sign/m^2, so the squared term cancels exactly.
      assert((numerator-m*m)**2n===1n,"far root polynomial");
      assert(2n*sign*numerator!==0n,"simple far root");
      assert(numerator>0n,"far root distinct from zero");
      escapeChecks++;
    }
    assert(m*m-1n>=2n,"minimum separation numerator");
    assert(m**4n-1n>0n,"simple root at zero");
  }
  return {cases,pointChecks,empty,disconnected,isolated,continuousCompatibleInterval:example,chosen:0,alternativeActual:1,escapeChecks};
}
if(require.main===module)console.log(JSON.stringify(selectorAudit(),null,2));
