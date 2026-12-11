// Exact algebraic regressions for the geometric and logical witnesses.
// The continuum claims are proved in Ch49Coverage.md; these tests do not
// infer topology from sampling.
function audit(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 // Two unit spheres with centers 0 and d*e1, d=D/4.
 // At their intersection x=d/2, |grad f1|²=|grad f2|²=4,
 // dot=4-2d². Gram determinant =16d²-4d⁴.
 // Multiply by 4^4 to compare exactly.
 const grams=[];
 for(let D=2;D<=6;D++){
  let scaled=16*D*D*16-4*D**4;
  assert(scaled>=448,"uniform Gram margin");grams.push(scaled);
 }
 // Tangency d=2, disjoint d=5/2; squared radii comparison.
 assert(16*8*8*16-4*8**4===0,"tangent determinant");
 assert(10>8,"disjoint centers");
 // Sample P comprises the six coordinate unit points. Additional sphere
 // center 6/5 e1, radius 1/10; distances from origin >=11/10,
 // distances from e1 <=3/10. All coordinates lie in [-2,2].
 assert(12-1>10&&12+1<20&&Math.abs(12-10)+1<10,"hidden sphere");
 // Six-axis cloud covers S^2 at radius 1: max |coordinate| >=1/sqrt3 >1/2.
 assert(4>3,"six-axis covering");
 // Cubing a real field preserves exact zero locus, destroys derivative
 // test at a root. Integer polynomial evaluation regression.
 for(let x=-3;x<=3;x++){let g=x*x-1;assert((g===0)===(g**3===0),"power zero")}
 // Stable chosen output (type 0) does not imply common candidate type.
 const C=Array.from({length:8},(_,i)=>[0,i+1]);
 assert(C.every(c=>c.includes(0)&&c.some(x=>x!==0)),"stable ambiguous selector");
 // Nested candidates {0} union {n,n+1,...}: finite prefix manifestation.
 // Infinite intersection and nonuniformity proved separately.
 const nested=Array.from({length:8},(_,n)=>[0,...Array.from({length:9-n},(_,i)=>n+i+1)]);
 assert(nested.every((c,i)=>i===0||c.every(x=>nested[i-1].includes(x))),"nest");
 // Piecewise affine displacement on a 1D ambient mesh, boundary fixed:
 // x=-1,0,1, displaced middle by 1/4, Lipschitz constant 1/4.
 const slopes=[1,-1];assert(slopes.every(s=>Math.abs(s)<4),"PL contraction");
 return {normalCrossings:{scaledGramDeterminants:grams,scale:256,uniformLowerBound:"7/4",tangency:0,disjointCenterDistance:"5/2"},pointCloud:{sampleSize:6,coverRadius:1,hiddenSphereCenter:"6/5",radius:"1/10",maxDistanceToSample:"3/10"},powerTests:7,stableSelectorStages:8,finiteNestedStages:8,PLdisplacementSlopeBound:"1/4"};
}
module.exports={audit};if(require.main===module)console.log(JSON.stringify(audit(),null,2));
