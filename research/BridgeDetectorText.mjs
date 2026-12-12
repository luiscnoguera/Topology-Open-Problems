// Limited, fail-closed reader. Examples are paraphrases or synthetic guards.
// A proposed bridge is not a new proof or a Lean compilation.
const catalog={
 closure:{source:"P57",needs:["arbitrary Y and Z"],out:"exact rectangular closure step, then saturation"},
 tail:{source:"P82/P83",needs:["a single point-countable closed k-network"],out:"point-countable cs*-network"},
 lift:{source:"P82 certificate",needs:["one point-countable family with finite labelled closed refinements on every compact"],out:"compact-covering s-image"},
 quotient:{source:"P92 finite-boundary lemma",needs:["finite fiber boundaries"],out:"weakly first-countable image"},
 branch:{source:"P48 branch-family lemma",needs:["binary branch family"],out:"property (a)"},
 seq:{source:"P54/P55 bridge",needs:["second-countable domain","discrete target"],out:"compact-open sequentialization"}
};
const clean=s=>s.normalize("NFKC").replace(/[‐‑–—]/g,"-").replace(/Fr[eé]chet/gi,"Frechet").replace(/\s+/g," ").trim();
function extract(s){
 s=clean(s);
 // Questions in the premise, an unsupported logical connective, or citations
 // with uncertain scope are not licensing facts.
 const qm=s.split("?"); if(qm.length>2||/\beither\b|\bunless\b|\bit is not known\b|\bor\b/i.test(s))return {state:"abstain",reason:"unsupported scope or alternative"};
 const cut=s.match(/\b(does|must|is it true|can we|show that)\b/i);
 let h=cut?s.slice(0,cut.index):"", g=cut?s.slice(cut.index):s;
 function from(k,has,detail){
  const rule=catalog[k],missing=rule.needs.filter((_,i)=>!has[i]);
  return {state:missing.length?"blocked":"proposed",rule:k,candidate:rule.source,detail,missing};
 }
 if(/greatest splitting/i.test(g)&&/compact.open sequentialization/i.test(g)){
   return from("seq",[
     /\bdomain (?:Y )?is second-countable\b/i.test(h),
     /\btarget (?:Z )?is discrete\b/i.test(h)
   ],h);
 }
 if(/greatest splitting/i.test(g)&&/direct|characterize|closure/i.test(g)&&/function|C\(Y,\s*Z\)/i.test(g)&&!(/\bclasses\b|\bbelongs\b|\bcontain\b/i.test(g))){
   if(/\badmissib/i.test(g))return {state:"abstain",reason:"mixed splitting and admissibility goal"};
   return from("closure",[/\barbitrary (?:spaces )?Y and Z\b/i.test(s)],g);
 }
 if(/point.countable cs\*[- ]network/i.test(g)){
   const p=h.match(/\b(?:X has|assume X has|let X have|let X be (?:a Frechet space )?with)\s+(a point-countable (?:closed )?k-network)\b/i);
   if(!p)return {state:"abstain",reason:"network owner or polarity not recognized"};
   return from("tail",[/point-countable closed k-network/i.test(p[1])],p[1]);
 }
 if(/compact.covering s.image/i.test(g)){
   if(!/\bquotient s.image\b/i.test(h))return {state:"abstain",reason:"source-map type not recognized"};
   return from("lift",[/\bhas a point-countable family with finite labelled closed refinements on every compact\b/i.test(h)],h);
 }
 if(/weakly first.countable/i.test(g)&&!/\bsource\b/i.test(g)&&/image|map|surjection/i.test(h)){
   return from("quotient",[/\b(?:the map|q) has finite fiber boundaries\b/i.test(h)&&/\bweakly first-countable source\b/i.test(h)],h);
 }
 if(/property \(a\)/i.test(g)&&/almost.disjoint/i.test(h)&&/countably paracompact/i.test(h)){
   return from("branch",[/\bA consists of binary branches\b/i.test(h)],h);
 }
 return {state:"abstain",reason:"goal not recognized"};
}
const book=[
 ["P53","Give a direct characterization of the greatest splitting topology on the function space C(Y, Z) for arbitrary spaces Y and Z.","proposed"],
 ["P54","For arbitrary spaces Y and Z, with Z regular, is the greatest splitting function-space topology regular?","abstain"],
 ["P56","Characterize the singleton test spaces for a given class, for splitting and admissibility.","abstain"],
 ["P58","Characterize classes that contain the function space equipped with their greatest splitting topology.","abstain"],
 ["P82","Let X be a Frechet quotient s-image of a metric space. Must X be a compact-covering s-image of a metric space?","blocked"],
 ["P83","Let X be a Frechet space with a point-countable k-network. If X contains no closed uncountable sequential fan, does X have a point-countable cs*-network?","blocked"],
 ["P85","Let X be Frechet M3 with a point-countable k-network. Must X be Lasnev?","abstain"],
 ["P92","Let Y be an open and closed image of a weakly first-countable space. Must Y be weakly first-countable?","blocked"],
 ["P48 (one part)","Let A be an almost-disjoint family with countably paracompact Psi-space. Must the Psi-space have property (a)?","blocked"]
];
const guard=[
 ["closed network","X has a point-countable closed k-network. Must X have a point-countable cs*-network?","proposed"],
 ["split scope","X has a point-countable k-network. A different network is closed. Must X have a point-countable cs*-network?","blocked"],
 ["denied premise","X does not have a point-countable closed k-network. Must X have a point-countable cs*-network?","abstain"],
 ["domain/target","The domain Y is second-countable. The target Z is discrete. Identify: does the greatest splitting topology equal compact-open sequentialization?","proposed"],
 ["swapped","The target Z is second-countable. The domain Y is discrete. Does the greatest splitting topology equal compact-open sequentialization?","blocked"],
 ["negated","The domain Y is not second-countable. The target Z is discrete. Does the greatest splitting topology equal compact-open sequentialization?","blocked"],
 ["direction","A weakly first-countable image is given. Must the source be weakly first-countable?","abstain"],
 ["unrelated","Is the product of two Lindelof spaces Lindelof?","abstain"]
];
const run=list=>list.map(([id,statement,want])=>({id,want,...extract(statement)}));
const results={book:run(book),guards:run(guard)};
if([...results.book,...results.guards].some(x=>x.want!==x.state))throw Error(JSON.stringify(results));

// Direct retrieval returns no result for this composed bridge. Use qualified
// domain, range and topology states to keep the order of the hypotheses.
function compose(source, useFactorization, useRetraction){
 const known=new Map([["nonregular(Baire,N)",null]]);
 const operations=[
  {name:"product-stable quotient",in:"nonregular(Baire,N)",out:"nonregular(Baire x T,N)",ok:useFactorization},
  {name:"range retract",in:"nonregular(Baire x T,N)",out:"nonregular(Baire x T,W)",ok:useRetraction}
 ];
 let progress=true;
 while(progress){ progress=false; for(const o of operations) if(o.ok&&known.has(o.in)&&!known.has(o.out)){known.set(o.out,o);progress=true;}}
 const g="nonregular(Baire x T,W)";
 const trace=[];
 for(let p=known.get(g);p;p=known.get(p.in))trace.unshift(p.name);
 return {source,state:known.has(g)?"composed":"blocked",trace};
}
results.composition=[compose("both verified",true,true),compose("no factorization",false,true),compose("no retract",true,false)];
if(results.composition.map(r=>r.state).join(",")!=="composed,blocked,blocked")throw Error("composition regression");
console.log(JSON.stringify(results,null,2));
