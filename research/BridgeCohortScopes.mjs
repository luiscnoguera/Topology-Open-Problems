// Reviewed structural scopes of the exact register used in the Pro replay.
// These are intent records, not proof facts. Higher-order goals stay explicit.
const Q=(kind,goal,premises=[],options={})=>({kind,goal,premises,...options});
const I=(goal,...p)=>Q('implication',goal,p);
const E=(goal,...p)=>Q('existence',goal,p);
const C=(goal,...p)=>Q('characterization',goal,p);
const S=(goal,...p)=>Q('sufficient-conditions',goal,p);
const K=(goal,...p)=>Q('consistency',goal,p,{regime:'relative consistency; not a ZFC theorem'});
const B=(a,b)=>[Q('implication',b,[a],{direction:'forward'}),Q('implication',a,[b],{direction:'reverse'})];
const open=(q,label,regime)=>({...q,label,regime});
const A='A is an almost-disjoint family on a countable set';
const psi='the Psi-space of A has property (a)';
const map='Y is an open-and-closed image of weakly first-countable X';
const fixed=['Y and Z are fixed arbitrary spaces','A is a class of spaces'];
const cardinal='kappa is fixed and strictly greater than omega_1';
const density='local density at most kappa';
const star='X is normal and star-Lindelof';
const discrete='X is normal and discretely star-Lindelof';
const ordered='X is compact Hausdorff';
const embedding=(goal,property)=>C(goal,'X is '+property,'embedding must be closed');
const maps=(name)=>C('find one class Q of maps so that for every X, '+name+'(X) iff there exist a regular locally compact Z and a map Z to X in Q','both directions; the same Q must serve all X');
export const scope = {
  P48:[{...I(psi,A,'the Psi-space of A is normal'),label:'normal'},
       {...I(psi,A,'the Psi-space of A is countably paracompact'),label:'countably paracompact'}],
  P50:[C('X times beta X has property (a)','X is Tychonoff','beta X is the Stone-Cech compactification of the same X')],
  P51:[C('X times beta X is absolutely countably compact','X is Tychonoff','beta X is the Stone-Cech compactification of the same X')],
  P83:[I('X admits a point-countable cs*-network','X is Frechet','X admits a point-countable k-network','X contains no closed copy of the uncountable sequential fan')],
  P82:[I('X admits a compact-covering s-map from a metric source','X is Frechet','X is a quotient s-image of a metric space; the new source need not be the given source')],
  P92:[{...I('Y is weakly first-countable',map),label:'general'},
       {...I('Y is weakly first-countable',map,'the source X is compact'),label:'compact source'}],
  P85:[I('X is Lasnev','X is Frechet M3','X admits a point-countable k-network')],
  P84:[{...I('X is a closed countable-to-one image of a metric space','X is Frechet','X admits a sigma-locally finite aleph-zero-weak base'),label:'main formulation'},
       {...I('X is a closed countable-to-one image of a metric space','X admits a closed surjection from a metric space whose every fiber is sigma-compact'),label:'image formulation reported as equivalent in register'}],
  P86:B('X is a k-space with a sigma-HCP k-network','X is a closed image of a g-metrizable space'),
  P87:[I('X admits a sigma-closure-preserving k-network','X is k-semi-stratifiable')],
  P88:[I('X is an aleph-space','X is a k-space','X is k-semi-stratifiable','X admits a sigma-locally countable k-network')],
  P89:[I('X admits a sigma-locally countable weak base','X is a k-space','X admits a sigma-locally countable k-network','X contains no closed S_omega')],
  P90:[I('X admits a sigma-closure-preserving weak base','X is a k-space','X is an aleph-space')],
  P91:[I('B is a k-network of X','X is weakly first-countable','B is an arbitrary weak base of X; not an existential choice')],
  P58:[C('characterize A such that the greatest A-splitting topology on C(Y,Z) makes C(Y,Z) an element of A',...fixed)],
  P59:[C('characterize A satisfying BOTH A-admissibility of the greatest A-splitting topology and membership of that function space in A',...fixed)],
  P60:[I('the Isbell topology on C(Y,Z) is regular','Y is arbitrary','Z is regular')],
  P68:[E('one target Z for which, for every Y, Z-concordance of Y implies concordance of Y','Z is fixed before the universal quantifier on Y')],
  P69:[open(E('a metrizable consonant X that is not completely metrizable'),'existence','ZFC')],
  P70:['real-valued harmonicity','real-valued consonance','real-valued concordance'].map(goal=>S(goal+' of Y','find a sufficient hypothesis on Y for this conclusion separately')),
  P72:[E('a completely regular real-harmonic X that is not of point-countable type')],
  P73:[E('a completely regular real-harmonic X that is not a q-space')],
  P74:[S('Z-harmonicity of Y implies consonance of Y under the proposed conditions','find conditions on both Y and Z')],
  P77:[S('Z-concordance of Y implies concordance of Y under the proposed conditions','Z is given; find conditions on Y')],
  P78:[S('Z-harmonicity of Y implies harmonicity of Y under the proposed conditions','Z is given; find conditions on Y')],
  P79:[maps('real-harmonic')],
  P80:[maps('real-consonant')],
  P81:[maps('real-concordant')],
  P24:[I('X has a base of countable order','X is a noncompact, countably compact GO-space','every compact subset of X is a metrizable G_delta in X')],
  P25:B('X is a continuous image of a compact connected LOTS','X is compact connected locally connected and monotonically normal')
    .map(o=>({...o,kind:'prescribed-proof',method:'elementary submodels'})),
  P1:[{...K('every perfect GO-space with local density at most kappa admits a sigma-closed-discrete dense subset',cardinal),label:'original formulation'},
      {...K('every perfect non-Archimedean space with local density at most kappa is metrizable',cardinal),label:'equivalent formulation reported in register'}],
  P2:[K('every perfect GO-space with local density at most kappa and a point-countable base is metrizable',cardinal)],
  P3:[K('every perfect GO-space with local density at most kappa embeds in a perfect LOTS, with no extra monotonicity, openness, closedness or density restrictions',cardinal)],
  P4:[C('GO-spaces cleavable over the class of separable metric spaces','do not impose extra bounds on cardinal functions')],
  P5:[C('GO-spaces divisible by open sets','for every subset A of the same X, there is one countable family of open sets separating each x in A from each y outside A in the specified direction')],
  P6:[C('GO-spaces cleavable over the real line')],
  P7:[I('X is itself a LOTS',ordered,'X is cleavable over at least one LOTS or GO-space')],
  P8:[I('X is itself a LOTS',ordered,'X is zero-dimensional','X is cleavable over at least one LOTS or GO-space')],
  P9:[I('X embeds into the same L',ordered,'L is an infinite homogeneous LOTS','X is cleavable over L')],
  P21:[I('X has a point-countable base','X is a first-countable LOTS','the off-diagonal of X squared is hereditarily paracompact')],
  P34:[E('a ccc pseudocompact Tychonoff X that is not 2-starcompact')],
  P33:[I('X is compact','X is a 1.5-starcompact Moore space')],
  P36:[open(E('X has uncountable extent',star),'uncountable extent','ZFC'),
       open(E('the extent of X equals c; do not substitute attainment of the supremum',star),'extent equals c','ZFC')],
  P37:[open(E('X has a closed discrete subset of cardinality c',star),'ZFC witness','ZFC'),
       open(E('X has a closed discrete subset of cardinality c',star),'consistency witness','relative consistency')],
  P38:[embedding('admitting a closed embedding into a Tychonoff star-Lindelof space','Tychonoff')],
  P39:[embedding('admitting a closed embedding into a normal star-Lindelof space','normal')],
  P40:[Q('bound','determine bounds on the extent of X',[discrete])],
  P41:[open(E('X has uncountable extent',discrete),'existence','ZFC')],
  P42:[Q('parameter-classification','determine each n admitting a Tychonoff X that is n-sr-paracompact but not (n-1/2)-sr-paracompact',
    ['n is an integer at least 2 or n=m+1/2 for an integer m at least 1'])],
  P1001:[Q('bound','asInd X is at most max(asInd Y, asInd Z)',['X is a proper metric space','X equals the union of Y and Z'],
    {sourceCaveat:'Lviv author version Ch. 60 Q1.1; not draft marginal 1001.'})],
};
