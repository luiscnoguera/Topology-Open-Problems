// Human translation fixture, not a text parser or a blind benchmark.
// Each source statement is locked by a digest in BridgeFiftyStatementLocks.json.
import { readFileSync } from 'node:fs';
import { instantiate } from './BridgePlanner.mjs';
const locks = JSON.parse(readFileSync(new URL('./BridgeFiftyStatementLocks.json',import.meta.url)));
const repo = 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/';
const frozen = repo+'cb55356d29f14ac4530c8860436e05f0ff72899f/research/';
const written = frozen+'FiftyRecoveryProofs.md';
const relational = repo+'f039e161c5c092927fab9f5154b41ff808fdf55d/solved/derived/RelationalCertificates/';
const card = (id,hyps,out,evidence,source=written) => ({id,hyps,out,evidence,source});
const prose = (id,hyps,out) => card(id,hyps,out,'written recovery; not a Lean replay');
const old = (id,env) => ({...instantiate(id,env),evidence:'previous project bridge; search trace, not a fresh Lean replay'});
export const cards = [
  old('P83.closure',{X:'X',P:'P',closure_P:'closure_P'}),
  card('P83.closureOwnership',['owns(X,P)'],'owns(X,closure_P)','definitional: closure taken in the same space',repo+'3fd522afba0403c38c87c20828d930c00ea3698f/research/P48-P82-P83-P85-P92-reductions.md'),
  old('P83.tail',{X:'X',P:'P'}),
  {...old('P83.tail',{X:'X',P:'closure_P'}),id:'P83.tail.afterClosure'},
  old('P92.boundaries',{X:'X',Y:'Y',q:'f'}),
  old('P92.lifting',{X:'X',Y:'Y',q:'f'}),
  prose('P48.CP.layer',['universalOneHitUnderCP(Psi)'],'universalPropertyAUnderCP(Psi)'),
  prose('P48.normal.layer',['universalOneHitUnderNormal(Psi)'],'universalPropertyAUnderNormal(Psi)'),
  prose('P51.remainder',['denseInCompactHausdorff(X,K)','decreasingRemainderChainAvoidingX(X,K)'],'notAbsolutelyCountablyCompactProduct(X,K)'),
  prose('P50.remainder',['countablyCompact(X)','denseInCompactHausdorff(X,K)','notAbsolutelyCountablyCompactProduct(X,K)','decreasingRemainderChainAvoidingX(X,K)'],'notPropertyAProduct(X,K)'),
  card('P82.refinement',['hausdorff(X)','pointCountableLabelledClosedCompactRefinements(X)'],'compactCoveringSImageOfMetric(X)','previous written conditional certificate','https://github.com/luiscnoguera/Topology-Open-Problems/blob/3fd522afba0403c38c87c20828d930c00ea3698f/research/P82-compact-lifting.md'),
  card('P84.kernel',['closedSurjection(f,M,X)','rightInverseChoice(s,f)','allFiberNoninteriorsCountable(f)'],'closedCountableFiberRestriction(f,M,X)','audited core; selection and closed restriction',frozen+'BoundaryKernel.lean'),
  card('Network.compactFinite',['ownedFamily(A,X)','kClosedTest(X)','closedMembers(A)','compactFinite(A)'],'hcp(A)','audited core; KClosedTest as defined in source',frozen+'NetworkRecovery.lean'),
  card('Network.closurePreserving',['hcp(A)'],'closurePreserving(A)','audited core; same family A',frozen+'NetworkRecovery.lean'),
  card('Network.compactFiniteForWeakBaseLayer',['ownedFamily(B,X)','kClosedTest(X)','closedMembers(B)','compactFinite(B)'],'hcp(B)','audited core; KClosedTest as defined in source',frozen+'NetworkRecovery.lean'),
  card('Network.closurePreservingForWeakBaseLayer',['hcp(B)'],'closurePreserving(B)','audited core; same family B',frozen+'NetworkRecovery.lean'),
  card('P68.genericPoint',['T1(Z)','publishedBaireNonconcordance(Examples)'],'notUniversalConcordanceDetector(Z)','written and audited transfer; the published premise is explicit',relational+'P68GenericPoint.md'),
  card('P77.realMetric',['metrizable(X)','concordantFor(X,Real)','jordanMetricImplication(Real)'],'concordant(X)','audited transfer with published premise explicit',relational+'P77MetricConcordance.md'),
  card('P4.cozero',['separatesByCountableCozeroFamilies(X)'],'cleavableOverSeparableMetric(X)','published criterion, Bennett–Byerly–Lutzer Prop. 4.1','https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf'),
  card('P88.paracompact',['paracompact(X)','sigmaLocallyCountableKNetwork(X)'],'alephSpace(X)','published sufficient case stated immediately before Problem 7','https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=39'),
  card('P89.locallyFinite',['kSpace(X)','noClosedCountableSequentialFan(X)','sigmaLocallyFiniteKNetwork(X)'],'sigmaLocallyCountableWeakBase(X)','published sufficient case stated immediately after Problem 8(1)','https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=39'),
  prose('P60.pairShrink',['regularTarget(Z)','localScottPairShrink(X)'],'isbellRegular(X,Z)'),
  prose('P74.observablePath',['harmonicFor(Y,Z)','completelyRegularT1Reflection(Y)','pathWithObservableEndpoints(Z)'],'consonant(Y)'),
  prose('P91.compactRecovery',['allCompactHausdorffWFCFirstCountable(Spaces)'],'allHausdorffWFCWeakBasesAreKNetworks(Spaces)'),
  card('P1001.separator',['localPartitions(Y,Z)','crossSidesCompatible(Y,Z)'],'gluedPartition(Y,Z)','audited partition core; no inductive dimension bound',frozen+'SeparatorRecovery.lean')
];

const C = (label,scope,goal,facts,askable,note) => ({
  label,scope,goal,
  facts:facts.map(atom=>({atom,status:'assumed',source:'Reviewed question scope; assumption, not a theorem'})),
  askable,note
});
const network = (label,goal,extra,note) => C(label,'component',goal,extra,
  ['ownedFamily(A,X)','kClosedTest(X)','closedMembers(A)','compactFinite(A)'],note);
const table = {
  P48:[
    C('countably paracompact branch','original-implication','universalPropertyAUnderCP(Psi)',[],['universalOneHitUnderCP(Psi)'],'Universal reduction; not an assertion for one chosen trace.'),
    C('normal branch','original-implication','universalPropertyAUnderNormal(Psi)',[],['universalOneHitUnderNormal(Psi)'],'Independent branch; never assume both alternatives.'),
  ],
  P50:[C('counterexample route','special-case','notPropertyAProduct(X,K)',['denseInCompactHausdorff(X,K)'],['countablyCompact(X)','decreasingRemainderChainAvoidingX(X,K)'],'K is beta X. A sufficient obstruction, not a characterization.')],
  P51:[C('counterexample route','special-case','notAbsolutelyCountablyCompactProduct(X,K)',['denseInCompactHausdorff(X,K)'],['decreasingRemainderChainAvoidingX(X,K)'],'K is beta X. A sufficient obstruction, not a characterization.')],
  P82:[C('labelled compact refinements','original-implication','compactCoveringSImageOfMetric(X)',['quotientSImageOfMetric(X)','frechet(X)','hausdorff(X)'],['pointCountableLabelledClosedCompactRefinements(X)'],'Do not extract the single required family from pointwise choices.')],
  P83:[C('same-network recovery','original-implication','hasPointCountableCsStarNetwork(X)',['owns(X,P)','kNetwork(P)','pointCountable(P)','frechet(X)','noClosedUncountableSequentialFan(X)','regular(X)'],['closedKNetwork(P)','pointCountable(closure_P)'],'Chapter 4 regular T1 convention; the new family closure_P needs its own point-countability.')],
  P84:[C('countable kernel restriction','component','closedCountableFiberRestriction(f,M,X)',['frechet(X)','sigmaLocallyFiniteCountableWeakBase(X)'],['closedSurjection(f,M,X)','rightInverseChoice(s,f)','allFiberNoninteriorsCountable(f)'],'M is a prospective metric source. This rule does not construct the initial surjection.')],
  P85:[network('HCP layer toward Lasnev','hcp(A)',['frechet(X)','M3(X)','hasPointCountableKNetwork(X)'],'An HCP family is only one component; still need the appropriate closed k-network and the Lasnev criterion.')],
  P86:[network('compact-finite to HCP component','hcp(A)',['kClosedTest(X)','hasSigmaHCPKNetwork(X)'],'Stronger construction hypothesis for a specific family. Does not give either whole implication of the equivalence.')],
  P87:[network('closure-preserving layer','closurePreserving(A)',['kSemiStratifiable(X)'],'A single layer, not a sigma-closure-preserving k-network.')],
  P88:[C('paracompact supplement','special-case','alephSpace(X)',['kSpace(X)','kSemiStratifiable(X)','sigmaLocallyCountableKNetwork(X)'],['paracompact(X)'],'The chapter states this sufficient condition. Do not infer paracompactness from k-semistratifiability.')],
  P89:[C('sigma-locally finite supplement','special-case','sigmaLocallyCountableWeakBase(X)',['kSpace(X)','sigmaLocallyCountableKNetwork(X)','noClosedCountableSequentialFan(X)'],['sigmaLocallyFiniteKNetwork(X)'],'The chapter states this positive subcase. The original question assumes only sigma-local countability.')],
  P90:[
    C('weak-base layer','component','closurePreserving(B)',['kClosedTest(X)','alephSpace(X)'],['ownedFamily(B,X)','closedMembers(B)','compactFinite(B)'],'B must come from the weak-base construction. The rule does not turn a k-network into a weak base.')
  ],
  P91:[C('Hausdorff global reduction','reduced-obligation','allHausdorffWFCWeakBasesAreKNetworks(Spaces)',[],['allCompactHausdorffWFCFirstCountable(Spaces)'],'Written direction in the Hausdorff setting. No ZFC answer to the reduced question assumed.')],
  P92:[
    C('general open closed surjection','original-implication','weakFirstCountable(Y)',['quotient(f,X,Y)','openMap(f)','closedMap(f)','weakFirstCountable(X)','T1(Y)','hausdorff(X)'],['finiteFiberBoundaries(f)','onePointLiftsEverySequence(f)'],'Chapter 4 regular T1 convention; open and closed alone licenses neither finite boundary nor uniform lift.'),
    C('compact source subcase','special-case','weakFirstCountable(Y)',['quotient(f,X,Y)','openMap(f)','closedMap(f)','weakFirstCountable(X)','T1(Y)','hausdorff(X)','compact(X)'],['finiteFiberBoundaries(f)','onePointLiftsEverySequence(f)'],'Compactness is tracked separately, not used as a synonym for finite boundary.')
  ],
  P68:[C('exclude T1 targets','special-case','notUniversalConcordanceDetector(Z)',['T1(Z)'],['publishedBaireNonconcordance(Examples)'],'T1 is a restriction on the target, not the source. This route does not apply to arbitrary targets; the published input needs separate evidence, not new mathematics.')],
  P77:[C('real target and metric domain','special-case','concordant(X)',['concordantFor(X,Real)'],['metrizable(X)','jordanMetricImplication(Real)'],'Real is a special target, not arbitrary Z. The published input is an explicit dependency.')],
  P4:[C('cozero-separation criterion','component','cleavableOverSeparableMetric(X)',['GOspace(X)'],['separatesByCountableCozeroFamilies(X)'],'One direction of a general published criterion. It does not supply the requested intrinsic ordered characterization.')],
  P60:[C('local pair shrink','original-implication','isbellRegular(X,Z)',['regularTarget(Z)'],['localScottPairShrink(X)'],'Regularity remains open under the question assumptions alone.')],
  P74:[C('sufficient conditions via observable path','special-case','consonant(Y)',['harmonicFor(Y,Z)'],['completelyRegularT1Reflection(Y)','pathWithObservableEndpoints(Z)'],'Conditions are sufficient; no assertion of necessity.')],
  P1001:[C('partition gluing','component','gluedPartition(Y,Z)',['properMetricUnion(X,Y,Z)'],['localPartitions(Y,Z)','crossSidesCompatible(Y,Z)'],'No bound on the inductive dimension of the glued separator.')],
};
export const scopes = Object.fromEntries(Object.entries(table).map(([id,cases])=>[id,{statementSHA256:locks[id],cases}]));
