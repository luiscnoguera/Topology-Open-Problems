# m460: anchored complete-accumulation reflection

Luis Noguera research project. Partial ZFC result; m460 is NOT solved.

Checked branch heads at entry: research-m460-trace-cut 6e213c8c4e65e479ae7b8a5a24846e7b59b0bd32; research-m459-m460-recovery f411e271363b262e2b1ab77a7d97fa04b30c5ea1; research-astra-bridge-next 16f177aeb6c95e46960547de080a3ec3c0bcb098. Retain the same F, original topology, weaker Hausdorff base in M, countably closed M, Y=F intersect M, fixed p in E*, fixed closed row C and reservoir E*. Neither C nor Y is assumed closed/model beyond the given facts (C is closed, Y need not be). A generator is an original model closed set containing p. Positivity means meeting every generator; smallness means missing one. No regularity or extra set-theoretic axiom.

## 1. Closed positive compression at omega1

Let Z be any closed subset of F disjoint from p. Let (H_i : i in I) be closed subsets of Z, with |I| <= omega1. Suppose every countable subfamily of H_i has positive intersection (including Z for the empty subfamily). Then H = intersection_i H_i (relative to Z) is positive, and for EVERY family Q of <=omega1 generators, |H intersect intersection Q| > omega1.

Proof. If H misses a generator D, the open complements of H_i and D cover Z. The book's omega1-Lindelof condition, inherited by Z, compresses to a countable cover. Its countably many H_i have intersection disjoint from D, contrary to positivity. More generally if H intersect intersection Q has <=omega1 points, for each remaining point choose a weak basic open in M containing it and omitting p, and add its closed complement as a generator. This gives a cover of Z by <=omega1 original open sets. A countable subcover gives a countable subfamily of the H_i whose intersection misses the intersection of countably many generators, itself a generator by closure of M. Contradiction. No external omega1-list is assumed to belong to M. For any closed positive H, the same last argument with no H_i shows the strict cardinal bound. This is a statement about closed intersections, NOT countable additivity of original closure.

## 2. Complete-accumulation reflection (new target)

Let (a_alpha : alpha < omega1) be an injective sequence in C, possibly external. Set A = its range, T_alpha = {a_beta : alpha <= beta < omega1}, H_alpha = cl T_alpha, B_alpha = {a_beta : beta < alpha}, P_alpha = cl B_alpha, and
    S = CAP_omega1(A) = intersection_{alpha<omega1} H_alpha.
The equality holds because a subset of omega1 is countable iff bounded. S is closed in F and contained in C. Every countable family of tail closures contains a later tail closure. Consequently:
    S is positive iff every H_alpha is positive.
The reverse implication follows from section 1 with Z=C; the forward is monotonicity. In the positive case, S meets EVERY <=omega1 family of generators in >omega1 points.

Countable tightness gives S subset union_{alpha<omega1} P_alpha: a point in S belongs to cl A and a countable subset of A is bounded in the indexing. There is therefore some alpha<omega1 such that
    Q_alpha = S intersect P_alpha
is closed positive. Otherwise select one generator G_alpha missing Q_alpha for each alpha. Their intersection misses S, contradicting section 1. For this alpha (and all later ones),
    |S intersect P_alpha intersect intersection Q| > omega1
for every <=omega1 family Q of generators. This is a cardinal statement about the actual complete accumulation set, not merely the countable prefix closure.

In the exceptional K of M460Block.md every infinite subset has positive closure. Hence EVERY omega1-sized A subset K satisfies these conclusions, without any model membership assumption on A. In particular no such A can have at most omega1 complete accumulation points, or have its complete accumulation set covered by <=omega1 small sets (choose one generator per set). If A and its indexing are in M, S, B_alpha, P_alpha and Q_alpha are in M because omega1 subset M. For any single generator D, Q_alpha intersect D is a model set of size >omega1, so at least omega2 of its points are in Y, as in M460Trace.md. Choosing a countably infinite subset in M of Q_alpha gives a separable closed model subcore K' contained in CAP_omega1(A) intersect cl B_alpha. K' inherits the no-block property. Do not assert model reflection of S or Q_alpha for an external A.

## 3. A weaker global target for block selection

Suppose one can continue selecting small closed blocks throughout omega1 using only countable intersections of generators avoiding the individual old block closures, not their collective closure. This is possible conditionally on a small infinite closed block existing at every such current generator (otherwise the exceptional obstruction returns). Select one distinct witness a_alpha in each block. Let D_alpha be the cut containing all blocks from alpha onward and avoiding every earlier individual block closure. Then S subset D_alpha for each alpha.

If all tail closures H_alpha are positive, section 2 forces some countable prefix alpha with positive S intersect P_alpha subset P_alpha intersect D_alpha. Thus the following is a weaker sufficient contradiction target than full separation:
    for all alpha, S intersect P_alpha is small,
or even |S intersect P_alpha intersect D| <= omega1 on some generator D depending on alpha. The latter implies smallness because S intersect P_alpha is closed. This tests only eventual complete accumulation points, not every new point at each countable limit. A selection satisfying both this target and positive tail closures contradicts section 2. In the exceptional case positive tails are automatic.

If tail positivity is not enforced, the exact alternative is that S is small iff some tail closure is small. Neither the smallness of each individual block nor its avoidance by later cuts guarantees tail positivity or the weaker target. Thus this is a new obstruction/selection criterion, not a construction of a free sequence or a solution. In particular the common E* reservoir remains attached to the same p and the actual generators; it is NOT asserted to lie in H_M(S) or H_M(K').

For comparison, if actual full prefix-closure avoidance were proved through omega1, S would be empty by countable tightness and the inclusion S subset D_alpha, contradicting omega1-Lindelofness (the closed tail family has nonempty countable intersections). No new use of the already established filter-extension equivalence is warranted until an actual bound for F is proved.

## 4. Adversarial checks

The book's cover compression cannot be discarded: take the disjoint sum of a discrete omega1 and an isolated p, and as an abstract generator family the sets {p} union [alpha,omega1). Every tail closure is positive and the family is closed under countable intersections, but S is empty. This toy fails omega1-Lindelofness and is not the model generator family of the project. It has no certified external p in a countably closed M and no >c reservoir.

The prefix-reflection step needs countable tightness: on the disjoint sum of the ordinal compactum [0,omega1] and p, take the abstract generators {p} union [alpha,omega1]. A = omega1 has S={omega1}, which is positive for this artificial family, and every bounded prefix closure misses S. The endpoint has uncountable tightness, and the artificial family fails point exclusion there. Again this is a control of the abstract implication only, not a counterexample to m460.

For context, strongly anti-Urysohn spaces have a related infinite-closed-set obstruction (Juhasz, Soukup, Szentmiklossy, "Anti-Urysohn spaces", https://arxiv.org/abs/1509.01420; and "Large strongly anti-Urysohn spaces exist", https://arxiv.org/abs/2106.00618). Do not identify their property with the fixed-anchor generator property. A locally countable example of uncountable size cannot be omega1-Lindelof in the book sense: any omega1 subset lacks a complete accumulation point. These examples are not m460 counterexamples.

## 5. Formal scope and resumption

M460CAPReflection.lean contains explicit candidate replay terms for the abstract reflection step and its local set inclusion. M460CAPDiscover.lean is a separate new goal for bridge_discover. Run the detector pinned to 16f177aeb6c95e46960547de080a3ec3c0bcb098 in a separate checkout, with --frontier-report. Independently compile M460CAPReflection.lean with -DwarningAsError=true and inspect #print axioms. The cardinal/model/cover-compression arguments above are written ZFC, not formalized in Lean. Do not claim a successful search or compilation without actual logs.

First unproved obligation: construct an omega1-sized A in the fixed exceptional K with the positive-prefix complete-accumulation intersection test failing for EVERY countable prefix (or another contradiction to section 2). Outside the exceptional case, construct a block sequence with both positive tails and small complete-accumulation intersections, or derive the original countable-limit cut condition by another argument. No such construction is established. m460 remains open; main, both active research branches and the detector interface remain unchanged.
