# A complement that cannot be coarsened to a principal complement

Luis Noguera — 2026-12-14. This is a counterexample to a proposed stronger route to m1501, NOT a counterexample to the actual Q6. Q6 merely asks for the existence of some principal complement, not one below each given complement. The construction is the elementary resolvable-space mechanism from de Jager–Künzi (2006), Lemma 11 and Proposition 8, specialized to the real line, combined with the connectedness obstruction mentioned before Question 6 in the chapter. We give the direct proof to make the failure precise. No historical novelty claim.

Let X=R, V the usual metric uniformity, and let
    P=Delta union {(q,t): q rational, t irrational, |q-t|>=1}.
The relation P is a preorder because two off-diagonal P-edges cannot compose. Let U=fil(P).

Then U and V are complementary. Their join is discrete by intersecting P with the metric entourage |x-y|<1. For every epsilon>0, take eta=min(epsilon/2,1/4). If |x-y|>=2, select q rational within eta of x and t irrational within eta of y. Then |q-t|>=2-2eta>=3/2>1, so x->q->t->y is a three-step path in the union of P and the epsilon metric entourage. For arbitrary x,y choose z far enough from both to have |x-z|,|z-y|>=2, concatenate the two three-step paths. Thus for every epsilon the same six-step bound suffices to connect every ordered pair. For a common lower bound W, each entourage R has a sixth root S in W by square-root iteration; S contains P and a metric entourage, so S^6=X² and R=X². Hence U meet V=I.

But no principal quasi-uniformity coarser than V other than I exists. Indeed fil(T) subset V implies T belongs to V, so T contains all pairs at distance <epsilon for some epsilon>0. For any x,y in R choose a finite subdivision of the line segment into steps of length <epsilon. Transitivity then gives (x,y) in T. Thus T=X². Since U is nondiscrete, I is not a complement of U. Even though V is a complement of U, no principal complement lies below V. This also excludes any transitive complement coarser than V, since a transitive base would consist solely of X².

The actual problem is not refuted: U is principal, so it has a principal complement by the published preorder-complement theorem. The conclusion here is only that one cannot solve Q6 by an operation that always shrinks an arbitrary given complement to a principal one.

For the same example the usual uniformity V has no nontrivial finite-partition equivalence as an entourage, but U does have a finite chromatic entourage (partition into rational and irrational points). The finite-color theorem in FINITE-COLOUR.md therefore guarantees some totally bounded principal complement of U, not below the chosen V. This separates the two selection mechanisms.
