# m826: complete classification for finite targets (partial for the unrestricted problem)

2026-12-14, project Luis Noguera. In addition to the unbounded specialization-step obstruction in README.md, there is an exact finite-target classification with arbitrary source X:

**For a finite topological space Y, every omega-surjective continuous map X->Y is triquotient if and only if Y is T0.**

The known result for both source and target finite does not imply this statement. The non-T0 direction uses an infinite source as in README.md: choose equivalent distinct points y,z and alternate them, obtaining arbitrarily long nonconstant specialization chains starting at y. The prefix trees there give K_n(X)=Y for all finite n but K_(omega+1)(X) omits y.

For the T0 direction, order Y by y<=z iff z belongs to every neighborhood of y. All target iterated convergence points at finite levels are ordinary finite nondecreasing chains, since all target spaces at those levels are finite, so all their ultrafilters are principal (Clementino–Hofmann 2002, §6). The source may be arbitrary. For a chain c=(y0,...,yn) define the set of possible source roots recursively:
  L((y))=f^{-1}(y);
  L((y0,...,yn))=f^{-1}(y0) intersect closure_X L((y1,...,yn)).
Claim: L(c) consists exactly of the roots in X of lifts of c. The base is obvious. In the compressed successor, the next target ultrafilter is principal at the suffix chain. Thus a source ultrafilter on the preceding convergence graph must concentrate on its lifts. An ultrafilter on that lift set with root marginal converging to x exists iff x lies in the closure of its set of roots: the forward direction is immediate, and the reverse follows by extending the nonempty neighborhood traces to an ultrafilter and lifting through the surjection from the lift set onto its set of roots. This proves the recursion without replacing source ultrafilters by points.

Each L(c) is relatively closed in the root fiber. Consequently adjacent repetitions of a target point may be deleted without changing L(c), by idempotence of the closure relative to that fiber. Since Y is a finite poset, each reduced chain is strictly increasing and has length at most |Y|. There are finitely many reduced chains starting at each y.

For open U in X, put U#={y: U intersects L(c) for every reduced chain c beginning at y}. Containment follows by testing the singleton chain. Monotonicity is immediate. If f is omega-surjective, X#=Y. To prove U# open, take y in U# and z>=y. For every reduced chain c starting at z, prepend y if y!=z; the new chain is reduced. A root in U intersect L((y,c)) lies in closure_X L(c); since U is open, U meets L(c). Hence z in U#, proving upward closure and thus openness.

Finally take y in U# and any open cover of U intersect f^{-1}(y). Choose one point of U intersect L(c) for each reduced chain starting at y. There are only finitely many such chains. Choose a cover member containing each selected point. Their finite union O meets every L(c), hence y in O#. This is the triquotient finite-cover axiom, so f is triquotient.

The empty Y satisfies the property vacuously; the single-point case is included. The positive argument also shows any finite T0 target needs at most |Y|-surjectivity, not omega, because every reduced chain has at most |Y| terms. The property is local on open covers by the local sharp-assignment gluing argument in TRANSFINITE.md. Therefore every T0 Alexandrov space with each principal upward cone finite also has the property in m826. The unbounded-specialization-step obstruction applies more broadly, but the converse for arbitrary infinite principal cones or general spaces is not established.

This is a new written partial classification, not the full unrestricted answer and not counted. A possible literature issue is that the 2002 preprint defines a least regular cardinal above |Y|; the non-T0 finite example shows that the bound cannot be interpreted as omega for all finite targets and arbitrary source. No assertion about the general theorem or journal conventions is made here. 
