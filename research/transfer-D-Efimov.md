# Transfer experiments: D-spaces and Efimov

Status: proposed Lean extractions, awaiting CI. Neither open problem is claimed solved.

## D-space: transfer the covering scheduler of P1003/P1004
A neighborhood assignment N is a family of open sets N(x) containing x.
A finite batch A covers C(A) = union_{x in A} N(x).
Choose later centers outside all previous C(A). If the union of all C(A)
covers X, the union D of the finite batches is closed discrete: for any
point x pick an open C(A_n) containing x. No later centers lie there.
Delete the finitely many earlier centers other than x, using T1. This
produces a neighborhood meeting D only at x (or missing D when x is
outside D).

This is a sufficient certificate, not a proved equivalent characterization
of D-spaces. For a compact residual K minus an open already-covered region O,
finite subcover supplies a legal batch. Iterating on a countable compact
exhaustion proves the familiar sigma-compact case. The Lean file verifies
the finite-stage terminal invariant and compact-residual move separately;
the iteration and general Lindelof move are not asserted formalized.

A genuine obstruction: Lindelof gives a countable subcover, not a finite
subcover of the residual. Choosing all its centers may destroy discreteness.
The open general step is to produce a successful schedule or a different
certificate without importing an unproved game strategy. Compare Aurichi's
Menger implies D result and Gruenhage's sticky-set methods:
https://doi.org/10.1090/S0002-9939-2011-10945-6
https://webhome.auburn.edu/~gruengf/papers/d3.pdf

## Efimov: transfer separation of traces
Inspired by the convergence cluster (Malykhin and the ZFC countably compact
group examples) and equivariant compactification (P995), use clopen
observations in compact spaces with a clopen local basis.

For an injective sequence s:N->X, let T_s be the Boolean algebra of traces
{s^{-1}(U): U clopen}. A trace splits s if it and its complement are both
unbounded in N. The sequence converges iff no clopen splits it:
compactness gives a point in every closed tail; eventual membership on one
side of each clopen forces that point to be on that side. The clopen basis
then gives convergence.

The full-trace condition T_s=P(N) holds iff for each A subset N the
closures of s[A] and s[N minus A] are disjoint. Forward, use a clopen
separator. Backward, separate the two closed sets by finitely many clopen
neighborhoods using compactness. In compact Hausdorff zero-dimensional X,
the standard Stone-Cech extension of s is injective exactly under this
condition: different ultrafilters are separated by a subset of N, and its
clopen lift separates their images; conversely clopens of a closed copy
of beta N extend to X by compact clopen separation. That last bridge is
written mathematics, not part of the current Lean check.

Thus the zero-dimensional Efimov target is an infinite compact Hausdorff
space with a clopen basis where every injective sequence has a splitting
trace but no sequence realizes all traces. The opposite implications
are NOT automatic: splitting only requires one trace, fullness requires
all traces. The Cantor space, for example, has convergent injective
sequences; beta N has a full-trace sequence. No ZFC construction is
claimed. Do not generalize this clopen reformulation to arbitrary compacta
without a reduction. Related prior art:
https://www.sciencedirect.com/science/article/pii/S0166864113003672
https://doi.org/10.1090/TRAN/8222

## Next proof obligations
Formalize Stone-Cech embedding bridge; build a splitting-but-non-full
trace algebra or identify a forbidden construction; explore sticky-set
or Menger strategy for D spaces. Existing independence and conditional
results must retain their hypotheses.
