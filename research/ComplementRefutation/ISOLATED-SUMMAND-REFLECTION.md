# Removing uniformly isolated summands: a necessary complement restriction

Luis Noguera — 2026-12-14. Partial m1501, also useful for excluding candidate m1502 examples. Original Q6 asks for principal complements without assumptions. We prove a reflection result for disjoint sums, rather than merely preservation in the forward direction. Published background: the standard quasi-pseudometric generation theorem for quasi-uniformities (Fletcher–Lindgren, Quasi-Uniform Spaces); de Jager–Künzi, Infima and complements in the lattice of quasi-uniformities, Topology Appl. 154 (2007), 2117–2126, Proposition 2 (sums of complemented quasi-uniformities are complemented). No historical priority claim.

## 1. One-sided extension lemma

For a quasi-uniformity V on X write F(V) for the functions f:X->[0,1] such that for each epsilon>0 some V-entourage R satisfies f(y)-f(x)<epsilon on R. Use the exact functional meet test in research/ComplementGlobal/WEIGHTED-SELECTION.md: a pair of quasi-uniformities has indiscrete meet iff their common functions of this kind are constant.

**Lemma.** For every nonempty A subset X, every f in F(V restricted to A) extends to an element of F(V).

For each n>=1 choose R_n in V with f(y)-f(x)<2^(-n) for (x,y) in R_n intersect A². By the quasi-pseudometric generation theorem take a quasi-pseudometric d_n on X generating a coarsening of V such that {d_n<1} subset R_n (scale a separating quasi-pseudometric as necessary). Cap d_n at 1; the cap preserves the triangle inequality and the strict unit ball. Define
  d(x,y)=sup_{n>=1} 2^(-n) min(1,d_n(x,y)).
Then d is a bounded quasi-pseudometric: each term satisfies the triangle inequality and the supremum does too. It generates a coarsening of V. Indeed for epsilon>0 the tail of the weights is uniformly <epsilon/2, and intersect finitely many V-entourages controlling the finitely many remaining terms to ensure d<epsilon.

On A, f(y)-f(x)<=2d(x,y). This is immediate if the increment is nonpositive. Otherwise choose n>=1 with 2^(-n)<f(y)-f(x)<=2^(-(n-1)). Then (x,y) is not in R_n, so d_n(x,y)>=1 and d(x,y)>=2^(-n), proving the inequality.

Define the bounded extension by the one-sided McShane formula
  g(x)=min(1, inf_{a in A} (f(a)+2d(a,x))).
All infima exist because A nonempty and the terms lie in a fixed bounded nonnegative interval. For x in A the displayed domination gives every term >=f(x), while the term a=x equals f(x); hence g|A=f. Before clipping, the infimum satisfies G(y)<=G(x)+2d(x,y), by the triangle inequality on each term and taking infima. Clipping preserves this one-sided inequality because t->min(1,t) is nondecreasing and 1-Lipschitz. Thus g(y)-g(x)<=2d(x,y) on all X², so g belongs to F(V). This proves the lemma. No separation, symmetry, countability or density of A is required.

## 2. Restriction across a proximally discrete summand

Let X=A disjoint union B, A nonempty. Suppose U is the sum U_A plus U_B (entourages have bases R_A union R_B with no cross edges), and suppose U_B contains every finite-partition equivalence on B. This is in particular true when U_B is proximally discrete or discrete. If V complements U, then its restriction V_A complements U_A.

The join is discrete by restricting a separating pair of entourages to A. For the meet, if some nonconstant f belonged to F(U_A) intersect F(V_A), extend it to g in F(V) by Section 1. Any bounded function on B is in F(U_B): partition [0,1] into finitely many intervals of diameter <epsilon and use the resulting finite-partition equivalence. Hence g|B belongs to F(U_B) regardless of the extension. Because U is the disjoint sum, g belongs to F(U): choose the two controlling entourages separately and take their union, with no cross edges. Since f nonconstant, so is g, contradicting that U and V complement each other. Thus the meet of the restrictions is indiscrete by the functional criterion.

The argument also shows that if V is principal then V_A is principal, since the trace of a reflexive transitive generator is reflexive and transitive and generates the restriction. Therefore existence of a principal complement of U implies existence of a principal complement of U_A.

In particular a uniformly discrete summand cannot repair noncomplementability of a remaining summand. The result does not assert that the *other* restriction V_B is a complement of U_B unless U_A is also proximally discrete; the asymmetric role of the two summands in the extension argument is essential.

## 3. Exact reflection and preservation for an arbitrary discrete summand

Now let U_B be the discrete uniformity on B. By Section 2, if U has any complement, then U_A has one. Conversely the published sum theorem for complements gives a complement of U if U_A has one (the discrete uniformity on B has the indiscrete complement). This proves the exact equivalence for complement existence.

Likewise U has a principal complement iff U_A does. Necessity is Section 2. For sufficiency we give a direct principal extension. Assume B nonempty (otherwise trivial) and choose a fixed a in A. Let P_A be a preorder generating a complement of U_A. Define a relation P on X by
  P = P_A union B²
      union ({x in A:x P_A a} × B)
      union (B × {y in A:a P_A y}).
This is reflexive and transitive: compositions within A and within B preserve their respective relations; any path entering B from A and leaving to A has endpoints x P_A a P_A y, already an edge of P_A; mixed compositions entering or leaving B remain in the stated rectangles, since the first set is a P_A-downset and the second a P_A-upset. Thus P is a preorder. Its intersection with an appropriate U-base entourage is the diagonal because U has no cross edges, B is discrete and P_A separates from some U_A-entourage.

For any common lower bound W of U and fil(P), the restriction W|A is a common lower bound of U_A and fil(P_A), hence indiscrete. Therefore every W-entourage contains A². It also contains P, including B² and both directions between a and every b in B. Every ordered pair connects in at most three steps in A² union P. Taking cube roots of W-entourages shows all of them are X². Thus fil(P) complements U.

Consequently any counterexample to m1501 with a nonempty uniformly isolated discrete summand can be restricted to its complementary summand while retaining the counterexample property. This is an exact reduction, not a construction of a counterexample. It does not apply to an arbitrary topologically discrete subset without a uniform partition separating it from the rest. Nor does it determine the number of complements on the whole X; the restriction map need not be injective.

The one-sided extension, restriction and principal extension are written arguments. The elementary mixed-path inequality and preorder construction are checked in ExtensionCore.lean; the full quasi-pseudometric generation theorem, infinite sup and extension argument are not claimed formalized end to end. No marginal count changes.
