# Rectangular certificates for test-space equivalence (P56 and P57)

## Scope and status

D. N. Georgiou, S. D. Iliadis and F. Mynard, *Function space topologies*, in E. Pearl (ed.), Open Problems in Topology II (2007), pp. 15–22. Printed p.16 Problem 3 (marginal 56) asks for a characterization of the spaces X whose singleton class is equivalent to a given class of spaces. Printed p.17 Problem 4 (marginal 57) asks this for the class of all spaces. The [printed edition](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf), PDF indices 27–29, fixes these locators and the definition of equivalence: both splitting and admissibility must agree for EVERY topology on C(Y,Z), with Y,Z fixed. No separation assumptions. We give a set-theoretic rectangular-certificate characterization, not a classification by familiar named classes of spaces. Both directions are proved, including empty spaces. It is a candidate complete answer in the certificate sense; independent review and novelty verification remain pending. No claim that this is the intended simplest characterization.

## 1. Input and elementary test

Fix arbitrary spaces Y,Z. Put M=C(Y,Z), a set. For open V in Y and W in Z let
R(V,W) = {g in M : g[V] is contained in W}.
For f in M let I_f consist of pairs (y,W) with y in Y, W open in Z and f(y) in W. All neighborhoods V below are OPEN and contain the specified y.

An M-labelled partition E of a space T is a family (E_g : g in M) of pairwise disjoint subsets with union T; empty parts are allowed. Write E(H)=union of E_g for g in H, for H a subset of M. Define the rectangular condition (RC) by:
for each f in M, each x in E_f and each (y,W) in I_f, some neighborhood V of y satisfies x in int_T E(R(V,W)).

Lemma 1. The function (x,y) -> f(y) for x in E_f is jointly continuous exactly when RC holds.
Proof. At (x,y) in the inverse image of W, an open product neighborhood A x V is contained in that inverse image exactly when A is contained in E(R(V,W)). This is precisely the interior test. This also proves the assertion when the product is empty. Every jointly continuous map has continuous sections and thus supplies such a partition. Conversely every label is already in M.

## 2. Splitting: extract a one-point certificate and iterate it

For B subset M define D(B) by the following set-only rule. A point f belongs to D(B) if there is a simultaneous choice of open neighborhoods V_i of y for every i=(y,W) in I_f, such that
    B intersect R(V_i1,W_i1) intersect ... intersect R(V_in,W_in) is nonempty
for every finite list of indices (including the empty list).
The simultaneous choice is essential; finite choices made independently are not the assertion.

For a space T define D_T(B) as B together with every f for which some RC partition E of T has E_f intersect closure_T(E(B)) nonempty. For a class A use D_A(B)=union of D_T(B) over T in A, together with B. This is a set: membership is a predicate on M. In particular the empty class yields the identity operator.

All these operators are extensive and monotone. For D, extensivity uses V_i=f^{-1}(W) when f belongs to B. Also D(empty)=empty. For any T, D_T(B) is contained in D(B): at a closure witness x choose V_i by RC. The finite intersection of the resulting interiors is a neighborhood of x meeting E(B); its label witnesses the finite intersection. The case f in B follows from extensivity.

Lemma 2 (exact prime-space realization). If f belongs to D(B), take a new point * and the disjoint union P=B union {*}. Make each element of B isolated, and give * basic neighborhoods {* } union (B intersect the finitely many chosen blocks). All such traces on B are nonempty and are closed under finite intersection, so this defines a topology and * belongs to closure_P(B). Label b by b and * by f (even if f belongs to B these are distinct points). At an isolated b, RC follows from continuity of b. At * the neighborhood with the single i-th block verifies RC, provided f belongs to that block. If the chosen V_i does not already have f[V_i] contained in W, replace it by V_i intersect f^{-1}(W). This enlarges R(V_i,W), so preserves the finite-intersection condition and ensures f belongs to every chosen block. The labelled prime space therefore realizes f in D_P(B). Consequently D equals D_all, with no size bound on auxiliary spaces needed. The constructed P has size at most |M|+1 and need not be Hausdorff.

Lemma 3 (closed-set test). A subset B is closed in the greatest A-splitting topology exactly when D_A(B)=B.
Proof. By the definition of splitting, the greatest splitting topology consists of precisely the subsets whose inverse images under all RC partitions from spaces in A are open: these sets form a topology and every topology with the splitting property is contained in it. Taking complements, B is closed iff E(B) is closed for every such partition. This is equivalent to every label of every point in closure(E(B)) lying in B. That is the stated fixed-point condition. For all spaces replace D_A by D using Lemma 2.

For any one of these operators L define its saturation L^infty(B) by B_0=B, B_(alpha+1)=L(B_alpha), and B_lambda=union of B_alpha for alpha<lambda at limit ordinals. For kappa=max(aleph_0,|M|), the chain stabilizes before kappa^+: otherwise selecting an element of each strict successor difference would inject kappa^+ into M. Once equality occurs, all later stages are equal. By transfinite induction the stabilized set is contained in every fixed point containing B, and is itself such a fixed point. Lemma 3 identifies it with the topological closure of B. This gives an explicit rectangular FIP algorithm for the closure in the greatest unrestricted splitting topology. It does not use a topology on M, a convergence structure on M or a quantifier over all auxiliary spaces in its input. We do not count P53 separately: the link to topological modification of continuous convergence is classical and printed in the book.

In particular X detects splitting for all spaces if and only if
(S) for every B subset M, D(B) is contained in D_X^infty(B).
Indeed D_X<=D, and if (S) holds every D_X-fixed set is D-fixed. Conversely equality of the greatest splitting topologies implies equality of their closures, giving (S). Equality of the greatest topologies is equivalent to equality of the splitting predicates on ALL topologies t, since t is splitting for a class iff it is contained in that class's greatest splitting topology.

## 3. Admissibility: reduction to a single nonisolated point

A centered filter at f means a proper filter F of subsets of M all of whose members contain f. Call it bad if some (y,W) in I_f has R(V,W) not in F for every open neighborhood V of y.

Define the following explicit property of X:
(A) For every f and every bad centered filter F at f, there exists an M-labelled partition E of X such that
* E_g is open for every g != f;
* E(H) is open for every H in F;
* for some x in E_f and some (y',W') in I_f, every open V' containing y' has x outside int_X E(R(V',W')).

Lemma 4. X detects admissibility for all spaces iff (A) holds.

Proof. A topology t on M is admissible iff evaluation on (M,t) x Y is continuous: necessity uses the identity map, sufficiency uses composition with h x id_Y for every continuous h into (M,t). At (f,y), evaluation continuity for W is equivalent to R(V,W) belonging to the neighborhood filter N_t(f) for some V. Thus failure is exactly a bad centered filter N_t(f).

For any bad centered filter F at f, define t_F on M by declaring every subset not containing f open, and a subset containing f open iff it belongs to F. This is a topology: arbitrary unions containing f have a member in F and finite intersections containing f are in F. Its neighborhood filter at f is F, while every other point is isolated. It is not admissible. If X detects admissibility, a continuous map h:X->(M,t_F) has a noncontinuous uncurried map. Its label partition has the first two properties of (A). Failure of RC cannot be at a label g != f, since that cell is open and g is continuous, so it has exactly the third property.

Conversely suppose (A) and t is not admissible. Choose f with F=N_t(f) bad. Then t is contained in t_F: any t-open set containing f belongs to F, all others are t_F-open. The first two properties imply the partition map h:X->(M,t_F) is continuous (unions of the open singleton cells handle subsets omitting f). Hence it is continuous into (M,t). The last property and Lemma 1 make its uncurried map noncontinuous, proving t not X-admissible. Every admissible topology is automatically X-admissible. This proves both implications.

## 4. P57 — characterization

For arbitrary fixed Y and Z, the spaces X asked for in printed Problem 4 are EXACTLY those satisfying (S) and (A). This is a necessary and sufficient condition using only subsets of the set of continuous maps determined by Y,Z, rectangles determined by their open sets, filters of subsets of that set, and interiors/closures of labelled partitions in X. In particular it eliminates all quantification over topologies on M and over other parameter spaces. The splitting part requires closure under iteration, not equality of the first steps. The admissibility part cannot be replaced by equality of greatest splitting topologies.

Example: Y is a one-point space and Z is the two-point Sierpinski space with open singleton {1}. Then M identifies with Z, and X is a universal test space exactly when X has an open set whose complement is not open. For splitting, every label map with open 1-fiber is joint-continuous; its 0-fiber need not be open precisely under that condition. Then the greatest X-splitting topology is exactly the Sierpinski topology, rather than discrete. For admissibility, a topology on M is admissible iff {1} is open. There are only two bad topologies, indiscrete and opposite Sierpinski. For both, the partition with 0-fiber a nonclopen open set witnesses nonadmissibility. If all open sets of X are closed, the opposite Sierpinski topology is X-admissible though not admissible. This also tests the degenerate empty space. The result is a concrete subclass classification, not an assumption in the general proof.

## 5. P56 — arbitrary given class

For any class A and any M-labelled partition E of T, define its open profile
    Q(E)={H subset M : E(H) is open in T}.
Since inverse images under the partition map preserve all unions and finite intersections, Q(E) is a topology on M; it is computed from the opens of T, not chosen arbitrarily. Call the profile a bad profile if it has a representing partition failing RC. Retain only profiles of bad partitions, even when the same profile has a good representative. The family P_A of bad profiles from T in A is a subset of the set of families of subsets of M. For singleton X write P_X.

Define two criteria:
(S_A) for all B subset M, D_X(B) subset D_A^infty(B) and D_A(B) subset D_X^infty(B).
(A_A) for every Q in P_X there is Q' in P_A with Q subset Q', and for every Q' in P_A there is Q in P_X with Q' subset Q.

Theorem. For arbitrary given A, {X} and A are equivalent exactly when (S_A) and (A_A) hold.

Proof. By Lemma 3, (S_A) is equivalent to equality of the fixed-point families of D_X,D_A: each inclusion implies that a fixed point on one side is a fixed point on the other. Conversely equal fixed-point families give equal saturations, which contain both first steps. Hence (S_A) is precisely splitting equivalence.

A topology t fails A-admissibility iff it is contained in some Q in P_A. In fact a continuous partition map into (M,t) means exactly t subset Q(E); failure of joint continuity is exactly failure of RC. The same holds for X. Therefore (A_A) is sufficient for equality of the two failure predicates for every t. Necessity: take t=Q for a bad profile on one side. Since t itself is a topology and fails admissibility on that side, equivalence supplies a bad profile above it on the other. Do this in each direction. This proves the theorem, with no existence assumptions on the given class. Only its partitions, their open unions and their rectangular tests occur in the criteria; no universal quantification over arbitrary topologies on M remains. For the class of all spaces, the sharper reduction of Section 3 avoids enumerating its profiles entirely.

## 6. Edge cases, transfer and limitations

If M is empty, the only topology is admissible and splitting, there are no f or bad partitions, and the criteria are vacuous. If Y is empty then M is a singleton and all rectangular conditions are vacuous. If Z is empty and Y nonempty then M is empty. For X empty, D_X is the identity and there are no bad profiles, so the exact criterion says all topologies must be splitting and admissible (or the corresponding predicates for the given class); there is no implicit nonemptiness. No compactness, separation, metrizability, or countability hypothesis was imported.

P29's witness-recovery principle is applied via Lemma 2: finite constraints generate an actual prime-space label witness rather than merely a necessary condition. P62–P63's universal detector logic is applied via Lemma 4: every failure has a centered-filter detector; preservation is proved by the inclusion t subset t_F. P1012's iteration mechanism transfers as monotone extensive saturation, with a new cardinal stabilization proof, not an assumption that two steps suffice. These are adaptations of demonstrated methods, not applications of their topology-specific conclusions with missing hypotheses. No conjecture or unresolved extension from P1144 or Q5.6 is used. The exact proof is written; no new Lean declaration has been compiled.

## 7. Literature boundary

Georgiou, Iliadis and Papadopoulos, *Topologies on function spaces*, Zap. Nauchn. Sem. POMI 208 (1993), 82–97; J. Math. Sci. 81 (1996), 2506–2514, [primary record](https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=5830&wshow=paper), introduces the equivalent-class question in its Introduction (problem (5)), proves existence of a one-space representative (Theorem 3, Corollary 4), and shows that the class of all spaces is equivalent to a class of T1 spaces with at most one nonisolated point. Existence and prime test spaces are thus prior art, not claimed here. The printed book already states the convergence-class characterization and the greatest-splitting facts. Georgiou and Iliadis, *On the greatest splitting topology*, Topology Appl. (2008), [publisher record](https://www.sciencedirect.com/science/article/pii/S0166864108002162), treats the intersection of admissible topologies and examples. Their *On the compact-open and admissible topologies* (2009), [publisher record](https://www.sciencedirect.com/science/article/pii/S0166864109000844), also addresses this intersection. Georgiou, *Topologies on function spaces and hyperspaces*, [publisher record](https://www.polipapers.upv.es/index.php/AGT/article/view/1794), extends class equivalence. These sources were checked for the matching question and related results; the search is not exhaustive. The contribution recorded here is the explicit two-part necessary-and-sufficient rectangular test, not the already-known existence of universal spaces or the topological modification itself. The general characterization is a certificate reformulation rather than a named-space taxonomy; whether it meets the authors' intended strength and whether it is already implicit in another source require independent review. Do not promote to Our solutions until reviewed.
