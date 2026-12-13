# P84: dense contact chains and unavoidable compression of countable fibers

**Status:** written ZFC results, not a solution of unrestricted P84.
Base: f9b9fea7437c345a4298008341530a10b2596bb0, verified as the tip of research-p84-priority-strata. This continues P84PriorityStrata.md and P84TransitiveContact.lean. Scope: Chapter 4, Problem 3 (draft marginal 83). No modifications to main, solved count, or detector.

## 1. Counterexample to the proposed transitive-stratum lemma

**Theorem.** There is a continuous closed surjection f:M→Y from a separable ultrametric space to a Hausdorff space with mixed fibers (compact or countable), such that no sequence of closed sets A_i⊂M has both properties:

(T1) the joint foreign-fiber contact, with the diagonal added, is transitive on every noncompact fiber of f restricted to A_i;
(T2) every f-fiber outside the union of the A_i has at most countably many points.

In fact (T1) cannot be replaced even by the weaker requirement that on every noncompact restricted fiber the joint contact is contained in an equivalence relation with compact classes. The same presentation DOES admit a perfect factor with countable induced fibers.

### Horizontal construction

Let X=ω^ω with its bounded standard ultrametric. Enumerate its nonempty basic clopen cylinders W_n, n≥1, without repetition. Inductively place a closed nowhere dense gadget G_n inside W_n, disjoint from all earlier gadgets and of diameter ≤2^(-n). Here G_n is a topological sum of compact blocks T_(n,k), k≥0, with a root b_(n,k) in each block. In T_(n,k) place an ordinary convergent sequence r_(n,k,j)→b_(n,k) and, for k≥1, another sequence l_(n,k,j)→b_(n,k), with all leaves distinct and isolated. No other points are in the block.

Explicit embedding: choose a sufficiently deep clopen cylinder V inside W_n avoiding the finite union of prior closed nowhere dense gadgets. In the next coordinate use k to distinguish the blocks; in the remaining tail use the all-zero sequence for the root and strings of j zeros followed by 1 or 2 and then all zeros for the two sequences (omit the second at k=0). Each compact block is nowhere dense in its cylinder. Their union is closed and nowhere dense in X because these block cylinders form a clopen partition of V, and V is closed. This verifies the inductive placement. Every nonempty open U contains G_n for arbitrarily large n, since it contains infinitely many distinct basic cylinders.

On X identify all the roots b_(n,k) of gadget n to one label y_n. Identify r_(n,k,j) with l_(n,k+1,j) to one distinct leaf label. Make every other point of X a singleton class. Use the quotient topology on Y and write f_0:X→Y.

The restriction of the equivalence to G_n has closed saturations. If a relatively closed H meets a root, all roots are in its saturation and every possible new nonisolated limit is already included. If H meets no root, it contains only finitely many leaves in each compact block; adding their partners adds only finitely many leaves in each block because only the two neighboring blocks contribute partners. Its saturation is therefore relatively closed. Globally, for a convergent sequence x_j in the saturation of a closed H⊂X choose partners v_j∈H. Infinitely many singleton classes give x∈H; unbounded gadget indices allow a subsequence with d(x_j,v_j)→0; a fixed gadget index gives x∈G_n by closedness, and relative closed saturation inside G_n gives the claim. Thus f_0 is closed. All its classes are closed and countable. Distinct classes have disjoint open neighborhoods by metric normality; closedness shrinks these to saturated neighborhoods. Hence Y is Hausdorff.

### Vertical inflation and mixed normalization

Take the Cantor space C=2^ω. In X×C identify (x,c) and (x,d) if they have identical horizontal coordinate x and either c=d or x∈G_n and c,d have the same length-n prefix. Let q_0:X×C→M be the quotient.

The classes of q_0 are compact. To check closed saturation, let (x_j,c_j) converge and choose partners (x_j,d_j) in a closed H. For infinitely many singleton classes the limit is in H. For unbounded indices n_j take n_j→∞ and use the prefix bound to obtain the same limit for the partners. For a fixed n pass to a convergent subsequence of d_j in C and use closedness of G_n and the prefix equality. This proves closedness. Separation of compact classes gives Hausdorffness; perfect-image metrization gives a separable metrizable M. In fact M is ultrametrizable. A saturated open neighborhood of any class in X×C contains a clopen rectangle W×[s] containing the class: at x∈G_m use the defining prefix of length m and compactness of its cylinder, and at a singleton use a basic rectangle. Shrink W to avoid the finite union of G_n for n<|s|, which does not contain x. The rectangle is then saturated, hence its image is clopen in M. A countable clopen basis of the separable metric M gives a compatible ultrametric.

Define f:M→Y by f∘q_0=f_0∘pr_X. The right-hand side is continuous, closed, and onto, since pr_X is perfect. The quotient property gives continuity of f, and for closed H⊂M the image f(H) is the closed image of q_0^(-1)(H) under that composite. Thus f is closed and onto.

Over a singleton label outside the gadgets, the f-fiber is a copy of C. Over a leaf label of gadget n it has 2·2^n points. Over the root label y_n it has 2^n points for each horizontal root b_(n,k), hence is countable but not compact. Noncompactness follows from the continuous horizontal projection p:M→X (which descends from pr_X), because the root set in G_n is infinite closed discrete in X. This is already the mixed normal form; no perfect precomposition is required.

### Obstruction to every useful closed raw-contact stratum

Suppose A⊂M is closed and q_0^(-1)(A) contains an open rectangle U×V, V nonempty. Choose G_n⊂U and c∈V. All points a_k=q_0(b_(n,k),c) and the corresponding left/right leaf lifts with vertical coordinate c are in A. In the restricted fiber over y_n, every pair a_k,a_(k+1) is in joint foreign contact, witnessed by the paired leaves at fixed k and j→∞. These points are distinct and their horizontal images are the infinite discrete root set, so no compact subset of M can contain all of them. The restricted fiber is itself noncompact for the same reason.

Moreover a_0 and a_2 are not in joint contact, even in the full source. Otherwise pairs of foreign points would have horizontal coordinates tending to b_(n,0), b_(n,2). Their distances stay bounded away from zero. Distinct horizontal coordinates with the same f_0-label must belong to a common gadget G_m; only finitely many such m can have sufficiently large diameter. Pass to a fixed m. Closedness and disjointness of the gadgets force m=n. For labels different from y_n, pairs in G_n lie within adjacent blocks (or are horizontally identical), and neighborhoods of b_(n,0),b_(n,2) inside the disjoint clopen blocks exclude all such pairs. Contradiction.

The contact relation on the restricted fiber is nontransitive, and any equivalence containing it puts every a_k in one noncompact class. Consequently for ANY closed stratum meeting (T1), its closed preimage q_0^(-1)(A) has empty interior, and this holds even for the weaker compact-equivalence extension property.

For any countable family of such strata the union of the preimages is meager in X×C. By Kuratowski–Ulam, for comeager many x the vertical section of this union is meager in C. Choose one outside the meager union D=union G_n. Its remaining vertical section is comeager and uncountable by Baire (singletons in C are nowhere dense). Since q_0 is injective on {x}×C, the residual in F_(f_0(x)) is uncountable. This contradicts (T2). □

The construction refutes the proposed automatic closed-stratum lemma for a fixed presentation, even with the relaxed compact-extension condition. It does not refute P84. In particular no assertion is made about all perfect precompositions of this example: the raw-contact property may change under them.

## 2. Direct cuts: quantitative obstruction to preserving the countable fibers

**Theorem (forced merging).** For the very same f, suppose h:M→Z is continuous into a Hausdorff space and h[F_y] is countable for every compact f-fiber. Then for each nonempty open W⊂X there are a nonempty clopen cylinder U⊂W and a finite binary string s with the following property: for every n with G_n⊂U and n≥|s|, and for every horizontal root b_(n,k), at least 2^(n-|s|) distinct points of the noncompact fiber F_(y_n) have one common h-value. In particular no continuous such h can have a uniform finite bound on the cardinalities of its classes on noncompact original fibers.

**Proof.** Write H=h∘q_0. For each finite binary string s put
    B_s={x∈X : H(x,c)=H(x,d) for all c,d∈[s]}.
This is closed: it is the intersection, over c,d∈[s], of the inverse images of the closed diagonal of Z under continuous maps on X. For x∉D, the vertical image H({x}×C) is countable by hypothesis. Its point preimages are closed in C and cover C. By Baire one has nonempty interior, so x∈B_s for some s. Hence X=D ∪ union_s B_s. Given nonempty open W, Baire applied to W and the meager D shows that some B_s has nonempty relative interior in W; choose a basic cylinder U contained in that interior. Infinitely many G_n lie in U, with arbitrarily large n. At each root x=b_(n,k) in one such G_n the cylinder [s] contains exactly 2^(n-|s|) different length-n prefixes. They give distinct q_0 classes, all in the noncompact f-fiber over y_n and all with the same h-value. □

This applies to every perfect factor h=q of f having countably many quotient classes per f-fiber. It rules out the strategy of cutting compact fibers while leaving noncompact countable fibers singleton, or compressing them with a globally bounded finite multiplicity. It does NOT require the entire noncompact fiber to collapse, or force one class to be infinite; the bound is across arbitrarily large gadgets.

### Explicit compatible direct partition on the adversarial presentation

The map p:M→X given by the horizontal projection is continuous, closed and onto: for any closed H⊂M, p(H)=pr_X(q_0^(-1)(H)) is closed. Every p-fiber is compact as the continuous image of a vertical C under q_0. Also f=f_0∘p. Thus p is a perfect factor with countably many p-classes per f-fiber, since f_0 has countable fibers. It collapses whole vertical Cantor copies outside the gadgets; over x∈G_n it merges precisely 2^n original points. Paired leaf lifts with distinct horizontal coordinates are separated BEFORE taking the root limit. No infinite contact chain is imposed. This verifies all three original requirements (compact classes, closed quotient, countable budget) and shows the obstruction is genuinely about the strategy, not the conclusion.

## 3. A direct coordinate criterion

For an arbitrary continuous closed surjection f:M→Y from a metric source to a Hausdorff target, let h:M→Z be continuous with Z Hausdorff. Assume:

(C1) F_y∩h^(-1)({z}) is compact for all y,z;
(C2) h restricted to F_y is closed as a map to h[F_y] for each y;
(C3) h[F_y] is countable for all y.

Identify a,b iff f(a)=f(b) and h(a)=h(b). The classes are compact by (C1), and their number over y equals |h[F_y]|. To prove closed saturation, take a_j→a with partners b_j∈A closed. If infinitely many f(a_j)=f(a), use that h(b_j)=h(a_j)→h(a), and apply (C2) to A∩F_(f(a)). A partner b in A with the desired f and h values exists. Otherwise retain foreign labels. The compact-capture subsequence lemma from P84CompactCapture.lean gives a subsequence b_j→b with f(b)=f(a). Continuity into Hausdorff Z and equality h(a_j)=h(b_j) give h(a)=h(b); closedness gives b∈A. Thus saturation is closed. The quotient is Hausdorff and perfect, hence metrizable, with closed continuous onto countable-to-one induced map to Y. Conversely a desired perfect factor supplies h=q. In mixed form, (C1)-(C2) are automatic on compact fibers and (C3) is automatic on countable fibers: this separates the two actual burdens without requiring h injective on either type.

**Clopen-tree sufficient route.** On an ultrametric M, choose a sequence of clopen partitions and let h(x) be the sequence of cell names, with discrete alphabets and product topology. For a noncompact fiber require the following compact recovery property: whenever x_j in that fiber has codes converging to the code of a point x of that same fiber, there exists a convergent subsequence with limit in the same fiber. This implies (C1) by testing constant-code sequences, and (C2) by sequential closedness in the metric product. On a compact fiber the code tree of finite initial strings is finitely branching (compactness meets only finitely many cells at each level), and every infinite branch is realized by compactness of the nested closed traces. Therefore (C3) on compact fibers is equivalent to absence of a binary splitting subtree of this trace tree: an uncountable compact metric code image contains a Cantor set, which yields recursively incompatible longer prefixes; conversely a binary splitting subtree gives continuum many branches. This criterion allows infinitely many cuts and countable, non-finite code sets, but not an infinite independent binary refinement. It gives a direct sufficient target, not an automatic selection theorem; no necessity of clopen coding for a general perfect factor is claimed.

For the adversarial example, take h=p with horizontal finite-prefix codes on X. Noncompact fibers are discrete in their horizontal root coordinate with finite vertical multiplicities, so the compact recovery condition holds. Compact fibers have a single code. In general a selection of such coordinates remains to be constructed. Section 2 shows why replacing compact recovery by injectivity on the countable fibers is too strong.

## 4. Audit boundary and exact open step

P84CoordinateRecovery.lean states the proposed stratum assertion and the actual compatible compact relation assertion as propositions (not theorems), and contains a proof candidate for closed coordinate saturation. No theorem claiming an unconditional solution is asserted.

Local environment checks: command -v lean and command -v lake returned no path; Node is present, but git ls-remote failed because github.com could not be resolved. The repository was read through the GitHub connector. The detector guide's pinned revision is 16f177aeb6c95e46960547de080a3ec3c0bcb098. No detector run or local independent Lean replay occurred. The mathematical results in this manuscript are written proofs, not kernel-certified declarations.

Replay from a repository checkout using its pinned toolchain:
    export P84_BUILD="$(mktemp -d)"
    lake env bash -c '
      export LEAN_PATH="$P84_BUILD:$LEAN_PATH"
      lean --root=research/P84 -DwarningAsError=true -o "$P84_BUILD/P84CompactCapture.olean" research/P84/P84CompactCapture.lean &&
      lean --root=research/P84 -DwarningAsError=true -o "$P84_BUILD/P84TransitiveContact.olean" research/P84/P84TransitiveContact.lean &&
      lean --root=research/P84 -DwarningAsError=true research/P84/P84CoordinateRecovery.lean
    '
Inspect printed axioms; no sorryAx or extra axioms accepted. The exact input for a future detector attempt is the coordinate-selection goal, not another replay of the already certified transitive-contact theorem.

**Remaining bridge:** construct a continuous coordinate (or a more general compact-class equivalence) with compact recovery on every countable noncompact fiber and countably many codes on every compact fiber, permitting unbounded merging on the countable fibers, from the mixed closed-map hypotheses alone. Neither the automatic transitive-stratum route nor singleton-preserving cuts can deliver it in full generality. No new claim about the unrestricted original P84 is made.
