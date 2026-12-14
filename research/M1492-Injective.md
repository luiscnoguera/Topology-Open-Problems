# m1492 — Exact orbit classification for injective maps

Luis Noguera research program. Chapter 63 Q4.2, draft p. 682 (PDF page 692). Written ZFC extension of the bijective classification stated on pp. 681–682 of the book. [Original](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=691). The full question also includes noninjective maps; this is not a full marginal closure.

**Theorem.** Let X be nonempty and T:X→X injective. Put K = intersection of T^n[X] over all natural n and R = X minus T[X]. Then T admits a compact metrizable realization iff (i) K is nonempty and T|K admits a compact metrizable homeomorphism realization, and (ii) |R| is finite (possibly zero), countably infinite, or continuum. Condition (i) is an orbit-multiplicity criterion by the bijective theorem of the book (reference [16] therein), not an extra unknown topology on X.

Necessity: Under such a topology T[X] is compact and closed. R is open in a compact metrizable space, hence is Polish and is either countable or of continuum cardinality by the perfect set theorem. The decreasing nonempty compact sets T^n[X] have nonempty compact intersection. Injectivity shows T[K]=K: for y in K, its unique preimage belongs to every T^n[X], since y belongs to T^(n+1)[X]. A continuous bijection of the compact Hausdorff K is a homeomorphism.

For sufficiency choose the given topology on K, and write S=T|K. Every x outside K has a unique expression T^n(r) for r in R. Indeed choose the least positive m with x not in T^m[X]; then x has a unique preimage r under T^(m-1), and r cannot belong to T[X]. Distinct roots and levels give distinct points: cancel the smaller number of iterates using injectivity, and unequal levels would give a root in T[X].

If R is empty the conclusion already holds. Otherwise choose a compact L subset [0,1] of cardinal |R| and a bijection r→l_r (finite set, convergent sequence with limit, or Cantor set). Fix p in K. In the compact metrizable space K × [0,1]^2 define
    Y = {(q,0,0): q in K} ∪
        union over n>=0 of {(S^n(p), 1/(n+1), l/(n+1)): l in L}.
Each positive layer is compact. Y is closed: a convergent sequence in Y with positive limiting height is eventually in a fixed layer, because the possible heights have only 0 as an accumulation point. A limit of height 0 has last coordinate 0 by the inequality 0<=v<=h, hence belongs to the core. Thus Y is compact metrizable. The continuous ambient map
    F(q,h,v) = (S(q), h/(1+h), v/(1+h))
preserves Y, sends the n-th layer to the (n+1)-st with unchanged l, and acts as S on the core. The bijection sending q∈K to (q,0,0) and T^n(r) to (S^n(p),1/(n+1),l_r/(n+1)) conjugates T to F|Y. Pull back the topology. QED.

Empty X has the empty compact metric realization and is handled separately.

**Contribution.** The book's bijection classification is credited explicitly. The extension to one-sided orbits is the compact-layer construction above; no historical novelty is asserted. It does not settle the noninjective case. The independent numerical criterion in M1492-OrbitCriterion.md covers all maps but is still under review for its mathematical informativeness.

**Audit.** The earlier m1492 audit [49186721077](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49186721077) passed four declarations at 7e4c1a0bc337bbac8e06ba9a0f6c641173a93f11, with only propext, Classical.choice and Quot.sound. That audit does not certify this new theorem. See the separate new Lean file and its own workflow.
