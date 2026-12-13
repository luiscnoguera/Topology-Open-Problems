# Batch 05: convergence, compact lifts and compact embeddings

Statement identifiers use the chapter/question, not the printed marginal
numbering of the revised edition. Draft source:
[Open Problems in Topology II](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf),
PDF pages 405, 442, 557, 591, 735 and 736 (one-based).
For Chapter 41 also see the [author's printed-layout chapter](https://www.math.sci.ehime-u.ac.jp/~dima/papers/opit2/structure_theory.pdf#page=5).

- **m897:** [Dikranjan–Shakhmatov 2020](https://www.sciencedirect.com/science/article/pii/S016686411930389X)
  give a minimal locally countably compact near-counterexample, not a countably
  compact one. [Hrušák–van Mill–Ramos-García–Shelah](https://arxiv.org/abs/2006.12675)
  show in ZFC that mere countable compactness of a group cannot guarantee a
  nontrivial convergent sequence. Their example is Abelian, hence not minimal by
  the theorem for infinite minimal Abelian groups.
- **m898:** [Galindo–García-Ferreira–Tomita 2009](https://www.jams.jp/scm/contents/e-2009-5/2009-46.pdf)
  Theorem 3.4 and Corollary 3.6 give the scope in the review ledger.
  [Bellini–Rodrigues–Tomita 2021](https://doi.org/10.1016/j.topol.2021.107684)
  provide the consistent bounded-cardinality non-torsion result, not a ZFC
  proof of the whole countably compact branch.
- **m997:** [Glasner–Megrelishvili–Uspenskij, On metrizable enveloping semigroups](https://arxiv.org/abs/math/0606373),
  Israel J. Math. 164 (2008), 317–332, settles the exact question affirmatively.
- **m1125:** [Borwein–Moors, author copy](https://www.math.auckland.ac.nz/~moors/Oldpublications/Problems2.pdf#page=1).
  Their geometric characterization question is about weak Asplund spaces;
  the tested project contract does not bridge to it.
- **m1204:** Write the polynomial algebra as a countable union of compact images
  of X^n × [-m,m]^k (bound the degree, number of variables and coefficients;
  coordinatewise continuity of evaluations gives continuity of the maps).
  Finite products of compact countably tight spaces are countably tight by
  Malykhin (see [Okunev](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc9602/okunev.pdf)),
  as are their Hausdorff continuous images (closed maps preserve tightness).
  An ordinal embedding into that algebra puts uncountably many indices below
  ω₁ in a single compact piece. That piece contains the top point and
  contradicts countable tightness there. This includes continuous linear
  functionals, since continuity at zero for the pointwise topology forces a
  linear functional to factor through finitely many evaluations. The original
  allows arbitrary continuous functions on C_p(X).
- **m1580:** Call d:Y²→[0,1] a gap if it is symmetric, vanishes exactly on the
  diagonal and d(y,Y\\U)>0 for every open U containing y. A compact-lift (GMT)
  sequence-covering π-image has the following exact certificate: a gap for
  which every sequence-set S (including its limit) has finite closed covers of
  arbitrarily small d-diameter. Necessity: take the truncated distance between
  fibers; cover a compact lift of S by finitely many closed small-diameter
  fragments, and project. For sufficiency, for each S take finite closed
  d-mesh <2^-n covers. Use the chart of codes whose selected closed sets have
  nonempty common intersection. The chart is closed in the product of the
  finite label sets by the finite intersection property; the decoded point is
  unique by the diameter bound and every point of S is decoded. Agreement in
  coordinate n implies d-deviation <2^-n, so the first-disagreement ultrametric
  gives a uniform π lower bound from y to Y\\U, independent of S. Take the
  metric disjoint sum with bounded chart metrics and include singleton charts.
  This has all the requested GMT lifts, and for sequential Y it is quotient
  (the proof of the Lean lemma works with just compact lifts of convergent
  sequence-sets). Compare the [point-star cover formulation](https://euclid.matf.bg.ac.rs/index.php/vesnik/article/download/mv071207/pdf/796)
  of Xia. Do not conflate it with the stronger Siwiec termwise lift.
- **m1581–m1582:** Partition [0,1] into three disjoint dense sets D_i and let
  P_i=[0,1]\\D_i, with their relative metric topologies. The projection from the
  disjoint sum of the P_i has fibers of size two and is quotient: the two
  charts containing x cover [0,1], so their relative neighborhoods at x
  together give an actual neighborhood. Each convergent sequence-set compactly
  lifts by assigning each term to one of the two charts containing the limit
  and putting a copy of the limit in both charts. But [0,1] has no compact lift
  under this map: its compact lifts would give a cover by three closed
  nowhere-dense sets. This is a regression against transferring the P82 compact
  prescription to the same point-finite image cover, not an obstruction to
  using the identity presentation of [0,1]. The stronger Siwiec hypothesis
  would instead force relative interiors of the point-finite rows to cover
  each metrizable compact subset, by cycling through obstructions at any point
  of failure.
  The [Tanaka 2004 chapter](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1370-12.pdf),
  pp. 120–121, states the Hausdorff (not necessarily regular) version is
  negative by Chen 1999. Chen 2003
  ([DOI](https://doi.org/10.1090/S0002-9939-02-06768-0)) supplies a related
  σ′-set-dependent regular quotient s-image, not a verified compact-fiber
  input; cf. [Ge and Lin](https://topology.nipissingu.ca/tp/reprints/v31/tp31117.pdf#page=6).
  Their scopes must not be combined.

[Lean replay](CompactCoverQuotient.lean) passed independently with the standard
axioms only. Detector pin 16f177a abstained on the composed closed-image goal;
the search-free proof uses `IsCompact.isClosed ((hL.inter_right hC).image hf)`.
