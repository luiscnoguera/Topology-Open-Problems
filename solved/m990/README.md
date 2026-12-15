# m990 — Reflexive and Asplund triviality without the interval group

Chapter 43, Question 6.14, [draft PDF page 440](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=440).

**Answer: affirmative in both variants (literature-only).** Let L be the Lelek fan and G=Homeo(L) with the compact-open topology. Ben Yaacov and Tsankov, [arXiv:1312.7757](https://arxiv.org/abs/1312.7757), immediately after Corollary 4.10, explicitly answer the corresponding reflexive-triviality question in Recent Progress in General Topology III using this group. They use Bartošová–Kwiatkowska, [Lelek fan from a projective Fraïssé limit](https://arxiv.org/abs/1312.7514), Fund. Math. 231 (2015), 57–79, for the totally disconnected Polish group and its Roelcke-precompactness. Ibarlucía, [The dynamical hierarchy for Roelcke precompact Polish groups](https://arxiv.org/abs/1405.4613), Corollary 4.16, explicitly establishes the stronger SUC-triviality for the same group. His Theorem 2.9 gives WAP(G)=Asp(G)=SUC(G). All matrix coefficients of continuous Asplund representations are constant, which forces those representations to be trivial by Hahn–Banach. Reflexive spaces are Asplund.

G is nontrivial, for instance by homogeneity of the endpoint set of the fan. It is Polish as the homeomorphism group of a compact metric space. It cannot contain a topological copy of Homeo_+([0,1]): the latter is nontrivial and path-connected, using the path f_t=(1-t)id+t f of increasing interval homeomorphisms, whereas every connected subset of G is a singleton.

This is a reconstruction of the published answer and strengthening, credited to the authors above. No local Lean proof or novelty is claimed, and no project resolution is counted.
