# Batch 004 — transfers, not extra pending lemmas

Edition: August 2006 full prepublication, PDF one-based pages in batch-004.tsv. No final printed-edition identification is asserted for the apparent typo at m204.

## Moving-off property: m187 and m199
On the common class of locally compact T4 spaces, Ch. 8 Theorems 36–37 relate the moving-off property (MOP), the relevant game and Baireness of C_k(X); the winning strategy for the appropriate player corresponds to paracompactness. Thus a locally compact normal nonparacompact MOP witness produces the undetermined games in both m187 and m199, and the game witness supplies those conditions conversely. Keep both original questions in a single dependency component. This is a transfer between original questions, not a newly isolated independent sufficient lemma. The topological game in m184 is different; no implication without extra work.

## Tactic hierarchy: m204–206
The draft of m204 literally repeats (k+1)-tactic in both the positive and negative conditions. Do not silently repair a book question. If printed m204 is the intended strict hierarchy (winning (k+1)-tactic but no winning k-tactic for each k), take the disjoint topological sum of examples X_k. A winning strategy for TWO in the relevant open-set game can choose a component meeting the first open move, then play in that component, using its winning strategy on the restricted initial open set. Any winning k-tactic on the sum restricts to a winning k-tactic on X_k because all moves can be kept in that open component. This would produce a winner with no finite tactic. Check the game conventions of m205 and m206 and the printed m204 before promoting the route. Neither is counted as direct coverage.

## Adaptive and nonadaptive selection
The first missing step for a positive m194 route is changing fixed sequences of legal n-covers into an adaptive tree of n-covers with a branch eventually covering each point. ProbeAdaptiveGamma.lean encodes this step. It is not identified with the dense-set games of m180/m181 or the dense omega-cover game m190: legal moves and payoff predicates differ. No pending lemma ID issued merely by renaming the original implication.

## Literature bypass
m214: Peng, Trans. AMS 376 (2023), 1199–1229, Th.23, gives Ufin(O,Gamma) => Sfin(Gamma,Omega); explicit proof also in Tsaban, Canadian Math. Bull. 67 (2024), Th.3.2, https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/selection-principles-and-proofs-from-the-book/DFC0D0C6C71EB4AAD4147190FB8D6A8D . Ready for assembly; no new proving task.
m213: Peng CH counterexample in sets of reals, see https://gfs.fields.utoronto.ca/talks/Scheepers-conjecture-and-Scheepers-Diagram . Record relative refutation of universal implication; not an unconditional ZFC counterexample. Keep separate until exact formulation and desired resolution standard audited.
