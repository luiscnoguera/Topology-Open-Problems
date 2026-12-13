# m1485 — Q3.8: a normal space with Dowker square in ZFC

**External published answer.** Affirmative in ZFC: Rudin's Dowker space has normal square by Szeptycki (2010), and its square is not countably paracompact.

Chapter 63, draft p.680; [original question](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=690).

P. J. Szeptycki, *Normality in products with a countable factor*, Topology and its Applications (2010), [publisher abstract](https://www.sciencedirect.com/science/article/pii/S0166864110000805), explicitly states that the square of Rudin's ZFC Dowker space X is normal. For any fixed x in X, X×{x} is a closed copy of X in X², since X is Hausdorff. Countable paracompactness is inherited by closed subspaces (extend any countable relatively open cover to an ambient open cover by adding the open complement, then restrict a locally finite open refinement). Thus X² cannot be countably paracompact. It is normal and not countably paracompact, hence Dowker. This answers Q3.8 in ZFC with the same example that answers Q3.11. The key existence and normality are published; no novelty claim.

No new Lean certification claimed.
