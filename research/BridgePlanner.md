# Bridge planner: provenance and minimal outstanding obligations

Run `node research/BridgePlanner.mjs`. This complements the statement reader rather than promoting its matches to theorems. A card records hypotheses, a conclusion, and its proof source. Grounding binds the same object throughout a card (e.g. an observed fiber condition belongs to the map used in the proof), and the output is a directed tree of applications with source links. The caller must establish input facts independently. The current planner has nine cards in three families, not a general prover or a Lean check.

## What changed

- An established premise can discharge an obligation. An explicit assumption yields a conditional result. A reported claim remains an obligation, and a refuted one blocks that route. Opposite established conclusions in the supported signed predicate are reported as inconsistent.
- The planner returns an antichain of outstanding premise sets: it drops a route if another uses a subset of both its unresolved obligations and its explicit assumptions. Minimality is relative to the finite grounded catalogue and the list of allowable proof obligations, not to mathematics at large.
- Q8 with its original hypotheses and Woodin's axiom still unresolved: alternatives currently include Lindelöf triples, a countable set of oversized fibers, or Rosenthalness. None is inferred just from the axiom or from the given projection.
- For P92 the two distinct remaining obligations are finite fiber boundaries and the one-point lifting condition for all convergent sequences. Open and closed does not satisfy either card by spelling alone. The planner only lists candidates, independent of the other model's ongoing work.

## Adversarial topological check on the positive Q8 routes

The first two Q8 alternatives above are sufficient, not necessary, even together as a disjunction. Let D be the split interval, with projected point p:D→[0,1] and two points x^-<x^+ over each interior x. Set X=D×[0,1], with given projection q(d,t)=p(d). The space is perfect: D is perfectly normal, so its open sets are F_sigma. For any open U in the product, choose the countable family of basic intervals V in the second coordinate and write U as a union of O_V×V, with O_V the union of all open O in D such that O×V⊂U. These rectangles are F_sigma, and they cover U. All q-fibers are metrizable, uncountably many have size greater than two, yet (d,t)↦(p(d),t) is at most two-to-one.

Moreover, T(q), the space of distinct ordered triples in one q-fiber, is not Lindelöf. Consider the triples
((x^+,0),(x^-,0),(x^+,1)), for 0<x<1. They are isolated within this family by restricting the first point to the right of the gap and the second to the left. The family is closed in T(q): impose heights 0,0,1, equality of the first and third D-coordinates, and that the first D-coordinate is greater than or equal to the second. These are closed conditions (the order relation in a linearly ordered space is closed). The common q-value and distinct first and second points then force the displayed pair of adjacent copies. Hence the family is an uncountable closed discrete subspace. Losing either sufficient card is not grounds for declaring the target false. The stronger exact condition remains the special countable cover by observable opens, not Lindelöfness of the whole triple space.

## Tests and limits

397 checks: 128 P83 scoped Boolean patterns checked against a direct oracle, 256 synthetic proof graphs checked against brute force over every subset of allowable premises, and 13 targeted scope, provenance, contradiction and alternatives checks for Q8 and P92. The synthetic graphs are not solved topology problems. The main remaining engineering bottleneck is independent verification of incoming facts and theorem instantiation, not increasing the number of text matches. A rule, unlike a proof checker, depends on the correctness and scope of its cited mathematical source.
