import Mathlib
open Set Topology
theorem gridProbe {A : Type*} [DecidableEq A] (S T : Finset A)
    (h : S ⊆ T) (hc : T.card ≤ S.card) : S = T := by
  show_term bridge_discover
#print axioms gridProbe
