import Mathlib
open Set Topology
theorem branchOrderProbe {O : Type*} [PartialOrder O] {a b : O}
    (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  show_term bridge_discover
#print axioms branchOrderProbe
