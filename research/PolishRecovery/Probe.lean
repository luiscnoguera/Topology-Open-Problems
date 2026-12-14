import Mathlib
open Set Topology
theorem polishTailProbe (f : ℕ → ℕ) (n : ℕ) :
    IsClosed {g : ℕ → ℕ | f n + 1 ≤ g n} := by
  show_term bridge_discover
#print axioms polishTailProbe
