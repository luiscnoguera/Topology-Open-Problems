import Mathlib
open Set
theorem compactClosedCore {X : Type*} [TopologicalSpace X]
    (C S : Set X) (hC : IsCompact C) (hS : IsClosed S) (hs : S ⊆ C) :
    IsCompact S := by
  show_term bridge_discover
#print axioms compactClosedCore

theorem compactClosedCut {X : Type*} [TopologicalSpace X]
    (C U : Set X) (hC : IsCompact C) (hU : IsOpen U) :
    IsCompact (C \ U) := by
  show_term bridge_discover
#print axioms compactClosedCut
