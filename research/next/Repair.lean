import Mathlib
open Set

-- Replay of the return step, with closedness explicit.
theorem recoverLabel {X : Type} [TopologicalSpace X] {x : X} {L : Set X}
    (hx : x ∈ closure L) (hc : IsClosed L) : x ∈ L :=
  hc.closure_eq ▸ hx

-- A test satisfied on an entire set survives selection from the first test.
theorem recoverCommon {X : Type} {A B : Set X}
    (h : A.Nonempty) (sub : A ⊆ B) : (A ∩ B).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx,sub hx⟩

-- Two independent witnesses fail even on Bool.
theorem separateCommon :
    (∃ b : Bool, b = true) ∧ (∃ b : Bool, b = false) ∧
    ¬ ∃ b : Bool, b = true ∧ b = false := by decide

#print axioms recoverLabel
#print axioms recoverCommon
#print axioms separateCommon
