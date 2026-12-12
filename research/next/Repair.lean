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

theorem recoverPair {X : Type} {A B : Set X}
    (h : A.Nonempty ∧ B.Nonempty) (sub : A ⊆ B) : (A ∩ B).Nonempty :=
  recoverCommon h.1 sub

theorem transportOpen {X : Type} {weak original : TopologicalSpace X} {U : Set X}
    (h : @IsOpen X weak U) (le : original ≤ weak) : @IsOpen X original U :=
  le U h

#print axioms recoverPair
#print axioms transportOpen
