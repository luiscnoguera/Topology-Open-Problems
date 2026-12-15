import Mathlib

namespace GalwayObserverRecovery
open Set

theorem reverse_pair {X : Type*} (H : Set X → Set X → Set X)
    (P : Set X → Set X → Prop)
    (hmono : ∀ A B C D, P A B → P C D → A ⊆ C → D ⊆ B → H A B ⊆ H C D)
    (hsym : ∀ A B, P A B → Disjoint (H A B) (H B A))
    (x y : X) (E F : Set X)
    (hx : x ∈ F) (hy : y ∈ E)
    (h1 : P {x} E) (h2 : P F {y}) :
    Disjoint (H {x} E) (H {y} F) := by
  apply (hsym F {y} h2).mono_left
  apply hmono _ _ _ _ h1 h2
  · exact singleton_subset_iff.mpr hx
  · exact singleton_subset_iff.mpr hy

def recoverUnion {X : Type*} (psi : X → Set X → Set X)
    (C D : Set X) : Set X :=
  {z | ∃ x ∈ C, ∃ U : Set X, x ∈ U ∧ U ⊆ Dᶜ ∧ z ∈ psi x U}

theorem recover_mono {X : Type*} (psi : X → Set X → Set X)
    (C D C' D' : Set X) (hC : C ⊆ C') (hD : D' ⊆ D) :
    recoverUnion psi C D ⊆ recoverUnion psi C' D' := by
  rintro z ⟨x, hx, U, hxU, hUD, hz⟩
  exact ⟨x, hC hx, U, hxU, hUD.trans (compl_subset_compl.mpr hD), hz⟩

theorem recover_disjoint {X : Type*} (psi : X → Set X → Set X)
    (h : ∀ x y U V, x ∉ V → y ∉ U → Disjoint (psi x U) (psi y V))
    (C D : Set X) :
    Disjoint (recoverUnion psi C D) (recoverUnion psi D C) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, U, _hxU, hUD, hz⟩ ⟨y, hy, V, _hyV, hVC, hz'⟩
  have hxn : x ∉ V := fun hmem => (hVC hmem) hx
  have hyn : y ∉ U := fun hmem => (hUD hmem) hy
  exact Set.disjoint_left.mp (h x y U V hxn hyn) hz hz'

theorem anchor_tail {X : Type*} (F : ℕ → Set X)
    (hF : Antitone F) (A : ℕ → Finset X)
    (hA : ∀ n, (↑(A n) : Set X) ⊆ F n)
    (m : ℕ) :
    (⋃ n ≥ m, (↑(A n) : Set X)) ⊆ F m := by
  intro x hx
  simp only [Set.mem_iUnion, Finset.mem_coe] at hx
  obtain ⟨n, hn, ha⟩ := hx
  exact hF hn (hA n ha)

theorem finite_anchor_exclusion {X : Type*} [DecidableEq X]
    (F : ℕ → Set X) (A : ℕ → Finset X)
    (hA : ∀ n, (↑(A n) : Set X) ⊆ F n)
    (hF : Antitone F) (j : ℕ) :
    (⋃ n, (↑(A n) : Set X)) \ F j ⊆
      ↑((Finset.range j).biUnion A) := by
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx.1
  have hlt : n < j := by
    by_contra h
    exact hx.2 (hF (Nat.le_of_not_gt h) (hA n hn))
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hlt, hn⟩

#print axioms reverse_pair
#print axioms recover_mono
#print axioms recover_disjoint
#print axioms anchor_tail
#print axioms finite_anchor_exclusion

end GalwayObserverRecovery
