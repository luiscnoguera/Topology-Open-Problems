import Mathlib

namespace CharacterAnnihilatorRecovery
open Set

variable {G A T : Type*} [Zero T]

def leftAnn (e : G → A → T) (D : Set G) : Set A :=
  {a | ∀ g ∈ D, e g a = 0}

def rightAnn (e : G → A → T) (B : Set A) : Set G :=
  {g | ∀ a ∈ B, e g a = 0}

theorem annihilator_galois (e : G → A → T) (D : Set G) (B : Set A) :
    D ⊆ rightAnn e B ↔ B ⊆ leftAnn e D := by
  constructor
  · intro h a ha g hg
    exact h hg a ha
  · intro h g hg a ha
    exact h ha g hg

theorem double_ann_contains (e : G → A → T) (B : Set A) :
    B ⊆ leftAnn e (rightAnn e B) := by
  intro a ha g hg
  exact hg a ha

theorem separation_iff_double_ann (e : G → A → T) (B : Set A) :
    leftAnn e (rightAnn e B) = B ↔
      ∀ a ∉ B, ∃ g ∈ rightAnn e B, e g a ≠ 0 := by
  classical
  constructor
  · intro h a ha
    by_contra hn
    apply ha
    rw [← h]
    intro g hg
    by_contra hz
    exact hn ⟨g, hg, hz⟩
  · intro h
    apply Subset.antisymm
    · intro a ha
      by_contra hn
      obtain ⟨g, hg, hz⟩ := h a hn
      exact hz (ha g hg)
    · exact double_ann_contains e B

/-- A cofinal family of omitted-point tests suffices for all tests.
The existence of such subgroups by Zorn and their cocyclic
classification is proved in the accompanying written argument. -/
theorem restricted_kernel_tests (e : G → A → T)
    (family tests : Set (Set A))
    (hcofinal : ∀ B ∈ family, ∀ a ∉ B,
      ∃ M ∈ tests, B ⊆ M ∧ a ∉ M)
    (hrealize : ∀ M ∈ tests, ∃ g : G, {a | e g a = 0} = M) :
    ∀ B ∈ family, leftAnn e (rightAnn e B) = B := by
  intro B hB
  apply (separation_iff_double_ann e B).2
  intro a ha
  obtain ⟨M, hM, hBM, haM⟩ := hcofinal B hB a ha
  obtain ⟨g, hg⟩ := hrealize M hM
  refine ⟨g, ?_, ?_⟩
  · intro b hb
    have hmb : b ∈ M := hBM hb
    rw [← hg] at hmb
    exact hmb
  · intro hzero
    apply haM
    rw [← hg]
    exact hzero

/-- At an inclusion-maximal omitted-point test, any allowed kernel
that contains the test and omits the point must recover it exactly. -/
theorem maximal_kernel_recovery (e : G → A → T)
    (family : Set (Set A)) (M : Set A) (a : A) (g : G)
    (hmax : ∀ N ∈ family, M ⊆ N → a ∉ N → N = M)
    (hker : {x | e g x = 0} ∈ family)
    (hg : g ∈ rightAnn e M) (ha : e g a ≠ 0) :
    {x | e g x = 0} = M := by
  apply hmax _ hker
  · intro b hb
    exact hg b hb
  · exact ha

/-- Matching two evaluation families reduces to a pointwise
pullback identity on the chosen coordinates. -/
theorem pullback_evaluation {H B : Type*}
    (e : G → A → T) (f : H → B → T)
    (u : G → H) (v : B → A)
    (h : ∀ g b, f (u g) b = e g (v b))
    (D : Set G) (b : B) :
    b ∈ leftAnn f (u '' D) ↔ v b ∈ leftAnn e D := by
  constructor
  · intro hb g hg
    rw [← h g b]
    exact hb (u g) ⟨g, hg, rfl⟩
  · intro hb y hy
    obtain ⟨g, hg, rfl⟩ := hy
    rw [h g b]
    exact hb g hg

#print axioms annihilator_galois
#print axioms double_ann_contains
#print axioms separation_iff_double_ann
#print axioms restricted_kernel_tests
#print axioms maximal_kernel_recovery
#print axioms pullback_evaluation
end CharacterAnnihilatorRecovery
