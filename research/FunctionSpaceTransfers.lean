import Mathlib

namespace FunctionSpaceTransfers
open Set

def activate {X : Type*} (s : X → X) (U : Set X) : Set X :=
  {x | x ∈ U ∧ s x ∈ U}

theorem activation_mono {X : Type*} (s : X → X) {U V : Set X}
    (h : U ⊆ V) : activate s U ⊆ activate s V := by
  intro x hx
  exact ⟨h hx.1, h hx.2⟩

theorem activation_directed_union {X I : Type*} (s : X → X) (U : I → Set X)
    (hd : ∀ i j, ∃ k, U i ⊆ U k ∧ U j ⊆ U k) :
    activate s (⋃ i, U i) = ⋃ i, activate s (U i) := by
  ext x
  constructor
  · intro hx
    change x ∈ (⋃ i, U i) ∧ s x ∈ (⋃ i, U i) at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨k, hki, hkj⟩ := hd i j
    exact Set.mem_iUnion.mpr ⟨k, ⟨hki hi, hkj hj⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨Set.mem_iUnion.mpr ⟨i, hi.1⟩, Set.mem_iUnion.mpr ⟨i, hi.2⟩⟩

theorem closed_slice_open {P : Type*} [TopologicalSpace P] {D O : Set P}
    (hD : IsClosed D) (hO : IsOpen O) : IsOpen (Dᶜ ∪ (D ∩ O)) := by
  have he : Dᶜ ∪ (D ∩ O) = Dᶜ ∪ O := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [he]
  exact hD.isOpen_compl.union hO

theorem compact_closed_restriction {X : Type*} [TopologicalSpace X]
    {K S : Set X} (hK : IsCompact K) (hS : IsClosed S) :
    IsCompact (K ∩ S) :=
  hK.inter_right hS

theorem compact_union_restriction {X : Type*} [TopologicalSpace X]
    {K L S : Set X} (hK : IsCompact K) (hL : IsCompact L) (hS : IsClosed S) :
    IsCompact ((K ∪ L) ∩ S) :=
  (hK.union hL).inter_right hS

theorem cutoff_preserves_observations {X I : Type*} (K : I → Set X)
    (S : Set X) (f b : X → ℝ)
    (hf : ∀ x, x ∉ S → f x = 0)
    (hb : ∀ x, x ∈ (⋃ i, K i) ∩ S → b x = 1) :
    ∀ i x, x ∈ K i → b x * f x = f x := by
  intro i x hx
  by_cases hs : x ∈ S
  · rw [hb x ⟨Set.mem_iUnion.mpr ⟨i, hx⟩, hs⟩, one_mul]
  · rw [hf x hs, mul_zero]

theorem compact_finite_union_restriction {X I : Type*} [TopologicalSpace X]
    (F : Finset I) (K : I → Set X) (S : Set X)
    (hK : ∀ i ∈ F, IsCompact (K i)) (hS : IsClosed S) :
    IsCompact ((⋃ i ∈ F, K i) ∩ S) :=
  (F.isCompact_biUnion hK).inter_right hS

theorem recovered_meet_mono {Z : Type*} [Preorder Z] {z x y a b : Z}
    (hxy : x ≤ y) (hax : a ≤ x) (haz : a ≤ z)
    (hb : ∀ c, c ≤ y → c ≤ z → c ≤ b) : a ≤ b :=
  hb a (hax.trans hxy) haz

theorem recovered_meet_fixed {Z : Type*} [PartialOrder Z] {z x a : Z}
    (hxz : x ≤ z) (hax : a ≤ x)
    (ha : ∀ c, c ≤ x → c ≤ z → c ≤ a) : a = x :=
  le_antisymm hax (ha x le_rfl hxz)

#print axioms compact_finite_union_restriction
#print axioms recovered_meet_mono
#print axioms recovered_meet_fixed
#print axioms activation_mono
#print axioms activation_directed_union
#print axioms closed_slice_open
#print axioms compact_closed_restriction
#print axioms compact_union_restriction
#print axioms cutoff_preserves_observations

end FunctionSpaceTransfers
