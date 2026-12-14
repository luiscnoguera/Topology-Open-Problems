import Mathlib

open Set Filter
open scoped Topology

namespace NegativeProfile

/-- The positive recovery image of a region, with no uniqueness assumption. -/
def recovery {P T : Type*} (L : P → T → Prop) (V : Set P) : Set T :=
  {t | ∃ p ∈ V, L p t}

/-- The largest open with the indicated negative recovery certificate. -/
def exclusionOpen {P T : Type*} [TopologicalSpace P]
    (L : P → T → Prop) (B : Set T) : Set P :=
  ⋃₀ {V : Set P | IsOpen V ∧ Disjoint (recovery L V) B}

theorem exclusionOpen_open {P T : Type*} [TopologicalSpace P]
    (L : P → T → Prop) (B : Set T) : IsOpen (exclusionOpen L B) := by
  unfold exclusionOpen
  apply isOpen_sUnion
  intro V hV
  exact hV.1

theorem exclusionOpen_sound {P T : Type*} [TopologicalSpace P]
    (L : P → T → Prop) (B : Set T) :
    Disjoint (recovery L (exclusionOpen L B)) B := by
  rw [Set.disjoint_left]
  intro t ht hB
  obtain ⟨p, hp, hL⟩ := ht
  obtain ⟨V, hV, hpV⟩ := Set.mem_sUnion.mp hp
  exact (Set.disjoint_left.mp hV.2) ⟨p, hpV, hL⟩ hB

theorem exclusionOpen_maximal {P T : Type*} [TopologicalSpace P]
    (L : P → T → Prop) (V : Set P) (C : Set T)
    (hV : IsOpen V) (h : Disjoint (recovery L V) C) :
    V ⊆ exclusionOpen L C := by
  intro p hp
  exact Set.mem_sUnion.mpr ⟨V, ⟨hV, h⟩, hp⟩

/-- Well-founded exclusion on arbitrary ranks and genuine ultrafilters.
The tagged witness type T can contain witnesses from all target levels. -/
theorem negative_sound {I P T Y : Type*}
    (ltRank : I → I → Prop) (wf : WellFounded ltRank)
    (label : P → Y) (root : T → Y)
    (A : I → Set P) (B : I → Set T)
    (L : P → T → Prop) (u : T → I → Ultrafilter T)
    (hroot : ∀ p t, L p t → label p = root t)
    (hcert : ∀ i p t, p ∈ A i → t ∈ B i → label p = root t →
      ∃ j, ltRank j i ∧ p ∈ A j ∧ B j ∈ u t j)
    (hpush : ∀ i j p t, ltRank j i → L p t → p ∈ A j →
      recovery L (A j) ∈ u t j) :
    ∀ i, Disjoint (recovery L (A i)) (B i) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    rw [Set.disjoint_left]
    intro t ht hb
    obtain ⟨p, hp, hL⟩ := ht
    obtain ⟨j, hj, hpj, hbj⟩ := hcert i p t hp hb (hroot p t hL)
    have hu := hpush i j p t hj hL hpj
    have hn := (u t j).nonempty_of_mem (Filter.inter_mem hu hbj)
    obtain ⟨s, hs, hsb⟩ := hn
    exact (Set.disjoint_left.mp (ih j hj)) hs hsb

theorem active_singleton_omits {P T : Type*} (L : P → T → Prop)
    (A : Set P) (t : T) (hA : A = Set.univ)
    (h : Disjoint (recovery L A) ({t} : Set T)) :
    ¬ ∃ p, L p t := by
  rintro ⟨p, hp⟩
  exact (Set.disjoint_left.mp h) ⟨p, by simp [hA], hp⟩ (by simp)

theorem code_basic_open {P Y I : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] (f : P → Y) (hf : Continuous f)
    (A : I → Set P) (hA : ∀ i, IsOpen (A i))
    (V : Set Y) (hV : IsOpen V) (F : Finset I) :
    IsOpen {p | f p ∈ V ∧ ∀ i ∈ F, p ∈ A i} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using hV.preimage hf
  | @insert i F hi ih =>
    have he : {p | f p ∈ V ∧ ∀ j ∈ insert i F, p ∈ A j} =
        A i ∩ {p | f p ∈ V ∧ ∀ j ∈ F, p ∈ A j} := by
      ext p
      simp [Finset.mem_insert]
      aesop
    rw [he]
    exact (hA i).inter ih

theorem factor_surjective {X P Y : Type*} (k : X → P) (g : P → Y)
    (h : Function.Surjective (g ∘ k)) : Function.Surjective g := by
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨k x, hx⟩

#print axioms exclusionOpen_open
#print axioms exclusionOpen_sound
#print axioms exclusionOpen_maximal
#print axioms negative_sound
#print axioms active_singleton_omits
#print axioms code_basic_open
#print axioms factor_surjective

end NegativeProfile
