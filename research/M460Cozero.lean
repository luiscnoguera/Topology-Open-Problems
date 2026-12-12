import Mathlib

set_option warningAsError true

open Set

namespace M460Cozero

variable {H : Type*} [TopologicalSpace H]

def Coverable (K S : Set H) : Prop :=
  ∃ a : Set (Set H), a.Countable ∧
    (∀ C ∈ a, IsClopen C ∧ Disjoint C K) ∧ S ⊆ ⋃₀ a

theorem coverable_mono {K S T : Set H} (h : S ⊆ T)
    (ht : Coverable K T) : Coverable K S := by
  obtain ⟨a, ha, hc, ht⟩ := ht
  exact ⟨a, ha, hc, h.trans ht⟩

theorem coverable_iUnion {I : Type*} [Countable I] (K : Set H)
    (S : I → Set H) (h : ∀ i, Coverable K (S i)) :
    Coverable K (⋃ i, S i) := by
  classical
  choose a ha hc hs using h
  refine ⟨⋃ i, a i, Set.countable_iUnion ha, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
    exact hc i C hi
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp (hs i hi)
    exact Set.mem_sUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨i, hC⟩, hxC⟩

def Low (K S : Set H) :=
  {C : Set H // IsClopen C ∧ Coverable K (S ∩ C)}

def concentration (K S : Set H) : Set H :=
  (⋃ i : Low K S, i.val)ᶜ

theorem concentration_closed (K S : Set H) :
    IsClosed (concentration K S) := by
  exact (isOpen_iUnion fun i : Low K S => i.property.1.2).isClosed_compl

/-- A compact piece missing the concentration kernel is countably
    covered by clopens missing the ORIGINAL anchor. -/
theorem compact_piece_recovery (K S D : Set H) (hD : IsCompact D)
    (hd : Disjoint D (concentration K S)) :
    Coverable K (S ∩ D) := by
  classical
  have hsub : D ⊆ ⋃ i : Low K S, i.val := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hd hx hn
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover
    (fun i : Low K S => i.val) (fun i => i.property.1.2) hsub
  have hs : S ∩ D ⊆ ⋃ i : {i : Low K S // i ∈ t}, S ∩ i.val.val := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx.2)
    obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i, hit⟩, ⟨hx.1, hxi⟩⟩
  exact coverable_mono hs
    (coverable_iUnion K (fun i : {i : Low K S // i ∈ t} => S ∩ i.val.val)
      (fun i => i.val.property.2))

theorem concentration_subset_anchor (K S : Set H)
    (hsep : ∀ x ∉ K, ∃ C : Set H, IsClopen C ∧ x ∈ C ∧ Disjoint C K) :
    concentration K S ⊆ K := by
  classical
  intro x hx
  by_contra hn
  obtain ⟨C, hC, hxC, hd⟩ := hsep x hn
  have hsmall : Coverable K (S ∩ C) := by
    refine ⟨{C}, Set.countable_singleton C, ?_, ?_⟩
    · intro B hB
      have heq : B = C := Set.mem_singleton_iff.mp hB
      rw [heq]
      exact ⟨hC, hd⟩
    · intro y hy
      exact Set.mem_sUnion.mpr ⟨C, by simp, hy.2⟩
  exact hx (Set.mem_iUnion.mpr ⟨⟨C, hC, hsmall⟩, hxC⟩)

theorem concentration_nonempty [CompactSpace H] (K S : Set H)
    (hlarge : ¬ Coverable K S) : (concentration K S).Nonempty := by
  classical
  by_contra hn
  have hd : Disjoint (univ : Set H) (concentration K S) := by
    apply Set.disjoint_left.mpr
    intro x _ hx
    exact hn ⟨x, hx⟩
  have h := compact_piece_recovery K S univ isCompact_univ hd
  exact hlarge (by simpa using h)

/-- Countable separation of EVERY subset of the occupied support is
    exactly preserved when the anchor shrinks to the concentration kernel. -/
theorem shrink_coverable_iff [CompactSpace H] (K S T : Set H)
    (hTS : T ⊆ S) (hB : concentration K S ⊆ K) :
    Coverable (concentration K S) T ↔ Coverable K T := by
  classical
  constructor
  · rintro ⟨a, ha, hc, hcov⟩
    letI : Countable a := ha.to_subtype
    have hsmall : ∀ C : a, Coverable K (S ∩ C.val) := by
      intro C
      exact compact_piece_recovery K S C.val
        (hc C.val C.property).1.1.isCompact (hc C.val C.property).2
    have hs : T ⊆ ⋃ C : a, S ∩ C.val := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp (hcov hx)
      exact Set.mem_iUnion.mpr ⟨⟨C, hC⟩, ⟨hTS hx, hxC⟩⟩
    exact coverable_mono hs (coverable_iUnion K _ hsmall)
  · rintro ⟨a, ha, hc, hcov⟩
    refine ⟨a, ha, ?_, hcov⟩
    intro C hC
    exact ⟨(hc C hC).1, Set.disjoint_left.mpr
      (fun _ hx hy => Set.disjoint_left.mp (hc C hC).2 hx (hB hy))⟩

/-- A hitting code does not require the entire anchor to lie in its
    kernel, but it must miss EVERY other complete carrier. -/
omit [TopologicalSpace H] in
theorem hit_code_unique {X : Type*} (K : X → Set H) (W : Set H)
    (p q : X) (hp : ∀ r, r ≠ p → Disjoint (K r) W)
    (hq : (K q ∩ W).Nonempty) : q = p := by
  by_contra hn
  obtain ⟨x, hx⟩ := hq
  exact Set.disjoint_left.mp (hp q hn) hx.1 hx.2

end M460Cozero

#print axioms M460Cozero.coverable_mono
#print axioms M460Cozero.coverable_iUnion
#print axioms M460Cozero.concentration_closed
#print axioms M460Cozero.compact_piece_recovery
#print axioms M460Cozero.concentration_subset_anchor
#print axioms M460Cozero.concentration_nonempty
#print axioms M460Cozero.shrink_coverable_iff
#print axioms M460Cozero.hit_code_unique
