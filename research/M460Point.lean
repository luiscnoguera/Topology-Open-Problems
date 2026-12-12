import Mathlib

set_option warningAsError true
open Set

namespace M460Point

variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]

def occupied (K : X → Set H) (A : Set X) : Set H :=
  ⋃ q ∈ A, K q

def hit (K : X → Set H) (W : Set H) : Set X :=
  {q | (K q ∩ W).Nonempty}

/-- Compact label sets have compact occupied supports, without regularity
    of the label space and without any lower semicontinuity. -/
theorem compact_occupied (K : X → Set H) (A : Set X)
    (hA : IsCompact A) (hK : ∀ q, IsCompact (K q))
    (hupper : ∀ O : Set H, IsOpen O → IsOpen {q | K q ⊆ O}) :
    IsCompact (occupied K A) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro I U hU hcover
  let O (t : Finset I) : Set H := ⋃ i ∈ t, U i
  let V (t : Finset I) : Set X := {q | K q ⊆ O t}
  have ho : ∀ t, IsOpen (O t) := fun t =>
    isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ t => hU i
  have hv : ∀ t, IsOpen (V t) := fun t => hupper (O t) (ho t)
  have hcov : A ⊆ ⋃ t, V t := by
    intro q hq
    have hsub : K q ⊆ ⋃ i, U i := by
      intro z hz
      apply hcover
      exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hz⟩⟩
    obtain ⟨t, ht⟩ := (hK q).elim_finite_subcover U hU hsub
    exact mem_iUnion.mpr ⟨t, ht⟩
  obtain ⟨a, ha⟩ := hA.elim_finite_subcover V hv hcov
  refine ⟨a.biUnion id, ?_⟩
  intro z hz
  obtain ⟨q, hq⟩ := mem_iUnion.mp hz
  obtain ⟨hqa, hzq⟩ := mem_iUnion.mp hq
  obtain ⟨t, ht⟩ := mem_iUnion.mp (ha hqa)
  obtain ⟨hta, hqt⟩ := mem_iUnion.mp ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hqt hzq)
  obtain ⟨hit, hzi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
    ⟨Finset.mem_biUnion.mpr ⟨t, hta, hit⟩, hzi⟩⟩

theorem closed_hit (K : X → Set H) (W : Set H) (hW : IsClosed W)
    (hupper : ∀ O : Set H, IsOpen O → IsOpen {q | K q ⊆ O}) :
    IsClosed (hit K W) := by
  classical
  have heq : (hit K W)ᶜ = {q | K q ⊆ Wᶜ} := by
    ext q
    constructor
    · intro h z hz hw
      exact h ⟨z, hz, hw⟩
    · intro h ⟨z, hz, hw⟩
      exact h hz hw
  apply isOpen_compl_iff.mp
  rw [heq]
  exact hupper Wᶜ hW.isOpen_compl

/-- Closure of labels transfers to hitting the closed support, not to
    containment in that support. -/
theorem closure_hits_support (K : X → Set H) (A : Set X)
    (hne : ∀ q, (K q).Nonempty)
    (hupper : ∀ O : Set H, IsOpen O → IsOpen {q | K q ⊆ O}) :
    closure A ⊆ hit K (closure (occupied K A)) := by
  apply closure_minimal
  · intro q hq
    obtain ⟨z, hz⟩ := hne q
    exact ⟨z, hz, subset_closure (mem_iUnion.mpr
      ⟨q, mem_iUnion.mpr ⟨hq, hz⟩⟩)⟩
  · exact closed_hit K _ isClosed_closure hupper

/-- The same point of a compact carrier can be recovered in ALL the
    nested closed tail supports. -/
theorem nested_support_hit (K : Set H) (hK : IsCompact K)
    (W : ℕ → Set H) (hc : ∀ n, IsClosed (W n)) (ha : Antitone W)
    (hhit : ∀ n, (K ∩ W n).Nonempty) :
    (K ∩ ⋂ n, W n).Nonempty := by
  classical
  by_contra hn
  have hempty : K ∩ ⋂ n, W n = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨t, ht⟩ := hK.elim_finite_subfamily_closed W hc hempty
  obtain ⟨z, hzK, hzW⟩ := hhit (t.sup id)
  have hz : z ∈ K ∩ ⋂ n ∈ t, W n := by
    refine ⟨hzK, mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
    exact ha (Finset.le_sup (f := id) hn) hzW
  rw [ht] at hz
  exact hz

/-- P-point property formulated directly for clopen neighborhoods.
    Pairwise compact separation is supplied, not inferred from labels. -/
theorem p_point_countable_support (u : H) (K : ℕ → Set H)
    (hP : ∀ C : ℕ → Set H, (∀ n, IsClopen (C n) ∧ u ∈ C n) →
      ∃ D : Set H, IsClopen D ∧ u ∈ D ∧ D ⊆ ⋂ n, C n)
    (hsep : ∀ n, ∃ C : Set H, IsClopen C ∧ u ∈ C ∧ Disjoint C (K n)) :
    ∃ D : Set H, IsClopen D ∧ u ∈ D ∧
      Disjoint D (closure (⋃ n, K n)) := by
  classical
  choose C hcl hu hd using hsep
  obtain ⟨D, hD, huD, hsub⟩ := hP C (fun n => ⟨hcl n, hu n⟩)
  refine ⟨D, hD, huD, ?_⟩
  have hcov : ⋃ n, K n ⊆ Dᶜ := by
    intro z hz hzd
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (hd n) (mem_iInter.mp (hsub hzd) n) hn
  have hclosed := closure_minimal hcov hD.2.isClosed_compl
  exact Set.disjoint_left.mpr (fun _ hx hy => hclosed hy hx)

/-- Closure witnesses from blocks inherit a common clopen cut on each side.
    This checks genuine freeness, not just pairwise distinct witnesses. -/
theorem block_support_free {I : Type*} [LinearOrder I]
    (B : I → Set H) (y : I → H) (hy : ∀ j, y j ∈ closure (B j))
    (C : I → Set H) (hc : ∀ i, IsClopen (C i))
    (hbefore : ∀ i j, j < i → B j ⊆ (C i)ᶜ)
    (hafter : ∀ i j, i ≤ j → B j ⊆ C i) :
    ∀ i, Disjoint (closure {z | ∃ j, j < i ∧ y j = z})
      (closure {z | ∃ j, i ≤ j ∧ y j = z}) := by
  intro i
  have hl : closure {z | ∃ j, j < i ∧ y j = z} ⊆ (C i)ᶜ := by
    apply closure_minimal
    · rintro z ⟨j, hj, rfl⟩
      exact closure_minimal (hbefore i j hj) (hc i).2.isClosed_compl (hy j)
    · exact (hc i).2.isClosed_compl
  have hr : closure {z | ∃ j, i ≤ j ∧ y j = z} ⊆ C i := by
    apply closure_minimal
    · rintro z ⟨j, hj, rfl⟩
      exact closure_minimal (hafter i j hj) (hc i).1 (hy j)
    · exact (hc i).1
  exact Set.disjoint_left.mpr (fun _ hx hz => hl hx (hr hz))

end M460Point

#print axioms M460Point.compact_occupied
#print axioms M460Point.closed_hit
#print axioms M460Point.closure_hits_support
#print axioms M460Point.nested_support_hit
#print axioms M460Point.p_point_countable_support

#print axioms M460Point.block_support_free
