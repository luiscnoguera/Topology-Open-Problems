import Mathlib
set_option warningAsError true
open Set
namespace M460Compression

theorem cover_complement {X I : Type*} (A : Set X) (D : I → Set X)
    (h : A ∩ (⋂ i, D i) = ∅) : A ⊆ ⋃ i, (D i)ᶜ := by
  classical
  intro x hx
  by_contra hn
  have hxD : x ∈ ⋂ i, D i := by
    apply mem_iInter.mpr
    intro i
    by_contra hi
    exact hn (mem_iUnion.mpr ⟨i,hi⟩)
  have hem : x ∈ A ∩ (⋂ i, D i) := ⟨hx,hxD⟩
  rw [h] at hem
  exact hem

/-- Compression is supplied for the actual indexed family, not assumed
    for all covers. The countable-intersection premise is retained. -/
theorem common_closed_hit {X I : Type*} (A : Set X) (D : I → Set X)
    (hcompress : A ⊆ ⋃ i, (D i)ᶜ →
      ∃ s : Set I, s.Countable ∧ A ⊆ ⋃ i ∈ s, (D i)ᶜ)
    (hcount : ∀ s : Set I, s.Countable →
      (A ∩ ⋂ i ∈ s, D i).Nonempty) :
    (A ∩ ⋂ i, D i).Nonempty := by
  classical
  by_contra hn
  obtain ⟨s,hs,hcover⟩ := hcompress
    (cover_complement A D (Set.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨x,hx,hall⟩ := hcount s hs
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨his,hnot⟩ := mem_iUnion.mp hi
  exact hnot (mem_iInter.mp (mem_iInter.mp hall i) his)

theorem countable_code {X : Type*} (U : ℕ → Set X) (p : X)
    (h : ∀ n, p ∉ U n) : p ∉ ⋃ n, U n := by
  intro hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  exact h n hn

theorem closed_tail {X : Type*} [TopologicalSpace X]
    (T D : Set X) (hT : T ⊆ D) (hD : IsClosed D) :
    closure T ⊆ D :=
  closure_minimal hT hD

theorem common_generator {X I : Type*} (A : Set X) (D : I → Set X)
    (h : (A ∩ ⋂ i, D i).Nonempty) (i : I) :
    (A ∩ D i).Nonempty := by
  obtain ⟨x,hx,hd⟩ := h
  exact ⟨x,hx,mem_iInter.mp hd i⟩

/-- Every selected cut is retained at once. Pairwise small collisions
    can be removed by a common intersection of the cutting sets. -/
theorem simultaneous_collision_removal {X I J : Type*}
    (A : I → Set X) (D : J → Set X)
    (h : ∀ i j, i ≠ j → ∃ k, Disjoint (A i ∩ A j) (D k)) :
    ∀ i j, i ≠ j →
      Disjoint (A i ∩ ⋂ k, D k) (A j ∩ ⋂ k, D k) := by
  intro i j hij
  obtain ⟨k,hk⟩ := h i j hij
  exact Set.disjoint_left.mpr (fun x hx hy =>
    Set.disjoint_left.mp hk ⟨hx.1,hy.1⟩ (mem_iInter.mp hx.2 k))

/-- Closed neighborhoods around one fixed external point can be
    intersected without losing that point. Each prescribed witness
    is excluded by its own cut. -/
theorem common_kernel {X : Type*} [TopologicalSpace X]
    (p : X) (a : ℕ → X) (V : ℕ → Set X)
    (hp : ∀ n, p ∈ V n) (ha : ∀ n, a n ∉ closure (V n)) :
    IsClosed (⋂ n, closure (V n)) ∧
      p ∈ (⋂ n, closure (V n)) ∧
      Disjoint (range a) (⋂ n, closure (V n)) := by
  refine ⟨isClosed_iInter (fun _ => isClosed_closure),
    mem_iInter.mpr (fun n => subset_closure (hp n)),?_⟩
  apply Set.disjoint_left.mpr
  rintro x ⟨n,rfl⟩ hx
  exact ha n (mem_iInter.mp hx n)

end M460Compression
#print axioms M460Compression.cover_complement
#print axioms M460Compression.common_closed_hit
#print axioms M460Compression.countable_code
#print axioms M460Compression.closed_tail
#print axioms M460Compression.common_generator
#print axioms M460Compression.simultaneous_collision_removal
#print axioms M460Compression.common_kernel
