import Mathlib

open Set
namespace M460TraceKernels
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}

def upperObs (K : X → Set Y) (C : Set Y) : Set X := {x | K x ⊆ C}

theorem upperObs_empty_inter (K : X → Set Y) (C : Set Y)
    (hne : ∀ x, (K x).Nonempty) :
    upperObs K C ∩ upperObs K Cᶜ = ∅ := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hxc⟩
    obtain ⟨p,hp⟩ := hne x
    exact False.elim (hxc hp (hx hp))
  · exact empty_subset _

theorem kernel_eq_upper_intersection (K : X → Set Y) (C : I → Set Y) :
    (⋂ i, upperObs K (C i)) = upperObs K (⋂ i, C i) := by
  ext x
  simp only [upperObs, mem_iInter, mem_setOf_eq]
  constructor
  · intro h y hy
    exact mem_iInter.mpr fun i => h i hy
  · intro h i y hy
    exact mem_iInter.mp (h hy) i

/-- Weak exclusion tests characterize a singleton kernel. They need not give
open separation on a punctured subspace. -/
theorem trace_kernel_singleton_iff (K : X → Set Y) (C : I → Set Y)
    (p : X) (hp : ∀ i, K p ⊆ C i) :
    (⋂ i, upperObs K (C i)) = {p} ↔
      ∀ q ≠ p, ∃ i, ¬ K q ⊆ C i := by
  classical
  constructor
  · intro h q hq
    by_contra! hn
    exact hq (mem_singleton_iff.mp (h ▸ mem_iInter.mpr hn))
  · intro hs
    ext q
    constructor
    · intro hq
      by_cases h : q = p
      · exact mem_singleton_iff.mpr h
      · obtain ⟨i,hi⟩ := hs q h
        exact False.elim (hi (mem_iInter.mp hq i))
    · intro hq
      have he := mem_singleton_iff.mp hq
      subst q
      exact mem_iInter.mpr hp

/-- A countable strong separator cover can be used to isolate the point by
the corresponding positive tests. Index countability is independent. -/
theorem trace_kernel_from_strong_cover (K : X → Set Y) (C : I → Set Y)
    (p : X) (hp : ∀ i, K p ⊆ C i)
    (hne : ∀ x, (K x).Nonempty)
    (hcover : {p}ᶜ ⊆ ⋃ i, upperObs K ((C i)ᶜ)) :
    (⋂ i, upperObs K (C i)) = {p} := by
  apply (trace_kernel_singleton_iff K C p hp).mpr
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (show q ∈ {p}ᶜ from hq))
  refine ⟨i,fun hqi => ?_⟩
  obtain ⟨y,hy⟩ := hne q
  exact hi hy (hqi hy)

#print axioms upperObs_empty_inter
#print axioms kernel_eq_upper_intersection
#print axioms trace_kernel_singleton_iff
#print axioms trace_kernel_from_strong_cover
end M460TraceKernels
