import Mathlib

namespace FanRecovery
open Set Filter Topology

abbrev Fan := Option (ℕ × ℕ)
def pt (i j : ℕ) : Fan := some (i,j)

instance : TopologicalSpace Fan where
  IsOpen U := (none : Fan) ∈ U → ∀ i : ℕ, ∃ N : ℕ, ∀ j ≥ N, pt i j ∈ U
  isOpen_univ := by
    intro _ i
    exact ⟨0,by simp⟩
  isOpen_inter U V hU hV := by
    intro h i
    obtain ⟨n,hn⟩ := hU h.1 i
    obtain ⟨m,hm⟩ := hV h.2 i
    exact ⟨max n m,fun j hj => ⟨hn j ((le_max_left _ _).trans hj),hm j ((le_max_right _ _).trans hj)⟩⟩
  isOpen_sUnion A hA := by
    intro h i
    obtain ⟨U,hU,hm⟩ := mem_sUnion.mp h
    obtain ⟨n,hn⟩ := hA U hU hm i
    exact ⟨n,fun j hj => mem_sUnion.mpr ⟨U,hU,hn j hj⟩⟩

theorem isolated (i j : ℕ) : IsOpen ({pt i j} : Set Fan) := by
  intro h
  cases h

theorem tail (U : Set Fan) (hU : IsOpen U) (hv : (none : Fan) ∈ U) (i : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, pt i j ∈ U := hU hv i

def transversal (I : Set ℕ) (g : ℕ → ℕ) : Set Fan := {x | ∃ i ∈ I, x = pt i (g i)}

theorem transversal_closed (I : Set ℕ) (g : ℕ → ℕ) : IsClosed (transversal I g) := by
  constructor
  intro _ i
  refine ⟨g i+1,?_⟩
  intro j hj
  rintro ⟨k,_,hk⟩
  have he : (i,j) = (k,g k) := Option.some.inj hk
  have hik : i = k := congrArg Prod.fst he
  subst k
  have he' : j = g i := congrArg Prod.snd he
  omega

def support (K : Set Fan) : Set ℕ := {i | ∃ j, pt i j ∈ K}

/-- A compactum cannot meet infinitely many arms, because the corresponding
partial transversal is closed and has a singleton open cover. -/
theorem compact_support (K : Set Fan) (hK : IsCompact K) : (support K).Finite := by
  classical
  let g (i : ℕ) := if h : i ∈ support K then Nat.find h else 0
  let D := transversal (support K) g
  have hDK : D ⊆ K := by
    rintro x ⟨i,hi,rfl⟩
    dsimp [g]
    rw [dif_pos hi]
    exact Nat.find_spec hi
  have hDc : IsCompact D := hK.of_isClosed_subset (transversal_closed _ _) hDK
  have hcov : D ⊆ ⋃ i : ℕ, ({pt i (g i)} : Set Fan) := by
    rintro x ⟨i,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,rfl⟩
  obtain ⟨F,hF⟩ := hDc.elim_finite_subcover (fun i : ℕ => ({pt i (g i)} : Set Fan))
    (fun i => isolated i (g i)) hcov
  refine (Finset.finite_toSet F).subset ?_
  intro i hi
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hF ⟨i,hi,rfl⟩)
  obtain ⟨hkF,he⟩ := mem_iUnion.mp hk
  have eq : (i,g i) = (k,g k) := Option.some.inj he
  have eq' : i = k := congrArg Prod.fst eq
  rw [eq']
  exact hkF

theorem no_compact_vertex_neighborhood :
    ¬ ∃ K : Set Fan, IsCompact K ∧ K ∈ 𝓝 (none : Fan) := by
  rintro ⟨K,hK,hn⟩
  obtain ⟨U,hUK,hU,hv⟩ := mem_nhds_iff.mp hn
  have hall : (Set.univ : Set ℕ) ⊆ support K := by
    intro i _
    obtain ⟨N,hN⟩ := tail U hU hv i
    exact ⟨N,hUK (hN N le_rfl)⟩
  exact Set.infinite_univ ((compact_support K hK).subset hall)

theorem fan_not_locally_compact : ¬ LocallyCompactSpace Fan := by
  intro h
  letI := h
  exact no_compact_vertex_neighborhood (exists_compact_mem_nhds (none : Fan))

#print axioms no_compact_vertex_neighborhood
#print axioms fan_not_locally_compact
end FanRecovery
