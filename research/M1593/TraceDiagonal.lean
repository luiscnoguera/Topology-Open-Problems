import Mathlib

open Set Filter Topology

namespace M1593
set_option autoImplicit false
set_option warningAsError true

variable {X : Type*} [TopologicalSpace X]

def CF (F : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → ((fun P : Set X => P ∩ K) '' F).Finite

def QuasiBase (F : ℕ → Set (Set X)) : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ n : ℕ, ∃ P ∈ F n, x ∈ interior P ∧ P ⊆ U

def B (F : ℕ → Set (Set X)) (n : ℕ) (x : X) : Set X :=
  {y | ∀ P ∈ F n, x ∈ interior P → y ∈ P}

omit [TopologicalSpace X] in
/-- Finite distinct compact traces, rather than finitely many original
sets, suffice for simultaneous eventual membership. -/
theorem eventually_trace (F : Set (Set X)) (K : Set X) (u : ℕ → X)
    (hu : ∀ i, u i ∈ K)
    (hfin : ((fun P : Set X => P ∩ K) '' F).Finite)
    (h : ∀ P ∈ F, ∀ᶠ i in atTop, u i ∈ P) :
    ∀ᶠ i in atTop, ∀ P ∈ F, u i ∈ P := by
  have ht : ∀ T ∈ (fun P : Set X => P ∩ K) '' F,
      ∀ᶠ i in atTop, u i ∈ T := by
    rintro T ⟨P,hP,rfl⟩
    filter_upwards [h P hP] with i hi
    exact ⟨hi,hu i⟩
  have he := hfin.eventually_all.mpr ht
  filter_upwards [he] with i hi
  intro P hP
  exact (hi (P ∩ K) ⟨P,hP,rfl⟩).1

theorem eventually_B (F : ℕ → Set (Set X)) (hCF : ∀ n, CF (F n))
    (n : ℕ) (u : ℕ → X) (x : X) (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ i in atTop, u i ∈ B F n x := by
  let K := insert x (range u)
  let G : Set (Set X) := {P ∈ F n | x ∈ interior P}
  have hG : ((fun P : Set X => P ∩ K) '' G).Finite :=
    (hCF n K hu.isCompact_insert_range).subset
      (image_mono (show G ⊆ F n from fun _ h => h.1))
  have ht : ∀ P ∈ G, ∀ᶠ i in atTop, u i ∈ P := by
    intro P hP
    filter_upwards [hu (isOpen_interior.mem_nhds hP.2)] with i hi
    exact interior_subset hi
  have he := eventually_trace G K u (fun i => mem_insert_of_mem _ (mem_range_self i)) hG ht
  exact he.mono (fun i hi => fun P hP hx => hi P ⟨hP,hx⟩)

/-- The missing diagonal uses only the original CF traces. -/
theorem diagonal_seq (F : ℕ → Set (Set X)) (hCF : ∀ n, CF (F n))
    (hm : Monotone F) (hq : QuasiBase F)
    (x : X) (v : ℕ → X) (a : ℕ → ℕ → X)
    (hv : Tendsto v atTop (𝓝 x))
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (v i))) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => a i (k i)) atTop (𝓝 x) := by
  classical
  have H (i : ℕ) : ∃ j, a i j ∈ B F i (v i) :=
    (eventually_B F hCF i (a i) (v i) (ha i)).exists
  choose k hk using H
  refine ⟨k,tendsto_nhds.mpr ?_⟩
  intro U hU hx
  obtain ⟨n,P,hP,hi,hPU⟩ := hq x U hU hx
  have he : ∀ᶠ i in atTop, v i ∈ interior P :=
    hv (isOpen_interior.mem_nhds hi)
  filter_upwards [he,eventually_ge_atTop n] with i hvi hni
  exact hPU (hk i P (hm hni hP) hvi)

theorem sequential_idempotent (F : ℕ → Set (Set X))
    (hCF : ∀ n, CF (F n)) (hm : Monotone F) (hq : QuasiBase F)
    (A : Set X) : seqClosure (seqClosure A) = seqClosure A := by
  classical
  apply Subset.antisymm _ subset_seqClosure
  rintro x ⟨v,hv,hlim⟩
  have H (i : ℕ) : ∃ a : ℕ → X, (∀ j, a j ∈ A) ∧
      Tendsto a atTop (𝓝 (v i)) := hv i
  choose a ha hconv using H
  obtain ⟨k,hk⟩ := diagonal_seq F hCF hm hq x v a hlim hconv
  exact ⟨fun i => a i (k i),fun i => ha i (k i),hk⟩

/-- In a sequential domain the diagonal repairs every closure point. -/
theorem frechet_of_cf [SequentialSpace X] (F : ℕ → Set (Set X))
    (hCF : ∀ n, CF (F n)) (hm : Monotone F) (hq : QuasiBase F) :
    FrechetUrysohnSpace X := by
  constructor
  intro A
  have hc : IsClosed (seqClosure A) :=
    (isSeqClosed_of_seqClosure_eq (sequential_idempotent F hCF hm hq A)).isClosed
  exact closure_minimal subset_seqClosure hc

theorem B_mem_nhds [FrechetUrysohnSpace X]
    (F : ℕ → Set (Set X)) (hCF : ∀ n, CF (F n)) (n : ℕ) (x : X) :
    B F n x ∈ 𝓝 x := by
  by_contra hn
  have hc : x ∈ closure (B F n x)ᶜ := by
    rw [closure_compl]
    intro hx
    exact hn (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hc
  obtain ⟨i,hi⟩ := (eventually_B F hCF n u x ht).exists
  exact hu i hi

#print axioms eventually_trace
#print axioms eventually_B
#print axioms diagonal_seq
#print axioms sequential_idempotent
#print axioms frechet_of_cf
#print axioms B_mem_nhds
end M1593
