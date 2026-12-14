import Mathlib

open Set Filter
open scoped Topology

namespace WitnessForest

/-- Root-adjunction open predicate. The branch sum has its existing topology. -/
def FanOpen {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) (U : Set (Option A)) : Prop :=
  IsOpen ((some : A → Option A) ⁻¹' U) ∧
    (none ∈ U → {i | some (r i) ∈ U} ∈ u)

theorem fan_univ {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) :
    FanOpen u r Set.univ := by
  constructor <;> simp
  change (Set.univ : Set I) ∈ (u : Filter I)
  exact Filter.univ_mem

theorem fan_inter {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) (U V : Set (Option A))
    (hU : FanOpen u r U) (hV : FanOpen u r V) :
    FanOpen u r (U ∩ V) := by
  refine ⟨hU.1.inter hV.1, ?_⟩
  intro h
  exact Filter.inter_mem (hU.2 h.1) (hV.2 h.2)

theorem fan_sUnion {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) (D : Set (Set (Option A)))
    (hD : ∀ U ∈ D, FanOpen u r U) :
    FanOpen u r (⋃₀ D) := by
  constructor
  · rw [Set.preimage_sUnion]
    apply isOpen_iUnion
    intro U
    apply isOpen_iUnion
    intro hU
    exact (hD U hU).1
  · intro h
    obtain ⟨U, hU, hn⟩ := Set.mem_sUnion.mp h
    have hm := (hD U hU).2 hn
    exact Filter.mem_of_superset hm (fun i hi => Set.mem_sUnion.mpr ⟨U, hU, hi⟩)

/-- In particular the root-adjunction predicate is an actual topology. -/
def fanTopology {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) : TopologicalSpace (Option A) where
  IsOpen := FanOpen u r
  isOpen_univ := fan_univ u r
  isOpen_inter := fun U V => fan_inter u r U V
  isOpen_sUnion := fun D => fan_sUnion u r D

/-- The chosen child roots converge jointly to the new root. -/
theorem root_converges {I A : Type*} [TopologicalSpace A]
    (u : Ultrafilter I) (r : I → A) :
    @Filter.Tendsto I (Option A) (fun i => some (r i)) (u : Filter I)
      (@nhds (Option A) (fanTopology u r) none) := by
  letI : TopologicalSpace (Option A) := fanTopology u r
  apply Filter.tendsto_def.mpr
  intro s hs
  obtain ⟨V, hVs, hVo, hn⟩ := mem_nhds_iff.mp hs
  have hv : FanOpen u r V := hVo
  exact Filter.mem_of_superset (hv.2 hn) (fun i hi => hVs hi)

/-- The trace on the old branches is the ordinary image. -/
theorem image_trace {A B : Type*} (k : A → B) (U : Set (Option A)) :
    (some : B → Option B) ⁻¹' (Option.map k '' U) =
      k '' ((some : A → Option A) ⁻¹' U) := by
  ext b
  constructor
  · intro hb
    obtain ⟨o, ho, he⟩ := hb
    cases o with
    | none => simp at he
    | some a =>
      exact ⟨a, ho, Option.some.inj he⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨some a, ha, rfl⟩

theorem fan_preimage {I J A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (u : Ultrafilter I) (v : Ultrafilter J)
    (r : I → A) (s : J → B) (h : I → J) (k : A → B)
    (huv : u.map h = v) (hr : ∀ i, k (r i) = s (h i))
    (hk : Continuous k) (V : Set (Option B)) (hV : FanOpen v s V) :
    FanOpen u r (Option.map k ⁻¹' V) := by
  constructor
  · change IsOpen (k ⁻¹' ((some : B → Option B) ⁻¹' V))
    exact hV.1.preimage hk
  · intro hn
    have hm := hV.2 (show none ∈ V from hn)
    have hh : {j | some (s j) ∈ V} ∈ u.map h := by rw [huv]; exact hm
    change h ⁻¹' {j | some (s j) ∈ V} ∈ (u : Filter I) at hh
    change {i | some (k (r i)) ∈ V} ∈ (u : Filter I)
    simpa only [hr, Set.preimage_setOf_eq] using hh

theorem fan_image {I J A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (u : Ultrafilter I) (v : Ultrafilter J)
    (r : I → A) (s : J → B) (h : I → J) (k : A → B)
    (huv : u.map h = v) (hr : ∀ i, k (r i) = s (h i))
    (hk : IsOpenMap k) (U : Set (Option A)) (hU : FanOpen u r U) :
    FanOpen v s (Option.map k '' U) := by
  constructor
  · rw [image_trace]
    exact hk _ hU.1
  · intro hn
    have hnone : none ∈ U := by
      obtain ⟨o, ho, he⟩ := hn
      cases o with
      | none => exact ho
      | some a => simp at he
    have hm := hU.2 hnone
    have hi : h '' {i | some (r i) ∈ U} ∈ u.map h := Filter.image_mem_map hm
    rw [huv] at hi
    apply Filter.mem_of_superset hi
    rintro j ⟨i, hii, rfl⟩
    exact ⟨some (r i), hii, by simp [hr i]⟩

theorem fan_surjective {A B : Type*} (k : A → B)
    (hk : Function.Surjective k) : Function.Surjective (Option.map k) := by
  intro b
  cases b with
  | none => exact ⟨none, rfl⟩
  | some b =>
    obtain ⟨a, ha⟩ := hk b
    exact ⟨some a, by simp [ha]⟩

/-- Evaluation is continuous at the root when its chosen children
push forward to a convergent ultrafilter at the prescribed label. -/
def evaluate {A Y : Type*} (y : Y) (e : A → Y) : Option A → Y
  | none => y
  | some a => e a

theorem evaluate_preimage {I A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] (u : Ultrafilter I) (r : I → A)
    (y : Y) (e : A → Y) (he : Continuous e)
    (hy : Tendsto (e ∘ r) (u : Filter I) (𝓝 y))
    (V : Set Y) (hV : IsOpen V) :
    FanOpen u r (evaluate y e ⁻¹' V) := by
  constructor
  · exact hV.preimage he
  · intro hn
    have hmem : V ∈ 𝓝 y := hV.mem_nhds (show y ∈ V from hn)
    exact hy hmem

#print axioms fan_univ
#print axioms fan_inter
#print axioms fan_sUnion
#print axioms fanTopology
#print axioms root_converges
#print axioms image_trace
#print axioms fan_preimage
#print axioms fan_image
#print axioms fan_surjective
#print axioms evaluate_preimage

end WitnessForest
