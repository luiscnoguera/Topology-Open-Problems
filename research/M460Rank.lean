import Mathlib

set_option warningAsError true

open Set

namespace M460Rank

section CompactStage

variable {H I : Type*} [TopologicalSpace H] [CompactSpace H] [Nonempty I]

/-- This is the detector-retrieved compact directed-neighborhood theorem,
    applied to the actual whole fiber intersected with every closed cut. -/
theorem limit_avoidance_stage (K : Set H) (hK : IsClosed K)
    (W : I → Set H) (hW : Directed (· ⊇ ·) W)
    (hc : ∀ i, IsClosed (W i)) (D : Set H) (hD : IsClosed D)
    (hsep : K ∩ (⋂ i, W i) ⊆ Dᶜ) :
    ∃ i, K ∩ W i ⊆ Dᶜ := by
  have hd : Directed (· ⊇ ·) (fun i => K ∩ W i) := by
    intro a b
    obtain ⟨c, hca, hcb⟩ := hW a b
    exact ⟨c, fun _ hx => ⟨hx.1, hca hx.2⟩,
      fun _ hx => ⟨hx.1, hcb hx.2⟩⟩
  apply exists_subset_nhds_of_compactSpace hd (fun i => hK.inter (hc i))
  intro z hz
  apply hD.isOpen_compl.mem_nhds
  have hzk : z ∈ K :=
    (Set.mem_iInter.mp hz (Classical.choice (inferInstance : Nonempty I))).1
  have hzw : z ∈ ⋂ i, W i := Set.mem_iInter.mpr
    (fun i => (Set.mem_iInter.mp hz i).2)
  exact hsep ⟨hzk, hzw⟩

end CompactStage

section StageCover

variable {X H I J : Type*} [TopologicalSpace X] [TopologicalSpace H]

def stage (K : X → Set H) (W : I → Set H) (D : J → Set H) (i : I) : Set X :=
  {q | ∃ j, K q ∩ W i ⊆ (D j)ᶜ}

/-- Every open upper observation remains on the label topology. -/
theorem stage_open (K : X → Set H) (W : I → Set H) (D : J → Set H)
    (hupper : ∀ O : Set H, IsOpen O → IsOpen {q | K q ⊆ O})
    (hc : ∀ i, IsClosed (W i)) (hd : ∀ j, IsClosed (D j)) (i : I) :
    IsOpen (stage K W D i) := by
  have heq : stage K W D i = ⋃ j, {q | K q ⊆ (W i ∩ D j)ᶜ} := by
    classical
    ext q
    simp only [stage, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      intro z hz hz'
      exact hj ⟨hz, hz'.1⟩ hz'.2
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rintro z ⟨hzk, hzw⟩ hzd
      exact hj hzk ⟨hzw, hzd⟩
  rw [heq]
  exact isOpen_iUnion fun j => hupper _ ((hc i).inter (hd j)).isOpen_compl

omit [TopologicalSpace X] [TopologicalSpace H] in
theorem stage_mono [Preorder I] (K : X → Set H) (W : I → Set H)
    (D : J → Set H) (hW : Antitone W) {i k : I} (hik : i ≤ k) :
    stage K W D i ⊆ stage K W D k := by
  rintro q ⟨j, hj⟩
  exact ⟨j, fun _ hz => hj ⟨hz.1, hW hik hz.2⟩⟩

omit [TopologicalSpace X] in
theorem limit_cover_stages [CompactSpace H] [Nonempty I]
    (K : X → Set H) (hK : ∀ q, IsClosed (K q))
    (W : I → Set H) (hW : Directed (· ⊇ ·) W)
    (hc : ∀ i, IsClosed (W i)) (D : J → Set H) (hd : ∀ j, IsClosed (D j))
    (Y : Set X) (hlimit : ∀ q ∈ Y, ∃ j, K q ∩ (⋂ i, W i) ⊆ (D j)ᶜ) :
    Y ⊆ ⋃ i, stage K W D i := by
  intro q hq
  obtain ⟨j, hj⟩ := hlimit q hq
  obtain ⟨i, hi⟩ := limit_avoidance_stage (K q) (hK q) W hW hc (D j) (hd j) hj
  exact Set.mem_iUnion.mpr ⟨i, ⟨j, hi⟩⟩

end StageCover

section BoundedCover

variable {X I : Type*} [TopologicalSpace X] [Preorder I]

/-- The countable-subcover axiom is used only for this indexed family.
    Boundedness of countable index sets is explicit (e.g. omega-one). -/
theorem increasing_cover_one_stage (Y : Set X) (U : I → Set X)
    (hmono : Monotone U) (ho : ∀ i, IsOpen (U i))
    (hcover : Y ⊆ ⋃ i, U i)
    (hcompress : (∀ i, IsOpen (U i)) → Y ⊆ ⋃ i, U i →
      ∃ a : Set I, a.Countable ∧ Y ⊆ ⋃ i ∈ a, U i)
    (hbounded : ∀ a : Set I, a.Countable → ∃ i, ∀ j ∈ a, j ≤ i) :
    ∃ i, Y ⊆ U i := by
  obtain ⟨a, ha, hacov⟩ := hcompress ho hcover
  obtain ⟨i, hi⟩ := hbounded a ha
  refine ⟨i, ?_⟩
  intro q hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hacov hq)
  obtain ⟨hja, hqj⟩ := Set.mem_iUnion.mp hj
  exact hmono (hi j hja) hqj

end BoundedCover

#print axioms limit_avoidance_stage
#print axioms stage_open
#print axioms stage_mono
#print axioms limit_cover_stages
#print axioms increasing_cover_one_stage

end M460Rank
