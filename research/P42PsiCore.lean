import Mathlib

namespace P42PsiCore
open Set Filter Topology

universe u v w uX uY
variable {D : Type u} {I : Type v} {C : Type w}

theorem countable_neighbors {T : Set D} {Incident : D → Set I}
    (hT : T.Countable) (hIncident : ∀ x ∈ T, (Incident x).Countable) :
    (⋃ x ∈ T, Incident x).Countable :=
  hT.biUnion hIncident

def layer (N : I → Set I) (a : I) : ℕ → Set I
  | 0 => {a}
  | n+1 => layer N a n ∪ (⋃ j ∈ layer N a n, N j)

theorem countable_layers (N : I → Set I) (hn : ∀ j, (N j).Countable) (a : I) :
    (⋃ n, layer N a n).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact countable_singleton a
  | succ n ih => exact ih.union (countable_neighbors ih (fun j _ => hn j))

theorem finite_of_injective_bounded {P : Set I} {rank : I → ℕ} {n : ℕ}
    (hinj : InjOn rank P) (hbound : ∀ a ∈ P, rank a < n) : P.Finite := by
  apply Finite.of_finite_image _ hinj
  apply (finite_Iio n).subset
  rintro _ ⟨a,ha,rfl⟩
  exact hbound a ha

def predecessors (c : I → C) (rank : I → ℕ) (i : I) : Set I :=
  {j | c j = c i ∧ rank j < rank i}

def privateTail (A : I → Set D) (c : I → C) (rank : I → ℕ) (i : I) : Set D :=
  A i \ (⋃ j ∈ predecessors c rank i, A j)

theorem privateTail_finite_loss (A : I → Set D) (c : I → C) (rank : I → ℕ)
    (hinj : ∀ i j, c i = c j → rank i = rank j → i = j)
    (had : ∀ i j, i ≠ j → (A i ∩ A j).Finite) (i : I) :
    (A i \ privateTail A c rank i).Finite := by
  have hp : (predecessors c rank i).Finite := by
    apply finite_of_injective_bounded (n := rank i)
    · intro x hx y hy heq
      exact hinj x y (hx.1.trans hy.1.symm) heq
    · exact fun j hj => hj.2
  have hh : (⋃ j ∈ predecessors c rank i, A i ∩ A j).Finite :=
    hp.biUnion (fun j hj => had i j (fun he => (Nat.ne_of_lt hj.2) (congrArg rank he.symm)))
  apply hh.subset
  rintro x ⟨hx,hn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (not_not.mp (fun h => hn ⟨hx,h⟩))
  obtain ⟨hprev,hjA⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hprev,hx,hjA⟩⟩

theorem privateTail_pairwise (A : I → Set D) (c : I → C) (rank : I → ℕ)
    (hinj : ∀ i j, c i = c j → rank i = rank j → i = j)
    (hgroup : ∀ {i j}, (A i ∩ A j).Nonempty → c i = c j) :
    Pairwise (fun i j => Disjoint (privateTail A c rank i) (privateTail A c rank j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  have he := hgroup ⟨x,hx.1,hy.1⟩
  rcases lt_trichotomy (rank i) (rank j) with hlt | heq | hgt
  · exact hy.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨he,hlt⟩,hx.1⟩⟩)
  · exact hij (hinj i j he heq)
  · exact hx.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨he.symm,hgt⟩,hy.1⟩⟩)

section Lifting
variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y]

theorem locally_finite_intersected_pullback {r : X → Y} {P : I → Set Y}
    {U : I → Set X} (hr : Continuous r) (hf : LocallyFinite P) :
    LocallyFinite (fun i => (r ⁻¹' P i) ∩ U i) :=
  (hf.preimage_continuous hr).subset (fun _ => inter_subset_left)

theorem singleton_supplement {W : I → Set X} (ho : ∀ i, IsOpen (W i))
    (hi : ∀ x ∉ ⋃ i, W i, IsOpen ({x} : Set X)) :
    LocallyFinite (fun x : {p : X // p ∉ ⋃ i, W i} => ({x.val} : Set X)) := by
  classical
  intro x
  by_cases hx : x ∈ ⋃ i, W i
  · obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
    refine ⟨W i,(ho i).mem_nhds hi',finite_empty.subset ?_⟩
    intro y hy
    obtain ⟨b,hb,hbi⟩ := hy
    have he : b = y.val := mem_singleton_iff.mp hb
    exact (y.property (mem_iUnion.mpr ⟨i,he ▸ hbi⟩)).elim
  · refine ⟨{x},(hi x hx).mem_nhds (mem_singleton x),
        (finite_singleton (⟨x,hx⟩ : {p : X // p ∉ ⋃ i, W i})).subset ?_⟩
    intro y hy
    obtain ⟨b,hby,hbx⟩ := hy
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    exact (mem_singleton_iff.mp hby).symm.trans (mem_singleton_iff.mp hbx)

/-- Intersect pulled-back refiners with original targets, then add isolated
singletons. The only coverage obligation for the pulled-back family is on
the embedded core. -/
theorem lift_and_complete {r : X → Y} {j : Y → X}
    {P : I → Set Y} {U : I → Set X} {Targets : Set (Set X)}
    (hr : Continuous r) (hf : LocallyFinite P) (hp : ∀ i, IsOpen (P i))
    (hu : ∀ i, IsOpen (U i)) (ht : ∀ i, U i ∈ Targets)
    (hCore : ∀ y, ∃ i, r (j y) ∈ P i ∧ j y ∈ U i)
    (hIso : ∀ x ∉ range j, IsOpen ({x} : Set X))
    (hTarget : ∀ x : X, ∃ T ∈ Targets, x ∈ T) :
    ∃ (J : Type (max v uX)) (V : J → Set X), (∀ i, IsOpen (V i)) ∧
      (⋃ i, V i = univ) ∧ LocallyFinite V ∧ ∀ i, ∃ T ∈ Targets, V i ⊆ T := by
  classical
  let W (i : I) := (r ⁻¹' P i) ∩ U i
  have hw : ∀ i, IsOpen (W i) := fun i => ((hp i).preimage hr).inter (hu i)
  have hwi : ∀ x ∉ ⋃ i, W i, IsOpen ({x} : Set X) := by
    intro x hx
    apply hIso
    rintro ⟨y,rfl⟩
    obtain ⟨i,hi,hiU⟩ := hCore y
    exact hx (mem_iUnion.mpr ⟨i,hi,hiU⟩)
  let R := {x : X // x ∉ ⋃ i, W i}
  let V : I ⊕ R → Set X := Sum.elim W (fun x : R => {x.val})
  refine ⟨I ⊕ R,V,?_,?_,?_,?_⟩
  · rintro (i|x)
    · exact hw i
    · exact hwi x.val x.property
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · exact mem_iUnion.mpr ⟨Sum.inr ⟨x,hx⟩,mem_singleton x⟩
  · exact (locally_finite_intersected_pullback hr hf).sumElim (singleton_supplement hw hwi)
  · rintro (i|x)
    · exact ⟨U i,ht i,inter_subset_right⟩
    · obtain ⟨T,hT,hxT⟩ := hTarget x.val
      exact ⟨T,hT,singleton_subset_iff.mpr hxT⟩

end Lifting
#print axioms countable_layers
#print axioms finite_of_injective_bounded
#print axioms privateTail_finite_loss
#print axioms privateTail_pairwise
#print axioms locally_finite_intersected_pullback
#print axioms singleton_supplement
#print axioms lift_and_complete
end P42PsiCore
