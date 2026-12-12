import Mathlib

namespace StarRefinementRecovery
open Set Filter Topology
universe u v w
variable {X : Type u} [TopologicalSpace X]

def NoInfiniteLF (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) →
    (∀ n, (V n).Nonempty) → ¬ LocallyFinite V

def Covers (U : Set (Set X)) : Prop :=
  ∀ x : X, ∃ V ∈ U, x ∈ V

def Refines (V U : Set (Set X)) : Prop :=
  ∀ W ∈ V, ∃ O ∈ U, W ⊆ O

def LFRefinement (U : Set (Set X)) : Prop :=
  ∃ V : Set (Set X), (∀ W ∈ V, IsOpen W ∧ W.Nonempty) ∧
    LocallyFinite (fun W : V => W.val) ∧ Covers V ∧ Refines V U

def FiniteCover (U : Set (Set X)) : Prop :=
  ∃ V : Set (Set X), V.Finite ∧ V ⊆ U ∧ Covers V

theorem locallyFinite_family_finite (h : NoInfiniteLF X) (V : Set (Set X))
    (ho : ∀ W ∈ V, IsOpen W ∧ W.Nonempty)
    (hf : LocallyFinite (fun W : V => W.val)) : V.Finite := by
  classical
  by_contra hn
  let e : ℕ ↪ V := Set.Infinite.natEmbedding V hn
  exact h (fun n => (e n).val) (fun n => (ho _ (e n).property).1)
    (fun n => (ho _ (e n).property).2) (hf.comp_injective e.injective)

theorem finite_refinement_iff (h : NoInfiniteLF X)
    (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O) :
    LFRefinement U ↔ FiniteCover U := by
  classical
  constructor
  · rintro ⟨V,hV,hf,hcov,href⟩
    have hfin := locallyFinite_family_finite h V hV hf
    haveI : Finite V := hfin
    have hc : ∀ W : V, ∃ O ∈ U, W.val ⊆ O :=
      fun W => href W.val W.property
    choose o hom hsub using hc
    refine ⟨range o, finite_range o, ?_, ?_⟩
    · rintro O ⟨W,rfl⟩
      exact hom W
    · intro x
      obtain ⟨W,hW,hx⟩ := hcov x
      exact ⟨o ⟨W,hW⟩,⟨⟨W,hW⟩,rfl⟩,hsub ⟨W,hW⟩ hx⟩
  · rintro ⟨V,hfin,hsub,hcov⟩
    let W : Set (Set X) := {O | O ∈ V ∧ O.Nonempty}
    have hWfin : W.Finite := hfin.subset fun _ hO => hO.1
    haveI : Finite W := hWfin
    refine ⟨W,?_,locallyFinite_of_finite _,?_,?_⟩
    · intro O hO
      exact ⟨ho O (hsub hO.1),hO.2⟩
    · intro x
      obtain ⟨O,hO,hx⟩ := hcov x
      exact ⟨O,⟨hO,⟨x,hx⟩⟩,hx⟩
    · intro O hO
      exact ⟨O,hsub hO.1,Subset.rfl⟩

def star (U : Set (Set X)) (A : Set X) : Set X :=
  {x | ∃ O ∈ U, x ∈ O ∧ (O ∩ A).Nonempty}

def iterStar (U : Set (Set X)) : ℕ → Set X → Set X
  | 0, A => A
  | n+1, A => star U (iterStar U n A)

omit [TopologicalSpace X] in
theorem iterStar_sUnion (U : Set (Set X)) (n : ℕ) (A : Set (Set X)) (x : X) :
    x ∈ iterStar U n (⋃₀ A) ↔ ∃ B ∈ A, x ∈ iterStar U n B := by
  induction n generalizing x with
  | zero => exact mem_sUnion
  | succ n ih =>
    constructor
    · rintro ⟨O,hO,hx,z,hz,hza⟩
      obtain ⟨B,hB,hzB⟩ := (ih z).mp hza
      exact ⟨B,hB,O,hO,hx,z,hz,hzB⟩
    · rintro ⟨B,hB,O,hO,hx,z,hz,hzB⟩
      exact ⟨O,hO,hx,z,hz,(ih z).mpr ⟨B,hB,hzB⟩⟩

theorem iterStar_open (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O)
    (n : ℕ) (A : Set X) : IsOpen (iterStar U (n+1) A) := by
  have he : iterStar U (n+1) A =
      ⋃₀ {O | O ∈ U ∧ (O ∩ iterStar U n A).Nonempty} := by
    ext x
    constructor
    · rintro ⟨O,hO,hx,hi⟩
      exact mem_sUnion.mpr ⟨O,⟨hO,hi⟩,hx⟩
    · intro hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
      exact ⟨O,hO.1,hxO,hO.2⟩
  rw [he]
  exact isOpen_sUnion fun O hO => ho O hO.1

theorem star_refinement_budget_iff (h : NoInfiniteLF X)
    (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O)
    (n : ℕ) (C : Set (Set X)) :
    LFRefinement ((fun A => iterStar U (n+1) A) '' C) ↔
      ∃ F : Set (Set X), F.Finite ∧ F ⊆ C ∧
        iterStar U (n+1) (⋃₀ F) = univ := by
  classical
  have hop : ∀ O ∈ ((fun A => iterStar U (n+1) A) '' C), IsOpen O := by
    rintro O ⟨A,_,rfl⟩
    exact iterStar_open U ho n A
  rw [finite_refinement_iff h _ hop]
  constructor
  · rintro ⟨V,hfin,hsub,hcov⟩
    haveI : Finite V := hfin
    have hex : ∀ O : V, ∃ A ∈ C, iterStar U (n+1) A = O.val :=
      fun O => hsub O.property
    choose a ha he using hex
    refine ⟨range a,finite_range a,?_,eq_univ_of_forall ?_⟩
    · rintro A ⟨O,rfl⟩
      exact ha O
    · intro x
      obtain ⟨O,hO,hx⟩ := hcov x
      apply (iterStar_sUnion U (n+1) (range a) x).mpr
      exact ⟨a ⟨O,hO⟩,⟨⟨O,hO⟩,rfl⟩,by simpa only [he] using hx⟩
  · rintro ⟨F,hfin,hsub,he⟩
    refine ⟨(fun A => iterStar U (n+1) A) '' F,hfin.image _,image_mono hsub,?_⟩
    intro x
    have hx : x ∈ iterStar U (n+1) (⋃₀ F) := by rw [he]; trivial
    obtain ⟨A,hA,hxA⟩ := (iterStar_sUnion U (n+1) F x).mp hx
    exact ⟨iterStar U (n+1) A,⟨A,hA,rfl⟩,hxA⟩

/-- The actual image family remains locally finite under a closed map
with compact fibers. Openness of the map is only needed for open images. -/
theorem compactFiber_closedMap_locallyFinite_image
    {Y : Type v} [TopologicalSpace Y] {ι : Type w}
    (f : X → Y) (hf : IsClosedMap f)
    (hc : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (V : ι → Set X) (hV : LocallyFinite V) :
    LocallyFinite (fun i => f '' V i) := by
  classical
  intro y
  choose N hN hfin using hV
  let O : X → Set X := fun x => interior (N x)
  have hOx (x : X) : x ∈ O x := mem_interior_iff_mem_nhds.mpr (hN x)
  have hcov : f ⁻¹' {y} ⊆ ⋃ x : X, O x :=
    fun x _ => mem_iUnion.mpr ⟨x,hOx x⟩
  obtain ⟨F,hF⟩ := (hc y).elim_finite_subcover O
    (fun _ => isOpen_interior) hcov
  let L := ⋃ x ∈ F, O x
  have hLo : IsOpen L := isOpen_iUnion fun x =>
    isOpen_iUnion fun _ => isOpen_interior
  let W := (f '' Lᶜ)ᶜ
  have hWo : IsOpen W := (hf _ hLo.isClosed_compl).isOpen_compl
  have hyW : y ∈ W := by
    rintro ⟨x,hx,hxy⟩
    exact hx (hF (by simpa using hxy))
  have hfinite : (⋃ x ∈ F, {i | (V i ∩ N x).Nonempty}).Finite :=
    F.finite_toSet.biUnion fun x _ => hfin x
  refine ⟨W,hWo.mem_nhds hyW,hfinite.subset ?_⟩
  intro i hi
  obtain ⟨z,⟨x,hx,hxz⟩,hzW⟩ := hi
  have hxL : x ∈ L := by
    by_contra hn
    exact hzW ⟨x,hn,hxz⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hxL
  obtain ⟨htF,hxt⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨htF,x,hx,interior_subset hxt⟩⟩

#print axioms locallyFinite_family_finite
#print axioms finite_refinement_iff
#print axioms iterStar_sUnion
#print axioms star_refinement_budget_iff
#print axioms compactFiber_closedMap_locallyFinite_image
end StarRefinementRecovery
