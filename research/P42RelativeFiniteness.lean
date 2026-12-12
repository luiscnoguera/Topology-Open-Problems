import Mathlib

namespace P42RelativeFiniteness

open Set Filter Topology
universe u v w
variable {X : Type u} [TopologicalSpace X]

def Star (U : Set (Set X)) (A : Set X) : Set X :=
  {x | ∃ O ∈ U, x ∈ O ∧ (O ∩ A).Nonempty}

def DoubleStar (U : Set (Set X)) (A : Set X) : Set X :=
  Star U (Star U A)

def RelFeeble (A : Set X) : Prop :=
  ∀ V : ℕ → Set X, (∀ i, IsOpen (V i)) →
    (∀ i, (V i ∩ A).Nonempty) → ¬ LocallyFinite V

/-- A whole open cover member meeting both chosen labels is impossible.
The sequence need only omit earlier double stars at its chosen points. -/
theorem separated_labels_locallyFinite
    (U : Set (Set X)) (ho : ∀ W ∈ U, IsOpen W)
    (hc : ∀ x : X, ∃ W ∈ U, x ∈ W)
    (C : ℕ → Set X) (p : ℕ → X)
    (hC : ∀ i, C i ∈ U) (hp : ∀ i, p i ∈ C i)
    (havoid : ∀ i j, i < j → p j ∉ DoubleStar U (C i)) :
    LocallyFinite C := by
  classical
  intro x
  obtain ⟨W,hW,hx⟩ := hc x
  have hpair (i j : ℕ) (hij : i < j) (hi : (C i ∩ W).Nonempty)
      (hj : (C j ∩ W).Nonempty) : False := by
    obtain ⟨z,hzC,hzW⟩ := hj
    have hzStar : z ∈ Star U (C i) :=
      ⟨W,hW,hzW,by simpa only [inter_comm] using hi⟩
    exact havoid i j hij ⟨C j,hC j,hp j,z,hzC,hzStar⟩
  refine ⟨W,(ho W hW).mem_nhds hx,?_⟩
  by_cases h : ({i | (C i ∩ W).Nonempty} : Set ℕ).Nonempty
  · obtain ⟨i,hi⟩ := h
    refine (finite_singleton i).subset ?_
    intro j hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hpair i j hlt hi hj).elim
    · exact mem_singleton_iff.mpr heq.symm
    · exact (hpair j i hgt hj hi).elim
  · simpa only [Set.not_nonempty_iff_eq_empty.mp h] using (finite_empty : (∅ : Set ℕ).Finite)

/-- A finite radius-two covering budget on a relatively feebly compact
subset; no compactness of the intrinsic subspace topology is assumed. -/
theorem finite_doubleStar_budget {A : Set X} (hA : RelFeeble A)
    (U : Set (Set X)) (ho : ∀ W ∈ U, IsOpen W)
    (hc : ∀ x : X, ∃ W ∈ U, x ∈ W) :
    ∃ F : Finset U, ∀ x ∈ A, ∃ W ∈ F, x ∈ DoubleStar U W.val := by
  classical
  by_contra! h
  have hex (F : Finset U) :
      ∃ p : X × U, p.1 ∈ A ∧ p.1 ∈ p.2.val ∧
        ∀ W ∈ F, p.1 ∉ DoubleStar U W.val := by
    obtain ⟨x,hx,ha⟩ := h F
    obtain ⟨W,hW,hxW⟩ := hc x
    exact ⟨(x,⟨W,hW⟩),hx,hxW,ha⟩
  choose pick hP hM hN using hex
  let accum : ℕ → Finset U := Nat.rec ∅ fun _ F => insert (pick F).2 F
  have hm (n : ℕ) : accum n ⊆ accum (n+1) := by
    intro C hC
    change C ∈ insert (pick (accum n)).2 (accum n)
    exact Finset.mem_insert_of_mem hC
  have hmono : Monotone accum := monotone_nat_of_le_succ hm
  let V (n : ℕ) : Set X := (pick (accum n)).2.val
  let p (n : ℕ) : X := (pick (accum n)).1
  have hs : LocallyFinite V := by
    refine separated_labels_locallyFinite U ho hc V p
      (fun n => (pick (accum n)).2.property) (fun n => hM (accum n)) ?_
    intro i j hij
    have hi : (pick (accum i)).2 ∈ accum (i+1) := by
      change (pick (accum i)).2 ∈ insert (pick (accum i)).2 (accum i)
      exact Finset.mem_insert_self _ _
    exact hN (accum j) _ (hmono hij hi)
  exact hA V (fun n => ho _ (pick (accum n)).2.property)
    (fun n => ⟨p n,hM (accum n),hP (accum n)⟩) hs

/-- Sequence form of countable compactness, localized to the ambient space:
every sequence in the set has a point of the set whose every neighborhood
meets infinitely many of its terms. -/
def SequenceClusters (A : Set X) : Prop :=
  ∀ z : ℕ → X, (∀ n, z n ∈ A) →
    ∃ x ∈ A, ∀ N ∈ 𝓝 x, Set.Infinite {n | z n ∈ N}

theorem finite_closure_contacts {ι : Type w} {A : Set X}
    (hA : SequenceClusters A) (V : ι → Set X) (hV : LocallyFinite V) :
    {i | (closure (V i) ∩ A).Nonempty}.Finite := by
  classical
  let T : Set ι := {i | (closure (V i) ∩ A).Nonempty}
  change T.Finite
  by_contra hT
  let e : ℕ ↪ T := Set.Infinite.natEmbedding T hT
  have hchoose (n : ℕ) : ∃ x : X, x ∈ closure (V (e n).val) ∧ x ∈ A :=
    (e n).property
  choose z hz hzA using hchoose
  obtain ⟨x,_,hx⟩ := hA z hzA
  let I : ℕ → ι := fun n => (e n).val
  have hI : Function.Injective I := Subtype.val_injective.comp e.injective
  obtain ⟨N,hN,hfin⟩ := hV.closure x
  have hpre : (I ⁻¹' {i | (closure (V i) ∩ N).Nonempty}).Finite :=
    hfin.preimage hI.injOn
  exact (hx N hN) (hpre.subset fun n hn => ⟨z n,hz n,hn⟩)

/-- If all fibers limit a locally finite family's closure contacts to finitely
many, a closed quotient preserves local finiteness of the image family. -/
theorem closedMap_finiteContacts_image {Y : Type v} [TopologicalSpace Y] {ι : Type w}
    (f : X → Y) (hclosed : IsClosedMap f) (V : ι → Set X) (hV : LocallyFinite V)
    (hcontact : ∀ y : Y, {i | (closure (V i) ∩ f ⁻¹' {y}).Nonempty}.Finite) :
    LocallyFinite (fun i => f '' V i) := by
  classical
  intro y
  let Good : Set ι := {i | (closure (V i) ∩ f ⁻¹' {y}).Nonempty}
  let K : Set X := ⋃ i : (Goodᶜ : Set ι), closure (V i.val)
  have hKclosed : IsClosed K := by
    apply LocallyFinite.isClosed_iUnion
    · exact hV.closure.comp_injective Subtype.val_injective
    · intro i
      exact isClosed_closure
  let W := (f '' K)ᶜ
  have hWo : IsOpen W := (hclosed _ hKclosed).isOpen_compl
  have hyW : y ∈ W := by
    rintro ⟨x,hx,hxy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property ⟨x,hi,by simpa using hxy⟩
  refine ⟨W,hWo.mem_nhds hyW,(hcontact y).subset ?_⟩
  intro i hi
  by_cases hig : i ∈ Good
  · exact hig
  · exfalso
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := hi
    have hxK : x ∈ K :=
      mem_iUnion.mpr ⟨⟨i,hig⟩,subset_closure hx⟩
    exact hz ⟨x,hxK,rfl⟩

theorem closedMap_countableClusterFibers_image {Y : Type v} [TopologicalSpace Y] {ι : Type w}
    (f : X → Y) (hf : IsClosedMap f) (hc : ∀ y : Y, SequenceClusters (f ⁻¹' {y}))
    (V : ι → Set X) (hV : LocallyFinite V) :
    LocallyFinite (fun i => f '' V i) :=
  closedMap_finiteContacts_image f hf V hV (fun y => finite_closure_contacts (hc y) V hV)

theorem star_isOpen (U : Set (Set X)) (ho : ∀ W ∈ U, IsOpen W) (A : Set X) :
    IsOpen (Star U A) := by
  rw [show Star U A = ⋃ W : {W // W ∈ U ∧ (W ∩ A).Nonempty}, W.val by
    ext x
    constructor
    · rintro ⟨W,hW,hx,hi⟩
      exact mem_iUnion.mpr ⟨⟨W,hW,hi⟩,hx⟩
    · intro hx
      obtain ⟨W,hxW⟩ := mem_iUnion.mp hx
      exact ⟨W.val,W.property.1,hxW,W.property.2⟩]
  exact isOpen_iUnion fun W => ho _ W.property.1

/-- The exact all-cover 5/2 upper bound, using indexed open refinements. -/
theorem closedMap_relativeFeebleFibers_twoHalf
    {Y : Type v} [TopologicalSpace Y] [ParacompactSpace Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f)
    (hbounded : ∀ y : Y, RelFeeble (f ⁻¹' {y}))
    (U : Set (Set X)) (ho : ∀ W ∈ U, IsOpen W)
    (hc : ∀ x : X, ∃ W ∈ U, x ∈ W) :
    ∃ (ι : Type (max u v)) (V : ι → Set X),
      (∀ i, IsOpen (V i)) ∧ (⋃ i, V i = univ) ∧ LocallyFinite V ∧
        (∀ i, ∃ W ∈ U, V i ⊆ DoubleStar U W) := by
  classical
  choose F hF using fun y => finite_doubleStar_budget (hbounded y) U ho hc
  let G (y : Y) : Set X := ⋃ W : (F y : Set U), DoubleStar U W.val.val
  have hGo (y : Y) : IsOpen (G y) :=
    isOpen_iUnion fun _ => star_isOpen U ho _
  let N (y : Y) : Set Y := (f '' (G y)ᶜ)ᶜ
  have hNo (y : Y) : IsOpen (N y) := (hclosed _ (hGo y).isClosed_compl).isOpen_compl
  have hyN (y : Y) : y ∈ N y := by
    rintro ⟨x,hx,rfl⟩
    obtain ⟨W,hW,hxW⟩ := hF (f x) x (by simp)
    exact hx (mem_iUnion.mpr ⟨⟨W,hW⟩,hxW⟩)
  obtain ⟨R,hRo,hRc,hRf,hRn⟩ := precise_refinement N hNo
    (eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y,hyN y⟩)
  let I : Type (max u v) := Σ y : Y, (F y : Set U)
  let V (i : I) : Set X := f ⁻¹' R i.1 ∩ DoubleStar U i.2.val.val
  refine ⟨I,V,fun i => ((hRo i.1).preimage hf).inter (star_isOpen U ho _),?_,?_,?_⟩
  · refine eq_univ_of_forall fun x => ?_
    have hfx : f x ∈ ⋃ y, R y := by rw [hRc]; trivial
    obtain ⟨y,hy⟩ := mem_iUnion.mp hfx
    have hxG : x ∈ G y := by
      by_contra hx
      exact (hRn y hy) ⟨x,hx,rfl⟩
    obtain ⟨W,hxW⟩ := mem_iUnion.mp hxG
    exact mem_iUnion.mpr ⟨⟨y,W⟩,hy,hxW⟩
  · intro x
    have hlf : LocallyFinite (fun y => f ⁻¹' R y) :=
      hRf.preimage_continuous hf
    obtain ⟨O,hO,hfin⟩ := hlf x
    let lift (y : Y) (W : (F y : Set U)) : I := ⟨y,W⟩
    have hbound : (⋃ y ∈ {y | (f ⁻¹' R y ∩ O).Nonempty}, range (lift y)).Finite :=
      hfin.biUnion (t := fun y => range (lift y)) fun y _ => by
        haveI : Finite (F y : Set U) := (F y).finite_toSet
        exact finite_range (lift y)
    refine ⟨O,hO,hbound.subset ?_⟩
    intro i hi
    obtain ⟨z,hzV,hzO⟩ := hi
    exact mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨⟨z,hzV.1,hzO⟩,⟨i.2,rfl⟩⟩⟩
  · intro i
    exact ⟨i.2.val.val,i.2.val.property,inter_subset_right⟩

#print axioms separated_labels_locallyFinite
#print axioms finite_doubleStar_budget
#print axioms finite_closure_contacts
#print axioms closedMap_finiteContacts_image
#print axioms closedMap_countableClusterFibers_image
#print axioms closedMap_relativeFeebleFibers_twoHalf

end P42RelativeFiniteness
