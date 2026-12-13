import OrderedCuts
import MonotoneBook

open TopologicalSpace Set OrderedCuts Topology
namespace Slice
universe u
variable {X T : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
  [TopologicalSpace T]

def PCB (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ x, {U ∈ B | x ∈ U}.Countable

theorem fiberCount {I : Type u} {V : I → Set T} (hl : LocallyFinite V)
    {F : Set T} (hf : IsLindelof F) : {i | (V i ∩ F).Nonempty}.Countable := by
  choose W hw hfin using hl
  obtain ⟨D,hd,hc⟩ := hf.elim_nhds_subcover' (fun x _ => W x) (fun x _ => hw x)
  have count : (⋃ x ∈ D, {i | (V i ∩ W x.val).Nonempty}).Countable :=
    Set.Countable.biUnion hd (fun x _ => (hfin x.val).countable)
  apply count.mono
  rintro i ⟨y,hy,hf'⟩
  obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (hc hf')
  exact mem_iUnion₂.mpr ⟨x,hx,y,hy,hy'⟩

theorem rays {B : Set (Set X)} (ho : ∀ U ∈ B, IsOpen U)
    (hc : ∀ x, {U ∈ B | x ∈ U}.Countable)
    (hr : ∀ x y : X, x < y → ∃ U ∈ B, x ∈ U ∧ U ⊆ Iio y)
    (hl : ∀ x y : X, y < x → ∃ U ∈ B, x ∈ U ∧ U ⊆ Ioi y) : PCB X := by
  have ht : (inferInstance : TopologicalSpace X) = generateFrom B := by
    apply le_antisymm (le_generateFrom ho)
    rw [OrderTopology.topology_eq_generate_intervals (α := X)]
    apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ ⟨a,rfl|rfl⟩
    · letI := generateFrom B
      change IsOpen (Ioi a)
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨U,hu,hx',hs⟩ := hl x a hx
      exact ⟨U,hs,isOpen_generateFrom_of_mem hu,hx'⟩
    · letI := generateFrom B
      change IsOpen (Iio a)
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨U,hu,hx',hs⟩ := hr x a hx
      exact ⟨U,hs,isOpen_generateFrom_of_mem hu,hx'⟩
  refine ⟨_,isTopologicalBasis_of_subbasis ht,fun x => ?_⟩
  apply ((countable_setOf_finite_subset (hc x)).image sInter).mono
  rintro _ ⟨⟨F,⟨hF,hb⟩,rfl⟩,hx⟩
  exact ⟨F,⟨hF,fun U hu => ⟨hb hu,mem_sInter.mp hx U hu⟩⟩,rfl⟩

theorem projected [ParacompactSpace T] (p q : T → X)
    (hp : Continuous p) (hq : Continuous q) (po : IsOpenMap p)
    (hf : ∀ x, IsLindelof (p ⁻¹' {x})) (hne : ∀ t, p t ≠ q t)
    (right : ∀ x y, x < y → ∃ t, p t = x ∧ x < q t ∧ q t ≤ y)
    (left : ∀ x y, y < x → ∃ t, p t = x ∧ y ≤ q t ∧ q t < x) : PCB X := by
  classical
  let R := fun i : Cut X => (fun t => (p t,q t)) ⁻¹' rect i
  have hR : ∀ i, IsOpen (R i) :=
    fun i => (rect_open (fun _ => isOpen_Iio) (fun _ => isOpen_Ioi) i).preimage (hp.prodMk hq)
  have cover : ⋃ i, R i = univ := by
    apply eq_univ_of_forall
    intro t
    rcases lt_or_gt_of_ne (hne t) with h|h
    · obtain ⟨i,a,b⟩ := cut_exists _ _ h
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨a,b⟩⟩
    · obtain ⟨i,a,b⟩ := cut_exists _ _ h
      exact mem_iUnion.mpr ⟨i,Or.inr ⟨b,a⟩⟩
  obtain ⟨I,V,ho,hv,hf',hs⟩ := ParacompactSpace.locallyFinite_refinement _ R hR cover
  choose c hc using hs
  let L := fun i => p '' V i ∩ Iio (c i).b
  let G := fun i => p '' V i ∩ Ioi (c i).a
  have pick (t : T) : ∃ i, t ∈ V i := mem_iUnion.mp (hv.symm ▸ mem_univ t)
  refine rays (B := range L ∪ range G) ?_ ?_ ?_ ?_
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (po _ (ho i)).inter isOpen_Iio
    · exact (po _ (ho i)).inter isOpen_Ioi
  · intro x
    have count := fiberCount hf' (hf x)
    apply ((count.image L).union (count.image G)).mono
    rintro _ ⟨⟨i,rfl⟩|⟨i,rfl⟩,h⟩
    · obtain ⟨t,ht,he⟩ := h.1
      exact Or.inl ⟨i,⟨t,ht,he⟩,rfl⟩
    · obtain ⟨t,ht,he⟩ := h.1
      exact Or.inr ⟨i,⟨t,ht,he⟩,rfl⟩
  · intro x y h
    obtain ⟨t,rfl,ht,hy⟩ := right x y h
    obtain ⟨i,hi⟩ := pick t
    rcases hc i hi with ab|ba
    · refine ⟨L i,Or.inl (mem_range_self _),⟨⟨t,hi,rfl⟩,ab.1⟩,fun z hz => ?_⟩
      exact ((cut_between (c i) z (q t) hz.2 ab.2).1.trans_lt ab.2).trans_le hy
    · exact ((c i).gap (p t) ba.1 (ht.trans ba.2)).elim
  · intro x y h
    obtain ⟨t,rfl,hy,ht⟩ := left x y h
    obtain ⟨i,hi⟩ := pick t
    rcases hc i hi with ab|ba
    · exact ((c i).gap (q t) ab.2 (ht.trans ab.1)).elim
    · refine ⟨G i,Or.inr (mem_range_self _),⟨⟨t,hi,rfl⟩,ba.1⟩,fun z hz => ?_⟩
      exact (hy.trans (cut_between (c i) (q t) z ba.2 hz.2).1).trans_lt hz.2

#print axioms fiberCount
#print axioms rays
#print axioms projected
end Slice
namespace Slice
variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

theorem testSpace (S : Set (X × X)) [ParacompactSpace S]
    (ne : ∀ z ∈ S, z.1 ≠ z.2)
    (po : IsOpenMap (fun z : S => z.val.1))
    (hf : ∀ x, IsLindelof {y | (x,y) ∈ S})
    (hr : ∀ x y : X, x < y → ∃ z, (x,z) ∈ S ∧ x < z ∧ z ≤ y)
    (hl : ∀ x y : X, y < x → ∃ z, (x,z) ∈ S ∧ y ≤ z ∧ z < x) : PCB X := by
  apply projected (fun z : S => z.val.1) (fun z : S => z.val.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
    po _ (fun z => ne _ z.property)
  · intro x y h
    obtain ⟨z,hz,h'⟩ := hr x y h
    exact ⟨⟨(x,z),hz⟩,rfl,h'⟩
  · intro x y h
    obtain ⟨z,hz,h'⟩ := hl x y h
    exact ⟨⟨(x,z),hz⟩,rfl,h'⟩
  · intro x
    apply Subtype.isLindelof_iff.mpr
    have e : (Subtype.val : S → X × X) '' ((fun z : S => z.val.1) ⁻¹' {x}) =
        (fun y => (x,y)) '' {y | (x,y) ∈ S} := by
      ext p
      constructor
      · rintro ⟨⟨⟨a,b⟩,hs⟩,ha,rfl⟩
        change a = x at ha
        subst a
        exact ⟨b,hs,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨(x,y),hy⟩,rfl,rfl⟩
    rw [e]
    exact (hf x).image (continuous_const.prodMk continuous_id)

theorem deletedSquare [ParacompactSpace {p : X × X | p.1 ≠ p.2}]
    (hf : ∀ x : X, IsLindelof {y | x ≠ y}) : PCB X := by
  let S := {p : X × X | p.1 ≠ p.2}
  have h : IsOpen S := isOpen_ne_fun continuous_fst continuous_snd
  exact testSpace S (fun _ hp => hp)
    (isOpenMap_fst.comp h.isOpenMap_subtype_val) hf
    (fun _ y he => ⟨y,he.ne,he,le_rfl⟩) (fun _ y he => ⟨y,he.ne',le_rfl,he⟩)

#print axioms testSpace
#print axioms deletedSquare
end Slice

namespace Slice
open HereditaryCompression SouslinRepair
universe v
variable {Y : Type v} [TopologicalSpace Y]

theorem fromTrace {A : Set Y} (h : LindelofTrace A) : IsLindelof A := by
  classical
  apply isLindelof_of_countable_subcover
  intro I U ho hcov
  obtain ⟨W,hw,hwc,hcover⟩ := h (range U) (by rintro _ ⟨i,rfl⟩; exact ho i)
    (fun x hx => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
      exact ⟨_,mem_range_self i,hi⟩)
  have pick (s : W) : ∃ i, U i = s.val := hw s.property
  choose g hg using pick
  letI := hwc.to_subtype
  refine ⟨range g,countable_range _,fun x hx => ?_⟩
  obtain ⟨s,hs,hx'⟩ := hcover x hx
  refine mem_iUnion₂.mpr ⟨_,mem_range_self (f := g) ⟨s,hs⟩,?_⟩
  rw [hg]
  exact hx'

variable {X : Type v} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

theorem P21_ccc [ParacompactSpace {p : X × X | p.1 ≠ p.2}]
    (hc : ConePruning.CCC X) : PCB X :=
  deletedSquare (fun _ => fromTrace (ccc_go_hereditary (LeanCompletion.lots_convexLocal X) hc _))

theorem P21_sh [ParacompactSpace {p : X × X | p.1 ≠ p.2}]
    (sh : SouslinLOTS.{v}) (hc : ConePruning.CCC X) :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ B.Countable := by
  obtain ⟨B,hb,hc'⟩ := P21_ccc hc
  obtain ⟨D,hd,hden⟩ := sh X hc
  refine ⟨B,hb,?_⟩
  apply ((Set.Countable.biUnion hd (fun x _ => hc' x)).insert ∅).mono
  intro U hu
  by_cases h : U = ∅
  · exact Or.inl h
  obtain ⟨x,hx,hxd⟩ := hden.inter_open_nonempty U (hb.isOpen hu) (nonempty_iff_ne_empty.mpr h)
  exact Or.inr (mem_iUnion₂.mpr ⟨x,hxd,hu,hx⟩)

#print axioms fromTrace
#print axioms P21_ccc
#print axioms P21_sh
end Slice
