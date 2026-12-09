import Mathlib

/-! Chapter 1, questions 11(a,b), printed problems 18–19.
A countable collection of ordered cuts meeting every nonsingleton
open convex interval is extracted from a dense Lindelöf off-diagonal
subspace. The remaining obstacle is the isolated points. -/
namespace OrderedCuts
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

def ConvexOpenBasis (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U,
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ z : X, a ≤ z → z ≤ b → z ∈ V

structure Cut (X : Type u) [LinearOrder X] where
  a : X
  b : X
  le : a ≤ b
  gap : ∀ z : X, a < z → z < b → False

def rect (i : Cut X) : Set (X × X) :=
  (Iio i.b ×ˢ Ioi i.a) ∪ (Ioi i.a ×ˢ Iio i.b)

omit [TopologicalSpace X] in
theorem cut_exists (x y : X) (h : x<y) :
    ∃ i : Cut X, x < i.b ∧ i.a < y := by
  classical
  by_cases hm : ∃ z : X, x<z ∧ z<y
  · obtain ⟨z,hxz,hzy⟩ := hm
    exact ⟨⟨z,z,le_rfl,fun t ht ht' => (not_lt_of_ge ht.le) ht'⟩,hxz,hzy⟩
  · exact ⟨⟨x,y,h.le,fun z hz hz' => hm ⟨z,hz,hz'⟩⟩,h,h⟩

omit [TopologicalSpace X] in
theorem cut_between (i : Cut X) (x y : X) (hx : x < i.b) (hy : i.a < y) :
    x ≤ i.a ∧ i.a ≤ y := by
  refine ⟨le_of_not_gt (fun hh => i.gap x hh hx),hy.le⟩

theorem rect_open (hlo : ∀ a : X, IsOpen (Iio a))
    (hhi : ∀ a : X, IsOpen (Ioi a)) (i : Cut X) : IsOpen (rect i) :=
  ((hlo _).prod (hhi _)).union ((hhi _).prod (hlo _))

omit [TopologicalSpace X] in
theorem rect_cover {D : Set (X × X)} (hD : ∀ z ∈ D, z.1 ≠ z.2) :
    D ⊆ ⋃ i : Cut X, rect i := by
  intro z hz
  rcases lt_or_gt_of_ne (hD z hz) with h | h
  · obtain ⟨i,h1,h2⟩ := cut_exists z.1 z.2 h
    exact mem_iUnion.mpr ⟨i,Or.inl ⟨h1,h2⟩⟩
  · obtain ⟨i,h1,h2⟩ := cut_exists z.2 z.1 h
    exact mem_iUnion.mpr ⟨i,Or.inr ⟨h2,h1⟩⟩

def Iso (X : Type u) [TopologicalSpace X] : Set X :=
  {x | IsOpen ({x} : Set X)}

theorem countable_interval_witnesses
    (hlo : ∀ a : X, IsOpen (Iio a)) (hhi : ∀ a : X, IsOpen (Ioi a))
    (D : Set (X × X)) (hD : ∀ z ∈ D, z.1 ≠ z.2)
    (hL : IsLindelof D)
    (hdense : ∀ x y : X, x ≠ y → (x,y) ∈ closure D) :
    ∃ E : Set X, E.Countable ∧
      ∀ V : Set X, IsOpen V →
        (∀ a ∈ V, ∀ b ∈ V, ∀ z : X, a ≤ z → z ≤ b → z ∈ V) →
        ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (V ∩ E).Nonempty := by
  obtain ⟨J,hJ,hcover⟩ := hL.elim_countable_subcover rect (rect_open hlo hhi) (rect_cover hD)
  refine ⟨Cut.a '' J,hJ.image Cut.a,?_⟩
  intro V hV hconv x hx y hy hxy
  obtain ⟨z,hzV,hzD⟩ := mem_closure_iff.mp (hdense x y hxy) (V ×ˢ V)
    (hV.prod hV) ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hzD)
  obtain ⟨hiJ,hir⟩ := mem_iUnion.mp hi
  refine ⟨i.a,?_,⟨i,hiJ,rfl⟩⟩
  rcases hir with hf | hr
  · have hh := cut_between i z.1 z.2 hf.1 hf.2
    exact hconv z.1 hzV.1 z.2 hzV.2 i.a hh.1 hh.2
  · have hh := cut_between i z.2 z.1 hr.2 hr.1
    exact hconv z.2 hzV.2 z.1 hzV.1 i.a hh.1 hh.2

theorem dense_offdiag_countable_plus_isolated
    (hlo : ∀ a : X, IsOpen (Iio a)) (hhi : ∀ a : X, IsOpen (Ioi a))
    (hb : ConvexOpenBasis X)
    (D : Set (X × X)) (hD : ∀ z ∈ D, z.1 ≠ z.2)
    (hL : IsLindelof D)
    (hdense : ∀ x y : X, x ≠ y → (x,y) ∈ closure D) :
    ∃ E : Set X, E.Countable ∧ Dense (E ∪ Iso X) := by
  classical
  obtain ⟨E,hE,hmeet⟩ := countable_interval_witnesses hlo hhi D hD hL hdense
  refine ⟨E,hE,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V,hV,hxV,hVU,hconv⟩ := hb U hU x hx
  by_cases hsingle : ∀ y ∈ V, y=x
  · have he : V = {x} := by
      ext y
      constructor
      · exact fun hy => hsingle y hy
      · intro hy
        have hy' : y=x := hy
        simpa only [hy'] using hxV
    have hi : x ∈ Iso X := by
      change IsOpen ({x} : Set X)
      rwa [← he]
    exact ⟨x,hx,Or.inr hi⟩
  · push_neg at hsingle
    obtain ⟨y,hy,hne⟩ := hsingle
    obtain ⟨z,hzV,hzE⟩ := hmeet V hV hconv x hxV y hy hne.symm
    exact ⟨z,hVU hzV,Or.inl hzE⟩

theorem p18_countable_isolated
    (hlo : ∀ a : X, IsOpen (Iio a)) (hhi : ∀ a : X, IsOpen (Ioi a))
    (hb : ConvexOpenBasis X) (hi : (Iso X).Countable)
    (D : Set (X × X)) (hD : ∀ z ∈ D, z.1 ≠ z.2)
    (hL : IsLindelof D)
    (hdense : ∀ x y : X, x ≠ y → (x,y) ∈ closure D) :
    ∃ E : Set X, E.Countable ∧ Dense E := by
  obtain ⟨E,hE,hd⟩ := dense_offdiag_countable_plus_isolated hlo hhi hb D hD hL hdense
  exact ⟨E ∪ Iso X,hE.union hi,hd⟩

/-- The countable chain condition in the explicit disjoint-open-family
form suffices, since distinct open singletons are disjoint. -/
def CCC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (I : Set X) (U : X → Set X),
    (∀ i ∈ I, IsOpen (U i) ∧ (U i).Nonempty) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (U j)) →
    I.Countable

omit [LinearOrder X] in
theorem iso_countable_of_CCC (h : CCC X) : (Iso X).Countable := by
  apply h (Iso X) (fun x => {x})
  · intro i hi
    exact ⟨hi,⟨i,rfl⟩⟩
  · intro i _ j _ hij
    exact Set.disjoint_singleton.mpr hij

theorem p19_no_dense_lindelof_of_CCC_nonseparable
    (hlo : ∀ a : X, IsOpen (Iio a)) (hhi : ∀ a : X, IsOpen (Ioi a))
    (hb : ConvexOpenBasis X) (hc : CCC X)
    (hn : ¬ ∃ E : Set X, E.Countable ∧ Dense E) :
    ¬ ∃ D : Set (X × X), (∀ z ∈ D, z.1 ≠ z.2) ∧ IsLindelof D ∧
      (∀ x y : X, x ≠ y → (x,y) ∈ closure D) := by
  rintro ⟨D,hD,hL,hd⟩
  exact hn (p18_countable_isolated hlo hhi hb (iso_countable_of_CCC hc) D hD hL hd)

#print axioms countable_interval_witnesses
#print axioms dense_offdiag_countable_plus_isolated
#print axioms p18_countable_isolated
#print axioms p19_no_dense_lindelof_of_CCC_nonseparable
end OrderedCuts
