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

end OrderedCuts

namespace LexTriple
open Set Topology Prod.Lex
set_option autoImplicit false
set_option warningAsError true
noncomputable section
abbrev L := EReal ×ₗ Fin 3

def pt (a : EReal) (i : Fin 3) : L := toLex (a,i)
def fst (x : L) : EReal := (ofLex x).1
def snd (x : L) : Fin 3 := (ofLex x).2

theorem pt_fst (a : EReal) (i : Fin 3) : fst (pt a i)=a := rfl
theorem pt_snd (a : EReal) (i : Fin 3) : snd (pt a i)=i := rfl
theorem pt_eta (x : L) : pt (fst x) (snd x)=x := rfl

theorem le_lex (x y : L) : x ≤ y ↔ fst x < fst y ∨ fst x = fst y ∧ snd x ≤ snd y :=
  Prod.Lex.le_iff
theorem lt_lex (x y : L) : x < y ↔ fst x < fst y ∨ fst x = fst y ∧ snd x < snd y :=
  Prod.Lex.lt_iff
theorem fst_le {x y : L} (h : x ≤ y) : fst x ≤ fst y :=
  Prod.Lex.monotone_fst x y h
theorem pt_lt_of_lt (a b : EReal) (i j : Fin 3) (h : a<b) : pt a i < pt b j :=
  (lt_lex _ _).mpr (Or.inl h)

/-- Supremum of a lexicographic set: first take the supremum of its
base projections, then take the largest index occurring over it,
using index zero when that fiber is not met. -/
def baseSup (S : Set L) : EReal := sSup (fst '' S)
def fiberSup (S : Set L) : Fin 3 := by
  classical
  exact if pt (baseSup S) 2 ∈ S then 2 else if pt (baseSup S) 1 ∈ S then 1 else 0
def lexSup (S : Set L) : L := pt (baseSup S) (fiberSup S)

theorem fiber_le (S : Set L) (x : L) (hx : x∈S) (he : fst x=baseSup S) :
    snd x ≤ fiberSup S := by
  classical
  have hx' : pt (baseSup S) (snd x) ∈ S := by rw [← he,pt_eta]; exact hx
  unfold fiberSup
  split_ifs with h2 h1
  · exact Fin.le_last _
  · have hn : snd x ≠ 2 := fun e => h2 (e ▸ hx')
    have hh := Fin.is_lt (snd x)
    change (snd x).val ≤ 1
    have hne : (snd x).val ≠ 2 := by
      intro hh'
      apply hn
      exact Fin.ext hh'
    omega
  · have hn2 : snd x ≠ 2 := fun e => h2 (e ▸ hx')
    have hn1 : snd x ≠ 1 := fun e => h1 (e ▸ hx')
    have hh := Fin.is_lt (snd x)
    change (snd x).val ≤ 0
    have he2 : (snd x).val ≠ 2 := fun h => hn2 (Fin.ext h)
    have he1 : (snd x).val ≠ 1 := fun h => hn1 (Fin.ext h)
    omega

theorem lexSup_lub (S : Set L) : IsLUB S (lexSup S) := by
  classical
  constructor
  · intro x hx
    have h : fst x ≤ baseSup S := le_sSup ⟨x,hx,rfl⟩
    apply (le_lex _ _).mpr
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,fiber_le S x hx h⟩
  · intro y hy
    have h : baseSup S ≤ fst y := by
      apply sSup_le
      rintro _ ⟨x,hx,rfl⟩
      exact fst_le (hy hx)
    apply (le_lex _ _).mpr
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h,?_⟩
      change fiberSup S ≤ snd y
      unfold fiberSup
      split_ifs with h2 h1
      · have hh := (le_lex _ _).mp (hy h2)
        rcases hh with hh | hh
        · exact False.elim (h.not_lt hh)
        · exact hh.2
      · have hh := (le_lex _ _).mp (hy h1)
        rcases hh with hh | hh
        · exact False.elim (h.not_lt hh)
        · exact hh.2
      · exact Fin.zero_le _

def completeL : CompleteLinearOrder L where
  __ := (inferInstance : LinearOrder L)
  __ := (inferInstance : BoundedOrder L)
  __ := LinearOrder.toBiheytingAlgebra
  sSup := lexSup
  sInf := fun S => lexSup (lowerBounds S)
  le_sSup S _ ha := (lexSup_lub S).1 ha
  sSup_le S _ ha := (lexSup_lub S).2 ha
  sInf_le S _ ha := (lexSup_lub (lowerBounds S)).2 (fun _ hb => hb ha)
  le_sInf S _ ha := (lexSup_lub (lowerBounds S)).1 ha

local instance : TopologicalSpace L := Preorder.topology L
local instance : OrderTopology L := ⟨rfl⟩

theorem compact_L : CompactSpace L := by
  letI : CompleteLinearOrder L := completeL
  letI : OrderTopology L := ⟨rfl⟩
  exact compactSpace_of_completeLinearOrder

theorem middle_open (a : EReal) : IsOpen ({pt a 1} : Set L) := by
  have he : Ioo (pt a 0) (pt a 2) = {pt a 1} := by
    ext x
    constructor
    · intro hx
      have h1 : a ≤ fst x := fst_le hx.1.le
      have h2 : fst x ≤ a := fst_le hx.2.le
      have h : fst x=a := le_antisymm h2 h1
      have h0 := (lt_lex _ _).mp hx.1
      have h2' := (lt_lex _ _).mp hx.2
      have h01 : (0 : Fin 3) < snd x := (h0.resolve_left (fun hh => (lt_irrefl a) (by simpa only [pt_fst,h] using hh))).2
      have h12 : snd x < (2 : Fin 3) := (h2'.resolve_left (fun hh => (lt_irrefl a) (by simpa only [pt_fst,h] using hh))).2
      have hindex : snd x=1 := by
        apply Fin.ext
        change 0 < (snd x).val at h01
        change (snd x).val < 2 at h12
        omega
      change x=pt a 1
      rw [← pt_eta x,h,hindex]
    · intro hx
      have he : x=pt a 1 := hx
      subst x
      exact ⟨(lt_lex _ _).mpr (Or.inr ⟨rfl,by change (0 : Fin 3) < 1; decide⟩),
        (lt_lex _ _).mpr (Or.inr ⟨rfl,by change (1 : Fin 3) < 2; decide⟩)⟩
  rw [← he]
  exact isOpen_Ioo

theorem nonseparable : ¬ ∃ E : Set L, E.Countable ∧ Dense E := by
  rintro ⟨E,hE,hd⟩
  have hmem (a : ℝ) : pt (a : EReal) 1 ∈ E := by
    obtain ⟨x,hx,he⟩ := mem_closure_iff.mp (hd (pt (a : EReal) 1)) _ (middle_open _) rfl
    have hh : x=pt (a : EReal) 1 := hx
    rwa [hh] at he
  let f : ℝ → E := fun a => ⟨pt (a : EReal) 1,hmem a⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact EReal.coe_injective (congrArg (fun x : E => fst x.val) h)
  letI : Countable E := hE.to_subtype
  letI : Countable ℝ := hinj.countable
  exact not_countable (inferInstance : Countable ℝ)

/-- For non-extreme base coordinates, an outer point of a fiber can
be approached from other fibers. -/
theorem nearby_other (x : L) (hbot : fst x ≠ ⊥) (htop : fst x ≠ ⊤)
    (hi : snd x ≠ 1) (U : Set L) (hU : IsOpen U) (hx : x∈U) :
    ∃ y ∈ U, fst y ≠ fst x := by
  have hbl : pt ⊥ 0 < x := (lt_lex _ _).mpr (Or.inl (bot_lt_iff_ne_bot.mpr hbot))
  have htu : x < pt ⊤ 2 := (lt_lex _ _).mpr (Or.inl (lt_top_iff_ne_top.mpr htop))
  obtain ⟨l,u,hxI,hI⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨_,hbl⟩ ⟨_,htu⟩).mp (hU.mem_nhds hx)
  have h02 : snd x=0 ∨ snd x=2 := by
    have hh := Fin.is_lt (snd x)
    by_cases h : (snd x).val=0
    · exact Or.inl (Fin.ext h)
    · right
      apply Fin.ext
      change (snd x).val=2
      have he : (snd x).val≠1 := fun h => hi (Fin.ext h)
      omega
  rcases h02 with h0 | h2
  · have hl : fst l < fst x := by
      rcases (lt_lex _ _).mp hxI.1 with h | h
      · exact h
      · have hh := h.2
        rw [h0] at hh
        exact False.elim ((Fin.not_lt_zero _) hh)
    obtain ⟨a,ha,ha'⟩ := exists_between hl
    let y := pt a 0
    have hly : l<y := (lt_lex _ _).mpr (Or.inl ha)
    have hyx : y<x := (lt_lex _ _).mpr (Or.inl ha')
    exact ⟨y,hI ⟨hly,hyx.trans hxI.2⟩,ha'.ne⟩
  · have hu : fst x < fst u := by
      rcases (lt_lex _ _).mp hxI.2 with h | h
      · exact h
      · have hh := h.2
        rw [h2] at hh
        exact False.elim ((not_lt_of_ge (Fin.le_last _)) hh)
    obtain ⟨a,ha,ha'⟩ := exists_between hu
    let y := pt a 2
    have hxy : x<y := (lt_lex _ _).mpr (Or.inl ha)
    have hyu : y<u := (lt_lex _ _).mpr (Or.inl ha')
    exact ⟨y,hI ⟨hxI.1.trans hxy,hyu⟩,ha.ne.symm⟩

end
end LexTriple


namespace UnifiedOrdered
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

def Conv (W : Set X) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ z : X, a ≤ z → z ≤ b → z ∈ W

def Hit (E : Set X) : Prop :=
  ∀ W : Set X, IsOpen W → Conv W →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (W ∩ E).Nonempty

def Core (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop :=
  ∃ E : Set X, E.Countable ∧ Hit E

def OffdiagL (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ D : Set (X × X), (∀ z ∈ D, z.1 ≠ z.2) ∧ IsLindelof D ∧
    ∀ x y : X, x ≠ y → (x,y) ∈ closure D

theorem offdiag_core (hl : ∀ a : X, IsOpen (Iio a)) (hr : ∀ a : X, IsOpen (Ioi a))
    (h : OffdiagL X) : Core X := by
  obtain ⟨D,hD,hL,hd⟩ := h
  exact OrderedCuts.countable_interval_witnesses hl hr D hD hL hd

theorem core_dense_plus_iso (hb : OrderedCuts.ConvexOpenBasis X) (h : Core X) :
    ∃ E : Set X, E.Countable ∧ Dense (E ∪ OrderedCuts.Iso X) := by
  obtain ⟨E,hE,hmeet⟩ := h
  refine ⟨E,hE,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨W,hW,hxW,hWU,hconv⟩ := hb U hU x hx
  by_cases hs : ∀ y ∈ W, y=x
  · have he : W = {x} := by
      ext y
      constructor
      · exact fun hy => hs y hy
      · intro hy
        have hy' : y=x := hy
        simpa only [hy'] using hxW
    have hi : x ∈ OrderedCuts.Iso X := by
      change IsOpen ({x} : Set X)
      rwa [← he]
    exact ⟨x,hx,Or.inr hi⟩
  · push_neg at hs
    obtain ⟨y,hy,hne⟩ := hs
    obtain ⟨z,hzW,hzE⟩ := hmeet W hW hconv x hxW y hy hne.symm
    exact ⟨z,hWU hzW,Or.inl hzE⟩

theorem core_separable (hb : OrderedCuts.ConvexOpenBasis X)
    (hi : (OrderedCuts.Iso X).Countable) (h : Core X) :
    ∃ E : Set X, E.Countable ∧ Dense E := by
  obtain ⟨E,hE,hd⟩ := core_dense_plus_iso hb h
  exact ⟨E ∪ OrderedCuts.Iso X,hE.union hi,hd⟩

def Adj (a b : X) : Prop := a < b ∧ ∀ t : X, a < t → t < b → False

noncomputable def next (a : X) : X := by
  classical
  exact if h : ∃ b, Adj a b then Classical.choose h else a

noncomputable def prev (b : X) : X := by
  classical
  exact if h : ∃ a, Adj a b then Classical.choose h else b

omit [TopologicalSpace X] in
theorem next_eq {a b : X} (h : Adj a b) : next a = b := by
  classical
  unfold next
  rw [dif_pos (show ∃ c, Adj a c from ⟨b,h⟩)]
  have hc := Classical.choose_spec (show ∃ c, Adj a c from ⟨b,h⟩)
  apply le_antisymm
  · exact le_of_not_gt (fun hh => hc.2 b h.1 hh)
  · exact le_of_not_gt (fun hh => h.2 _ hc.1 hh)

omit [TopologicalSpace X] in
theorem prev_eq {a b : X} (h : Adj a b) : prev b = a := by
  classical
  unfold prev
  rw [dif_pos (show ∃ c, Adj c b from ⟨a,h⟩)]
  have hc := Classical.choose_spec (show ∃ c, Adj c b from ⟨a,h⟩)
  apply le_antisymm
  · exact le_of_not_gt (fun hh => h.2 _ hh hc.1)
  · exact le_of_not_gt (fun hh => hc.2 a hh h.1)

def Enlarge (E : Set X) : Set X := E ∪ next '' E ∪ prev '' E

omit [TopologicalSpace X] in
theorem enlarge_countable {E : Set X} (h : E.Countable) : (Enlarge E).Countable :=
  (h.union (h.image next)).union (h.image prev)

/-- The same countable core can be enriched by only immediate neighbors.
Every nontrivial convex open set then contains two distinct witnesses. -/
theorem double_hit {E : Set X} (h : Hit E)
    (hl : ∀ a : X, IsOpen (Iio a)) (hr : ∀ a : X, IsOpen (Ioi a))
    (W : Set X) (hw : IsOpen W) (hc : Conv W)
    (x : X) (hx : x ∈ W) (y : X) (hy : y ∈ W) (hne : x ≠ y) :
    ∃ a ∈ W ∩ Enlarge E, ∃ b ∈ W ∩ Enlarge E, a < b := by
  classical
  obtain ⟨e,heW,heE⟩ := h W hw hc x hx y hy hne
  have heH : e ∈ Enlarge E := Or.inl (Or.inl heE)
  have hz : ∃ z ∈ W, z ≠ e := by
    by_cases hxe : x=e
    · exact ⟨y,hy,fun hye => hne (hxe.trans hye.symm)⟩
    · exact ⟨x,hx,hxe⟩
  obtain ⟨z,hzW,hze⟩ := hz
  have interval (a b : X) (ha : a∈W) (hb : b∈W) :
      Ioo a b ⊆ W := fun t ht => hc a ha b hb t ht.1.le ht.2.le
  have iconv (a b : X) : Conv (Ioo a b) := by
    intro s hs t ht v hsv hvt
    exact ⟨hs.1.trans_le hsv,hvt.trans_lt ht.2⟩
  rcases lt_or_gt_of_ne hze with hlt | hgt
  · by_cases hmid : ∃ t : X, z < t ∧ t < e
    · obtain ⟨t,hzt,hte⟩ := hmid
      by_cases hother : ∃ s ∈ Ioo z e, s ≠ t
      · obtain ⟨s,hs,hst⟩ := hother
        obtain ⟨b,hb,hbE⟩ := h (Ioo z e) ((hr z).inter (hl e)) (iconv z e) s hs t ⟨hzt,hte⟩ hst
        exact ⟨b,⟨interval z e hzW heW hb,Or.inl (Or.inl hbE)⟩,e,⟨heW,heH⟩,hb.2⟩
      · have hadj : Adj t e := ⟨hte,fun s hts hse => hother ⟨s,⟨hzt.trans hts,hse⟩,hts.ne.symm⟩⟩
        have htH : t ∈ Enlarge E := Or.inr ⟨e,heE,prev_eq hadj⟩
        exact ⟨t,⟨interval z e hzW heW ⟨hzt,hte⟩,htH⟩,e,⟨heW,heH⟩,hte⟩
    · have hadj : Adj z e := ⟨hlt,fun t hzt hte => hmid ⟨t,hzt,hte⟩⟩
      exact ⟨z,⟨hzW,Or.inr ⟨e,heE,prev_eq hadj⟩⟩,e,⟨heW,heH⟩,hlt⟩
  · by_cases hmid : ∃ t : X, e < t ∧ t < z
    · obtain ⟨t,het,htz⟩ := hmid
      by_cases hother : ∃ s ∈ Ioo e z, s ≠ t
      · obtain ⟨s,hs,hst⟩ := hother
        obtain ⟨b,hb,hbE⟩ := h (Ioo e z) ((hr e).inter (hl z)) (iconv e z) s hs t ⟨het,htz⟩ hst
        exact ⟨e,⟨heW,heH⟩,b,⟨interval e z heW hzW hb,Or.inl (Or.inl hbE)⟩,hb.1⟩
      · have hadj : Adj e t := ⟨het,fun s hes hst => hother ⟨s,⟨hes,hst.trans htz⟩,hst.ne⟩⟩
        exact ⟨e,⟨heW,heH⟩,t,⟨interval e z heW hzW ⟨het,htz⟩,Or.inl (Or.inr ⟨e,heE,next_eq hadj⟩)⟩,het⟩
    · have hadj : Adj e z := ⟨hgt,fun t het htz => hmid ⟨t,het,htz⟩⟩
      exact ⟨e,⟨heW,heH⟩,z,⟨hzW,Or.inl (Or.inr ⟨e,heE,next_eq hadj⟩)⟩,hgt⟩

/-- Join ordered open sets by all closed intervals between them.
Their hull is open and convex, even when the sets themselves are not convex. -/
def bridge (U V : Set X) : Set X :=
  {t | ∃ a ∈ U, ∃ b ∈ V, a ≤ t ∧ t ≤ b}

theorem bridge_open (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (hl : ∀ a : X, IsOpen (Iio a)) (hr : ∀ a : X, IsOpen (Ioi a))
    (hord : ∀ a ∈ U, ∀ b ∈ V, a<b) :
    IsOpen (bridge U V) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨a,ha,b,hb,hat,htb⟩ := ht
  by_cases hU : t∈U
  · apply Filter.mem_of_superset (hu.mem_nhds hU)
    intro z hz
    exact ⟨z,hz,b,hb,le_rfl,(hord z hz b hb).le⟩
  · by_cases hV : t∈V
    · apply Filter.mem_of_superset (hv.mem_nhds hV)
      intro z hz
      exact ⟨a,ha,z,hz,(hord a ha z hz).le,le_rfl⟩
    · have htI : t∈Ioo a b :=
        ⟨lt_of_le_of_ne hat (fun he => hU (he ▸ ha)),
          lt_of_le_of_ne htb (fun he => hV (he.symm ▸ hb))⟩
      apply Filter.mem_of_superset (((hr a).inter (hl b)).mem_nhds htI)
      intro z hz
      exact ⟨a,ha,b,hb,hz.1.le,hz.2.le⟩

omit [TopologicalSpace X] in
theorem bridge_conv (U V : Set X) : Conv (bridge U V) := by
  intro x hx y hy z hxz hzy
  obtain ⟨a,ha,_,_,hax,_⟩ := hx
  obtain ⟨_,_,b,hb,_,hyb⟩ := hy
  exact ⟨a,ha,b,hb,hax.trans hxz,hzy.trans hyb⟩

noncomputable def box (a b : X) : Set (X×X) := by
  classical
  exact if a<b then (Iic a ×ˢ Ici b) ∪ (Ici b ×ˢ Iic a) else ∅

def Region (H : Set X) : Set (X×X) :=
  ⋃ i : H × H, box i.1.val i.2.val

omit [TopologicalSpace X] in
theorem region_offdiag (H : Set X) (z : X×X) (hz : z∈Region H) : z.1≠z.2 := by
  classical
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  unfold box at hi
  split_ifs at hi with h
  · intro he
    rcases hi with hi | hi
    · exact h.not_le (hi.2.trans (he ▸ hi.1))
    · exact h.not_le (hi.1.trans (he.symm ▸ hi.2))
  · exact False.elim hi

theorem region_lindelof [CompactSpace X] [OrderTopology X]
    (H : Set X) (hH : H.Countable) : IsLindelof (Region H) := by
  classical
  letI : Countable H := hH.to_subtype
  unfold Region
  apply isLindelof_iUnion
  intro i
  unfold box
  split_ifs
  · exact ((isClosed_Iic.isCompact.prod isClosed_Ici.isCompact).union
      (isClosed_Ici.isCompact.prod isClosed_Iic.isCompact)).isLindelof
  · exact isCompact_empty.isLindelof

theorem box_hit {E : Set X} (he : Hit E)
    (hl : ∀ a : X, IsOpen (Iio a)) (hr : ∀ a : X, IsOpen (Ioi a))
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V) (x y : X)
    (hx : x∈U) (hy : y∈V) (hxy : x<y) :
    ∃ a ∈ U, ∃ b ∈ V, (a,b) ∈ Region (Enlarge E) ∧ (b,a) ∈ Region (Enlarge E) := by
  classical
  obtain ⟨i,hi,hj⟩ := OrderedCuts.cut_exists x y hxy
  let U' := U ∩ Iio i.b
  let V' := V ∩ Ioi i.a
  have hx' : x∈U' := ⟨hx,hi⟩
  have hy' : y∈V' := ⟨hy,hj⟩
  have ho : ∀ a ∈ U', ∀ b ∈ V', a < b := by
    intro a ha b hb
    exact (OrderedCuts.cut_between i a b ha.2 hb.2).1.trans_lt hb.2
  have hW := bridge_open U' V' (hu.inter (hl _)) (hv.inter (hr _)) hl hr ho
  have hxW : x∈bridge U' V' := ⟨x,hx',y,hy',le_rfl,hxy.le⟩
  have hyW : y∈bridge U' V' := ⟨x,hx',y,hy',hxy.le,le_rfl⟩
  obtain ⟨c,hc,d,hd,hcd⟩ := double_hit he hl hr _ hW (bridge_conv _ _) x hxW y hyW hxy.ne
  obtain ⟨a,ha,_,_,hac,_⟩ := hc.1
  obtain ⟨_,_,b,hb,_,hdb⟩ := hd.1
  let j : Enlarge E × Enlarge E := (⟨c,hc.2⟩,⟨d,hd.2⟩)
  refine ⟨a,ha.1,b,hb.1,mem_iUnion.mpr ⟨j,?_⟩,mem_iUnion.mpr ⟨j,?_⟩⟩
  · change (a,b)∈box c d
    unfold box
    rw [if_pos hcd]
    exact Or.inl ⟨hac,hdb⟩
  · change (b,a)∈box c d
    unfold box
    rw [if_pos hcd]
    exact Or.inr ⟨hdb,hac⟩

theorem core_offdiag [CompactSpace X] [OrderTopology X] (h : Core X) :
    OffdiagL X := by
  obtain ⟨E,hE,he⟩ := h
  refine ⟨Region (Enlarge E),region_offdiag _,region_lindelof _ (enlarge_countable hE),?_⟩
  intro x y hxy
  apply mem_closure_iff.mpr
  intro O hO hmem
  obtain ⟨U,V,hu,hv,hx,hy,hsub⟩ := isOpen_prod_iff.mp hO x y hmem
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨a,ha,b,hb,hab,_⟩ :=
      box_hit he (fun _ => isOpen_Iio) (fun _ => isOpen_Ioi) U V hu hv x y hx hy h
    exact ⟨(a,b),hsub ⟨ha,hb⟩,hab⟩
  · obtain ⟨a,ha,b,hb,_,hba⟩ :=
      box_hit he (fun _ => isOpen_Iio) (fun _ => isOpen_Ioi) V U hv hu y x hy hx h
    exact ⟨(b,a),hsub ⟨hb,ha⟩,hba⟩

theorem compact_order_equivalence [CompactSpace X] [OrderTopology X] :
    OffdiagL X ↔ Core X :=
  ⟨offdiag_core (fun _ => isOpen_Iio) (fun _ => isOpen_Ioi),core_offdiag⟩

/-- New proof of the negative answer to P19 via the common invariant. -/
theorem P19_from_core (hl : ∀ a : X, IsOpen (Iio a)) (hr : ∀ a : X, IsOpen (Ioi a))
    (hb : OrderedCuts.ConvexOpenBasis X) (hi : (OrderedCuts.Iso X).Countable)
    (hn : ¬ ∃ E : Set X, E.Countable ∧ Dense E) : ¬ OffdiagL X :=
  fun h => hn (core_separable hb hi (offdiag_core hl hr h))

#print axioms compact_order_equivalence
#print axioms P19_from_core
end UnifiedOrdered

namespace LexCore
open Set Topology LexTriple
local instance : TopologicalSpace L := Preorder.topology L
local instance : OrderTopology L := ⟨rfl⟩

def E : Set L :=
  range (fun r : ℚ => pt ((r : ℝ) : EReal) 0) ∪
    range (fun i : Fin 3 => pt ⊥ i) ∪ range (fun i : Fin 3 => pt ⊤ i)

theorem E_countable : E.Countable :=
  ((countable_range _).union (countable_range _)).union (countable_range _)

theorem E_hits : UnifiedOrdered.Hit E := by
  intro W hw hc x hx y hy hne
  have cross (a b : L) (ha : a∈W) (hb : b∈W) (h : fst a < fst b) :
      (W ∩ E).Nonempty := by
    obtain ⟨r,hr,hs⟩ := EReal.exists_rat_btwn_of_lt h
    let t := pt ((r : ℝ) : EReal) 0
    exact ⟨t,hc a ha b hb t ((le_lex _ _).mpr (Or.inl hr))
      ((le_lex _ _).mpr (Or.inl hs)),Or.inl (Or.inl ⟨r,rfl⟩)⟩
  by_cases he : fst x=fst y
  · by_cases hbot : fst x=⊥
    · refine ⟨x,hx,Or.inl (Or.inr ?_)⟩
      exact ⟨snd x,by change pt ⊥ (snd x)=x; rw [← hbot,pt_eta]⟩
    · by_cases htop : fst x=⊤
      · refine ⟨x,hx,Or.inr ?_⟩
        exact ⟨snd x,by change pt ⊤ (snd x)=x; rw [← htop,pt_eta]⟩
      · have hidx : snd x ≠ snd y := by
          intro hh
          apply hne
          rw [← pt_eta x,← pt_eta y,he,hh]
        have hother : ∃ z∈W, fst z ≠ fst x := by
          by_cases hi : snd x=1
          · obtain ⟨z,hz,hz'⟩ := nearby_other y (he ▸ hbot) (he ▸ htop)
              (fun h => hidx (hi.trans h.symm)) W hw hy
            exact ⟨z,hz,he.symm ▸ hz'⟩
          · exact nearby_other x hbot htop hi W hw hx
        obtain ⟨z,hz,hzx⟩ := hother
        rcases lt_or_gt_of_ne hzx with h | h
        · exact cross z x hz hx h
        · exact cross x z hx hz h
  · rcases lt_or_gt_of_ne he with h | h
    · exact cross x y hx hy h
    · exact cross y x hy hx h

theorem lex_core : UnifiedOrdered.Core L := ⟨E,E_countable,E_hits⟩

/-- P18 reconstructed through the very same Core invariant as P19.
The original off-diagonal witness D is not used. -/
theorem P18_from_core : CompactSpace L ∧
    (¬ ∃ E : Set L, E.Countable ∧ Dense E) ∧ UnifiedOrdered.OffdiagL L := by
  letI : CompactSpace L := compact_L
  exact ⟨compact_L,nonseparable,UnifiedOrdered.core_offdiag lex_core⟩

#print axioms lex_core
#print axioms P18_from_core
end LexCore
