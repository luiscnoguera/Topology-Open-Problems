import Mathlib

namespace BernsteinExistence
open Set TopologicalSpace Cardinal
open scoped Cardinal
set_option autoImplicit false
set_option warningAsError true
noncomputable section

abbrev BigClosed := {F : Set ℝ // IsClosed F ∧ ¬ F.Countable}
abbrev I := (Cardinal.continuum.{0}).ord.toType

theorem I_card : #I = 𝔠 := by
  rw [show I = (Cardinal.continuum.{0}).ord.toType from rfl, Cardinal.mk_toType, Cardinal.card_ord]

theorem closed_big_card (F : BigClosed) : #F.val = 𝔠 := by
  apply le_antisymm
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_set_le _
  · obtain ⟨f,hf,_,hi⟩ := F.property.1.exists_nat_bool_injection_of_not_countable F.property.2
    let g : (ℕ → Bool) → F.val := fun x => ⟨f x,hf (mem_range_self x)⟩
    have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
    have h := Cardinal.mk_le_of_injective hg
    simpa only [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.two_power_aleph0] using h

def code (F : BigClosed) : Set (countableBasis ℝ) := {U | U.val ⊆ F.valᶜ}

theorem code_injective : Function.Injective code := by
  intro F G he
  apply Subtype.ext
  apply compl_injective
  ext x
  constructor
  · intro hx
    obtain ⟨U,hU,hxU,hUF⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx F.property.1.isOpen_compl
    have h : (⟨U,hU⟩ : countableBasis ℝ) ∈ code F := hUF
    rw [he] at h
    exact h hxU
  · intro hx
    obtain ⟨U,hU,hxU,hUG⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx G.property.1.isOpen_compl
    have h : (⟨U,hU⟩ : countableBasis ℝ) ∈ code G := hUG
    rw [← he] at h
    exact h hxU

theorem family_card : #BigClosed ≤ 𝔠 := by
  apply (Cardinal.mk_le_of_injective code_injective).trans
  rw [Cardinal.mk_set,← Cardinal.two_power_aleph0]
  exact Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0

instance : Nonempty BigClosed := ⟨⟨univ,isClosed_univ,Cardinal.not_countable_real⟩⟩

theorem enumeration : ∃ F : I → BigClosed, Function.Surjective F := by
  have h : #BigClosed ≤ #I := I_card ▸ family_card
  obtain ⟨e⟩ := (Cardinal.le_def BigClosed I).mp h
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

def used (i : I) (p : ∀ j : I, (j < i) → ℝ × ℝ) : Set ℝ :=
  range (fun j : {j : I // j < i} => (p j.val j.property).1) ∪
  range (fun j : {j : I // j < i} => (p j.val j.property).2)

theorem used_small (i : I) (p : ∀ j : I, (j < i) → ℝ × ℝ) :
    #(used i p) < 𝔠 := by
  have hi : #{j : I // j < i} < 𝔠 := Cardinal.card_typein_toType_lt _ i
  unfold used
  apply (Cardinal.mk_union_le _ _).trans_lt
  exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
    (Cardinal.mk_range_le.trans_lt hi) (Cardinal.mk_range_le.trans_lt hi)

theorem fresh (F : BigClosed) (S : Set ℝ) (hs : #S < 𝔠) :
    ∃ x∈F.val, x∉S := by
  by_contra h
  push_neg at h
  have hc := Cardinal.mk_le_mk_of_subset (show F.val⊆S from h)
  rw [closed_big_card] at hc
  exact (not_le_of_gt hs) hc

theorem fresh_pair (F : I → BigClosed) (i : I) (p : ∀ j : I, (j < i) → ℝ × ℝ) :
    ∃ t : ℝ×ℝ, t.1∈(F i).val ∧ t.2∈(F i).val ∧ t.1≠t.2 ∧
      t.1∉used i p ∧ t.2∉used i p := by
  obtain ⟨x,hx,hxu⟩ := fresh (F i) (used i p) (used_small i p)
  have hs : #(used i p ∪ {x} : Set ℝ) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (used_small i p)
        (by rw [Cardinal.mk_singleton]; exact Cardinal.nat_lt_continuum 1))
  obtain ⟨y,hy,hyu⟩ := fresh (F i) (used i p ∪ {x}) hs
  exact ⟨(x,y),hx,hy,fun h => hyu (Or.inr h.symm),hxu,fun h => hyu (Or.inl h)⟩

def pick (F : I → BigClosed) : I → ℝ×ℝ :=
  wellFounded_lt.fix (fun i p => Classical.choose (fresh_pair F i p))

theorem pick_spec (F : I → BigClosed) (i : I) :
    (pick F i).1∈(F i).val ∧ (pick F i).2∈(F i).val ∧
      (pick F i).1≠(pick F i).2 ∧
      (pick F i).1∉used i (fun j _ => pick F j) ∧
      (pick F i).2∉used i (fun j _ => pick F j) := by
  have he : pick F i = Classical.choose (fresh_pair F i (fun j _ => pick F j)) := by
    unfold pick
    rw [WellFounded.fix_eq]
  rw [he]
  exact Classical.choose_spec (fresh_pair F i (fun j _ => pick F j))

theorem first_inj (F : I → BigClosed) :
    Function.Injective (fun i => (pick F i).1) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((pick_spec F j).2.2.2.1 (Or.inl ⟨⟨i,hij⟩,h⟩))
  · exact hij
  · exact False.elim ((pick_spec F i).2.2.2.1 (Or.inl ⟨⟨j,hij⟩,h.symm⟩))

theorem second_not_first (F : I → BigClosed) (i j : I) :
    (pick F i).2 ≠ (pick F j).1 := by
  intro h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (pick_spec F j).2.2.2.1 (Or.inr ⟨⟨i,hij⟩,h⟩)
  · subst j
    exact (pick_spec F i).2.2.1 h.symm
  · exact (pick_spec F i).2.2.2.2 (Or.inl ⟨⟨j,hij⟩,h.symm⟩)

theorem exists_bernstein_small_closed :
    ∃ B : Set ℝ, ¬ B.Countable ∧
      ∀ F : Set ℝ, IsClosed F → F⊆B → F.Countable := by
  obtain ⟨F,hF⟩ := enumeration
  let B := range (fun i => (pick F i).1)
  refine ⟨B,?_,?_⟩
  · intro hb
    have h := hb.le_aleph0
    have he : #B = 𝔠 :=
      (Cardinal.mk_range_eq _ (first_inj F)).trans I_card
    rw [he] at h
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) h
  · intro C hc hsub
    classical
    by_contra hn
    obtain ⟨i,hi⟩ := hF ⟨C,hc,hn⟩
    have hm : (pick F i).2∈C := by
      have h := (pick_spec F i).2.1
      rwa [hi] at h
    obtain ⟨j,hj⟩ := hsub hm
    exact second_not_first F i j hj.symm

#print axioms family_card
#print axioms closed_big_card
#print axioms exists_bernstein_small_closed
end
end BernsteinExistence


/-! The Bernstein lexicographic construction of Bennett and Lutzer
(survey, Example 5.16(b)) and the rectangular cover mechanism of
their 1997 paper, Lemma 3.5. The existence of a Bernstein set is
NOT assumed as a Lean axiom: it is an explicit hypothesis. -/
namespace BernsteinFibers
open Set Topology TopologicalSpace Prod.Lex
set_option autoImplicit false
set_option warningAsError true
noncomputable section

abbrev X (B : Set ℝ) := {z : ℝ ×ₗ ℤ // (ofLex z).1 ∈ B ∨ (ofLex z).2 = 0}
variable {B : Set ℝ}
def pi (x : X B) : ℝ := (ofLex x.val).1
def tag (x : X B) : ℤ := (ofLex x.val).2
def pt (B : Set ℝ) (a : ℝ) (i : ℤ) (h : a∈B ∨ i=0) : X B :=
  ⟨toLex (a,i),h⟩
def base (B : Set ℝ) (a : ℝ) : X B := pt B a 0 (Or.inr rfl)

theorem pi_pt (a : ℝ) (i : ℤ) (h : a∈B ∨ i=0) : pi (pt B a i h)=a := rfl
theorem tag_pt (a : ℝ) (i : ℤ) (h : a∈B ∨ i=0) : tag (pt B a i h)=i := rfl
theorem coords_inj {x y : X B} (h : pi x=pi y) (g : tag x=tag y) : x=y := by
  apply Subtype.ext
  exact (Prod.ext h g : ofLex x.val = ofLex y.val)

theorem lex_lt (x y : X B) : x<y ↔ pi x<pi y ∨ pi x=pi y ∧ tag x<tag y :=
  Prod.Lex.lt_iff
theorem pi_le_of_lt {x y : X B} (h : x<y) : pi x≤pi y := by
  rcases (lex_lt x y).mp h with h | h
  · exact h.le
  · exact h.1.le

local instance (B : Set ℝ) : TopologicalSpace (X B) := Preorder.topology _
local instance (B : Set ℝ) : OrderTopology (X B) := ⟨rfl⟩

theorem singleton_open (x : X B) (hx : pi x∈B) : IsOpen ({x}:Set (X B)) := by
  let l := pt B (pi x) (tag x-1) (Or.inl hx)
  let r := pt B (pi x) (tag x+1) (Or.inl hx)
  have hl : l<x := (lex_lt _ _).mpr (Or.inr ⟨rfl,by change tag x-1<tag x; omega⟩)
  have hr : x<r := (lex_lt _ _).mpr (Or.inr ⟨rfl,by change tag x<tag x+1; omega⟩)
  have he : Ioo l r = {x} := by
    ext y
    constructor
    · intro hy
      have h1 : pi x≤pi y := pi_le_of_lt (x:=l) hy.1
      have h2 : pi y≤pi x := pi_le_of_lt (y:=r) hy.2
      have h := le_antisymm h2 h1
      have ha : tag x-1 < tag y := by
        rcases (lex_lt _ _).mp hy.1 with hf | hf
        · exact False.elim ((not_lt_of_ge h.le) hf)
        · exact hf.2
      have hb : tag y < tag x+1 := by
        rcases (lex_lt _ _).mp hy.2 with hf | hf
        · exact False.elim ((not_lt_of_ge h.ge) hf)
        · exact hf.2
      exact coords_inj h (by omega)
    · intro hy
      have h : y=x := hy
      subst y
      exact ⟨hl,hr⟩
  rw [← he]
  exact isOpen_Ioo

theorem level_open (i : ℤ) : IsOpen {x : X B | pi x∈B ∧ tag x=i} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.mem_of_superset ((singleton_open x hx.1).mem_nhds (mem_singleton _))
    (fun y hy => by have h : y=x := hy; simpa only [h] using hx)

theorem left_open (a : ℝ) : IsOpen (pi ⁻¹' Iio a : Set (X B)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : pi x<a := hx
  obtain ⟨b,hxb,hba⟩ := exists_between hx'
  have h : x<base B b := (lex_lt _ _).mpr (Or.inl hxb)
  exact Filter.mem_of_superset (isOpen_Iio.mem_nhds h)
    (fun y hy => (pi_le_of_lt hy).trans_lt hba)

theorem right_open (a : ℝ) : IsOpen (pi ⁻¹' Ioi a : Set (X B)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : a<pi x := hx
  obtain ⟨b,hab,hbx⟩ := exists_between hx'
  have h : base B b<x := (lex_lt _ _).mpr (Or.inl hbx)
  exact Filter.mem_of_superset (isOpen_Ioi.mem_nhds h)
    (fun y hy => hab.trans_le (pi_le_of_lt hy))

theorem pi_local_lift (a : ℝ) (ha : a∉B)
    (U : Set (X B)) (hu : IsOpen U) (hx : base B a ∈ U) :
    ∃ V : Set ℝ, IsOpen V ∧ a∈V ∧ pi ⁻¹' V ⊆ U := by
  have hl : base B (a-1)<base B a := (lex_lt _ _).mpr (Or.inl (by change a-1<a; linarith))
  have hr : base B a<base B (a+1) := (lex_lt _ _).mpr (Or.inl (by change a<a+1; linarith))
  obtain ⟨l,r,hi,hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨_,hl⟩ ⟨_,hr⟩).mp (hu.mem_nhds hx)
  have hla : pi l<a := by
    rcases (lex_lt _ _).mp hi.1 with h | h
    · exact h
    · have hz : tag l=0 := l.property.resolve_left (fun hb => ha (show a∈B from (show pi l=a from h.1) ▸ hb))
      exact False.elim ((lt_irrefl (0:ℤ)) (by simpa only [hz] using h.2))
  have har : a<pi r := by
    rcases (lex_lt _ _).mp hi.2 with h | h
    · exact h
    · have hz : tag r=0 := r.property.resolve_left (fun hb => ha (show a∈B from (show pi r=a from h.1.symm) ▸ hb))
      exact False.elim ((lt_irrefl (0:ℤ)) (by simpa only [hz] using h.2))
  refine ⟨Ioo (pi l) (pi r),isOpen_Ioo,⟨hla,har⟩,?_⟩
  intro y hy
  exact hsub ⟨(lex_lt _ _).mpr (Or.inl hy.1),(lex_lt _ _).mpr (Or.inl hy.2)⟩

theorem countable_preimage (F : Set ℝ) (hf : F.Countable) :
    (pi ⁻¹' F : Set (X B)).Countable := by
  have hi : Function.Injective (fun x : X B => (pi x,tag x)) := by
    intro x y h
    exact coords_inj (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hc : (F ×ˢ (univ : Set ℤ)).Countable := hf.prod (Set.to_countable _)
  apply (hc.preimage hi).mono
  intro x hx
  change (pi x,tag x) ∈ F ×ˢ (univ : Set ℤ)
  exact ⟨hx,mem_univ _⟩

/-- Lindelöfness from concentration in the base. -/
theorem lindelof_from_small_closed
    (hB : ∀ F : Set ℝ, IsClosed F → F⊆B → F.Countable) :
    IsLindelof (univ : Set (X B)) := by
  classical
  apply isLindelof_iff_countable_subcover.mpr
  intro I U ho hcov
  have hw (a : (Bᶜ : Set ℝ)) : ∃ i : I, ∃ V : Set ℝ, IsOpen V ∧ a.val∈V ∧ pi ⁻¹' V ⊆ U i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (mem_univ (base B a.val)))
    obtain ⟨V,hV,ha,hsub⟩ := pi_local_lift a.val a.property (U i) (ho i) hi
    exact ⟨i,V,hV,ha,hsub⟩
  choose i V hV ha hsub using hw
  obtain ⟨J,hJ,hEq⟩ := isOpen_iUnion_countable V hV
  let F : Set ℝ := (⋃ a : (Bᶜ : Set ℝ), V a)ᶜ
  have hF : F.Countable := by
    apply hB F (isOpen_iUnion hV).isClosed_compl
    intro a haF
    by_contra hna
    exact haF (mem_iUnion.mpr ⟨⟨a,hna⟩,ha ⟨a,hna⟩⟩)
  let K : Set (X B) := pi ⁻¹' F
  have hK : K.Countable := countable_preimage F hF
  obtain ⟨J',hJ',hcover⟩ := hK.isLindelof.elim_countable_subcover U ho
    (K.subset_univ.trans hcov)
  refine ⟨i '' J ∪ J', (hJ.image i).union hJ',?_⟩
  intro x _
  by_cases hx : x∈K
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hkJ,hxU⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Or.inr hkJ,hxU⟩⟩
  · have hpi : pi x ∈ ⋃ a : (Bᶜ : Set ℝ), V a := by
      by_contra hn
      exact hx hn
    rw [← hEq] at hpi
    obtain ⟨a,ha'⟩ := mem_iUnion.mp hpi
    obtain ⟨haJ,hxa⟩ := mem_iUnion.mp ha'
    exact mem_iUnion.mpr ⟨i a,mem_iUnion.mpr ⟨Or.inl ⟨a,haJ,rfl⟩,hsub a hxa⟩⟩

abbrev Index := (ℚ × Bool) ⊕ (ℤ × ℤ)
def Lev (i : ℤ) : Set (X B) := {x | pi x∈B ∧ tag x=i}
def U : Index → Set (X B)
  | Sum.inl (r,false) => pi ⁻¹' Iio (r:ℝ)
  | Sum.inl (r,true) => pi ⁻¹' Ioi (r:ℝ)
  | Sum.inr (i,j) => if i=j then ∅ else Lev i
def V : Index → Set (X B)
  | Sum.inl (r,false) => pi ⁻¹' Ioi (r:ℝ)
  | Sum.inl (r,true) => pi ⁻¹' Iio (r:ℝ)
  | Sum.inr (i,j) => if i=j then ∅ else Lev j

theorem U_open (k : Index) : IsOpen (U (B:=B) k) := by
  rcases k with ⟨r,b⟩ | ⟨i,j⟩
  · cases b
    · exact left_open _
    · exact right_open _
  · change IsOpen (if i=j then ∅ else Lev (B:=B) i)
    split_ifs
    · exact isOpen_empty
    · exact level_open _

theorem V_open (k : Index) : IsOpen (V (B:=B) k) := by
  rcases k with ⟨r,b⟩ | ⟨i,j⟩
  · cases b
    · exact right_open _
    · exact left_open _
  · change IsOpen (if i=j then ∅ else Lev (B:=B) j)
    split_ifs
    · exact isOpen_empty
    · exact level_open _

theorem UV_disjoint (k : Index) : Disjoint (U (B:=B) k) (V k) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases k with ⟨r,b⟩ | ⟨i,j⟩
  · cases b
    · exact (not_lt_of_ge (show (r:ℝ)≤pi x from (show (r:ℝ)<pi x from hy).le)) hx
    · exact (not_lt_of_ge (show (r:ℝ)≤pi x from (show (r:ℝ)<pi x from hx).le)) hy
  · simp only [U,V] at hx hy
    split_ifs at hx hy with h
    · exact hx
    · exact h (hx.2.symm.trans hy.2)

theorem UV_covers (x y : X B) (hne : x≠y) :
    ∃ k : Index, x∈U k ∧ y∈V k := by
  by_cases h : pi x=pi y
  · have ht : tag x≠tag y := fun hh => hne (coords_inj h hh)
    have hb : pi x∈B := by
      by_contra hn
      have hx : tag x=0 := x.property.resolve_left hn
      have hy : tag y=0 := y.property.resolve_left (fun hh => hn (h.symm ▸ hh))
      exact ht (hx.trans hy.symm)
    have hyb : pi y∈B := h ▸ hb
    refine ⟨Sum.inr (tag x,tag y),?_⟩
    simp only [U,V,if_neg ht]
    exact ⟨⟨hb,rfl⟩,⟨hyb,rfl⟩⟩
  · rcases lt_or_gt_of_ne h with h | h
    · obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
      exact ⟨Sum.inl (r,false),hr,hs⟩
    · obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
      exact ⟨Sum.inl (r,true),hs,hr⟩

theorem nonseparable (hB : ¬ B.Countable) :
    ¬ ∃ D : Set (X B), D.Countable ∧ Dense D := by
  rintro ⟨D,hD,hd⟩
  have hm (a : B) : base B a.val∈D := by
    have ho := singleton_open (base B a.val) a.property
    obtain ⟨x,hx,hxD⟩ := mem_closure_iff.mp (hd (base B a.val)) _ ho rfl
    have he : x=base B a.val := hx
    rwa [he] at hxD
  let f : B → D := fun a => ⟨base B a.val,hm a⟩
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : D => pi z.val) h)
  letI : Countable D := hD.to_subtype
  letI : Countable B := hi.countable
  exact hB (Set.to_countable B)

theorem P20_from_Bernstein (hB : ¬ B.Countable)
    (hs : ∀ F : Set ℝ, IsClosed F → F⊆B → F.Countable) :
    IsLindelof (univ : Set (X B)) ∧ ¬ TopologicalSpace.MetrizableSpace (X B) ∧
    (∀ k : Index, IsOpen (U (B:=B) k) ∧ IsOpen (V (B:=B) k) ∧ Disjoint (U (B:=B) k) (V (B:=B) k)) ∧
    ∀ x y : X B, x≠y → ∃ k : Index, x∈U k ∧ y∈V k := by
  have hL := lindelof_from_small_closed hs
  refine ⟨hL,?_,fun k => ⟨U_open k,V_open k,UV_disjoint k⟩,UV_covers⟩
  intro hm
  letI : LindelofSpace (X B) := isLindelof_univ_iff.mp hL
  letI : TopologicalSpace.MetrizableSpace (X B) := hm
  letI : SeparableSpace (X B) := inferInstance
  exact nonseparable hB (exists_countable_dense (X B))

#print axioms pi_local_lift
#print axioms lindelof_from_small_closed
#print axioms UV_covers
#print axioms nonseparable
#print axioms P20_from_Bernstein

/-- Unconditional ZFC existence, with the countable index type and the
actual rectangular open cover of the full off-diagonal made explicit. -/
theorem P20_ZFC :
    ∃ B : Set ℝ, IsLindelof (univ : Set (X B)) ∧
      ¬ TopologicalSpace.MetrizableSpace (X B) ∧
      ∃ U V : ℕ → Set (X B),
        (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ Disjoint (U n) (V n)) ∧
        (⋃ n, U n ×ˢ V n) = {z : X B × X B | z.1 ≠ z.2} := by
  classical
  obtain ⟨B,hB,hs⟩ := BernsteinExistence.exists_bernstein_small_closed
  obtain ⟨hL,hM,hopen,hcov⟩ := P20_from_Bernstein hB hs
  letI : Nonempty Index := ⟨Sum.inl (0,false)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Index
  refine ⟨B,hL,hM,fun n => U (B:=B) (e n),fun n => V (B:=B) (e n),
    fun n => hopen (e n),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    intro hzEq
    exact Set.disjoint_left.mp (hopen (e n)).2.2 hn.1 (hzEq.symm ▸ hn.2)
  · intro hz
    obtain ⟨k,hx,hy⟩ := hcov z.1 z.2 hz
    obtain ⟨n,rfl⟩ := he k
    exact mem_iUnion.mpr ⟨n,hx,hy⟩

#print axioms P20_ZFC

end
end BernsteinFibers
