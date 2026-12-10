import Mathlib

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
end
end BernsteinFibers
