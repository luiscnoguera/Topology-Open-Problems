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


/-! Common fiber-observation calculus. This is an experimental extraction,
not a new numbered-problem resolution. -/
namespace FiberObservation
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]

/-- Countably compress open-cover witnesses over the good base, then
cover the closed exceptional residual. No continuity of p is needed. -/
theorem lindelof_residual [SecondCountableTopology T] (p : S → T) (B : Set T)
    (hFib : ∀ y : T, y ∉ B → IsLindelof (p ⁻¹' {y}))
    (hLift : ∀ y : T, y ∉ B → ∀ O : Set S, IsOpen O →
      p ⁻¹' {y} ⊆ O → ∃ V : Set T, IsOpen V ∧ y ∈ V ∧ p ⁻¹' V ⊆ O)
    (hRes : ∀ F : Set T, IsClosed F → F ⊆ B → IsLindelof (p ⁻¹' F)) :
    IsLindelof (univ : Set S) := by
  classical
  apply isLindelof_iff_countable_subcover.mpr
  intro I U ho hcov
  have hw (a : (Bᶜ : Set T)) : ∃ L : Set I, ∃ V : Set T,
      L.Countable ∧ IsOpen V ∧ a.val ∈ V ∧ p ⁻¹' V ⊆ ⋃ i ∈ L, U i := by
    obtain ⟨L,hL,hcover⟩ := (hFib a.val a.property).elim_countable_subcover U ho
      ((Set.subset_univ _).trans hcov)
    have hOpen : IsOpen (⋃ i ∈ L, U i) :=
      isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ho i))
    obtain ⟨V,hV,ha,hsub⟩ := hLift a.val a.property _ hOpen hcover
    exact ⟨L,V,hL,hV,ha,hsub⟩
  choose L V hL hV ha hsub using hw
  obtain ⟨J,hJ,hEq⟩ := isOpen_iUnion_countable V hV
  let F : Set T := (⋃ a : (Bᶜ : Set T), V a)ᶜ
  have hFB : F ⊆ B := by
    intro a haF
    by_contra hna
    exact haF (mem_iUnion.mpr ⟨⟨a,hna⟩,ha ⟨a,hna⟩⟩)
  let K : Set S := p ⁻¹' F
  have hK : IsLindelof K := hRes F (isOpen_iUnion hV).isClosed_compl hFB
  obtain ⟨J',hJ',hcover⟩ := hK.elim_countable_subcover U ho
    ((Set.subset_univ _).trans hcov)
  letI : Countable J := hJ.to_subtype
  let C : Set I := ⋃ a : J, L a.val
  have hC : C.Countable := Set.countable_iUnion (fun a : J => hL a.val)
  refine ⟨C ∪ J',hC.union hJ',?_⟩
  intro x _
  by_cases hx : x ∈ K
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hiJ,hxU⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Or.inr hiJ,hxU⟩⟩
  · have hp : p x ∈ ⋃ a : (Bᶜ : Set T), V a := by
      by_contra hn
      exact hx hn
    rw [← hEq] at hp
    obtain ⟨a,ha'⟩ := mem_iUnion.mp hp
    obtain ⟨haJ,hxa⟩ := mem_iUnion.mp ha'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub a hxa)
    obtain ⟨hiL,hxU⟩ := mem_iUnion.mp hi
    have hiC : i ∈ C := mem_iUnion.mpr ⟨⟨a,haJ⟩,hiL⟩
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Or.inl hiC,hxU⟩⟩

/-- The dual observation transfer: nonempty open images need only
contain a nonempty open set, rather than themselves be open. -/
theorem dense_lift_of_image_interior (p : S → T)
    (h : ∀ U : Set S, IsOpen U → U.Nonempty →
      ∃ V : Set T, IsOpen V ∧ V.Nonempty ∧ V ⊆ p '' U)
    (J : Set T) (hd : Dense J) : Dense (p ⁻¹' J) := by
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V,hV,⟨v,hv⟩,hsub⟩ := h U hU ⟨x,hx⟩
  obtain ⟨y,hy,hyJ⟩ := mem_closure_iff.mp (hd v) V hV hv
  obtain ⟨z,hz,rfl⟩ := hsub hy
  exact ⟨z,hz,hyJ⟩

#print axioms lindelof_residual
#print axioms dense_lift_of_image_interior

/-- Countable dense observations and countable dense fiber witnesses
give a countable dense set in the entire domain. This extends the open-map
sufficient condition of the P1011 fiber-transfer extraction. -/
theorem separable_of_image_interior (p : S → T)
    (h : ∀ U : Set S, IsOpen U → U.Nonempty →
      ∃ V : Set T, IsOpen V ∧ V.Nonempty ∧ V ⊆ p '' U)
    (J : Set T) (hJ : J.Countable) (hd : Dense J)
    (hFib : ∀ y : T, ∃ D : Set S, D.Countable ∧ p ⁻¹' {y} ⊆ closure D) :
    ∃ W : Set S, W.Countable ∧ Dense W := by
  classical
  choose D hD hcl using hFib
  letI : Countable J := hJ.to_subtype
  let W : Set S := ⋃ a : J, D a.val
  have hW : W.Countable := Set.countable_iUnion (fun a : J => hD a.val)
  have hpre : p ⁻¹' J ⊆ closure W := by
    intro x hx
    let a : J := ⟨p x,hx⟩
    have hmem : x ∈ p ⁻¹' {a.val} := by rfl
    have hs : D a.val ⊆ W := Set.subset_iUnion (fun a : J => D a.val) a
    exact closure_mono hs (hcl a.val hmem)
  refine ⟨W,hW,?_⟩
  intro x
  exact (closure_minimal hpre isClosed_closure) (dense_lift_of_image_interior p h J hd x)

#print axioms separable_of_image_interior

end FiberObservation

namespace BernsteinFibers
open Set Topology TopologicalSpace Prod.Lex
variable {B : Set ℝ}
local instance (B : Set ℝ) : TopologicalSpace (X B) := Preorder.topology _

/-- Recover the P20 Lindelöf mechanism from the generic residual theorem. -/
theorem lindelof_via_observation
    (hs : ∀ F : Set ℝ, IsClosed F → F ⊆ B → F.Countable) :
    IsLindelof (univ : Set (X B)) := by
  apply FiberObservation.lindelof_residual (pi (B:=B)) B
  · intro y _
    exact (countable_preimage {y} (Set.countable_singleton y)).isLindelof
  · intro y hy O ho hsub
    apply pi_local_lift y hy O ho
    apply hsub
    rfl
  · intro F hF hFB
    exact (countable_preimage F (hs F hF hFB)).isLindelof

#print axioms lindelof_via_observation
end BernsteinFibers


namespace FiberObservation
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {S : Type u} {T : Type v} {Z : Type w}
def Universal (p : S → T) (U : Set S) : Set T :=
  {y | p ⁻¹' {y} ⊆ U}

theorem universal_compl (p : S → T) (U : Set S) :
    Universal p U = (p '' Uᶜ)ᶜ := by
  ext y
  constructor
  · intro hy hbad
    obtain ⟨x,hx,hxy⟩ := hbad
    exact hx (hy (show x ∈ p ⁻¹' {y} from hxy))
  · intro hy x hx
    by_contra hn
    exact hy ⟨x,hn,hx⟩

theorem universal_comp (p : S → T) (q : T → Z) (U : Set S) :
    Universal (q ∘ p) U = Universal q (Universal p U) := by
  ext z
  constructor
  · intro hz y hy x hx
    apply hz
    change q (p x) = z
    change p x = y at hx
    rw [hx]
    exact hy
  · intro hz x hx
    exact hz (show p x ∈ q ⁻¹' {z} from hx) (show x ∈ p ⁻¹' {p x} from rfl)

theorem universal_inter (p : S → T) (U V : Set S) :
    Universal p (U ∩ V) = Universal p U ∩ Universal p V := by
  ext y
  constructor
  · intro h
    exact ⟨fun x hx => (h hx).1,fun x hx => (h hx).2⟩
  · intro h x hx
    exact ⟨h.1 hx,h.2 hx⟩

section Topology
variable [TopologicalSpace S] [TopologicalSpace T]

theorem closed_iff_universal_open (p : S → T) :
    IsClosedMap p ↔ ∀ U : Set S, IsOpen U → IsOpen (Universal p U) := by
  constructor
  · intro h U hU
    rw [universal_compl]
    exact (h _ hU.isClosed_compl).isOpen_compl
  · intro h F hF
    have ho := h Fᶜ hF.isOpen_compl
    rw [universal_compl,compl_compl] at ho
    exact isOpen_compl_iff.mp ho

def ImageInterior (p : S → T) : Prop :=
  ∀ U : Set S, IsOpen U → U.Nonempty →
    ∃ V : Set T, IsOpen V ∧ V.Nonempty ∧ V ⊆ p '' U

/-- The exact converse requires all dense sets, not just one chosen set. -/
theorem imageInterior_iff_dense_lift (p : S → T) :
    ImageInterior p ↔ ∀ J : Set T, Dense J → Dense (p ⁻¹' J) := by
  constructor
  · intro h J hJ
    exact dense_lift_of_image_interior p h J hJ
  · intro h U hU hne
    by_contra hn
    have hd : Dense (p '' U)ᶜ := by
      intro y
      apply mem_closure_iff.mpr
      intro V hV hy
      by_contra hbad
      apply hn
      refine ⟨V,hV,⟨y,hy⟩,?_⟩
      intro v hv
      by_contra hnot
      exact hbad ⟨v,hv,hnot⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨z,hz,hzJ⟩ := mem_closure_iff.mp
      (h _ hd x) U hU hx
    exact hzJ ⟨z,hz,rfl⟩

variable [TopologicalSpace Z]

/-- Dense-lifting maps compose, by the exact image-interior equivalence. -/
theorem imageInterior_comp (p : S → T) (q : T → Z)
    (hp : ImageInterior p) (hq : ImageInterior q) :
    ImageInterior (q ∘ p) := by
  apply (imageInterior_iff_dense_lift (q ∘ p)).mpr
  intro J hJ
  exact (imageInterior_iff_dense_lift p).mp hp _ ((imageInterior_iff_dense_lift q).mp hq J hJ)

end Topology
#print axioms universal_compl
#print axioms universal_comp
#print axioms universal_inter
#print axioms closed_iff_universal_open
#print axioms imageInterior_iff_dense_lift
#print axioms imageInterior_comp
end FiberObservation
