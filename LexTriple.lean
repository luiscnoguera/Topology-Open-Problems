import Mathlib

/-! P18 candidate: split each point of a compact real interval into
three lexicographically ordered points. The middle points are isolated,
but pairs with distinct projections form a sigma-compact dense
off-diagonal subspace, up to finitely many endpoint pairs. -/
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

def D0 : Set (L×L) := {z | fst z.1 ≠ fst z.2}
def DEnd : Set (L×L) :=
  {z | z.1 ≠ z.2 ∧ fst z.1=fst z.2 ∧ (fst z.1=⊥ ∨ fst z.1=⊤)}
def D : Set (L×L) := D0 ∪ DEnd

def K (r : ℚ×ℚ) : Set (L×L) :=
  if r.1<r.2 then
    (Iic (pt ((r.1 : ℝ) : EReal) 2) ×ˢ Ici (pt ((r.2 : ℝ) : EReal) 0)) ∪
    (Ici (pt ((r.2 : ℝ) : EReal) 0) ×ˢ Iic (pt ((r.1 : ℝ) : EReal) 2))
  else ∅

theorem K_compact (r : ℚ×ℚ) : IsCompact (K r) := by
  letI : CompactSpace L := compact_L
  unfold K
  split_ifs
  · exact (isClosed_Iic.isCompact.prod isClosed_Ici.isCompact).union
      (isClosed_Ici.isCompact.prod isClosed_Iic.isCompact)
  · exact isCompact_empty

theorem D0_iUnion : D0 = ⋃ r : ℚ×ℚ, K r := by
  ext z
  constructor
  · intro hz
    have hne : fst z.1 ≠ fst z.2 := hz
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨r,hr,hr'⟩ := EReal.exists_rat_btwn_of_lt h
      obtain ⟨s,hs,hs'⟩ := EReal.exists_rat_btwn_of_lt hr'
      have hrs : r<s := by exact_mod_cast (EReal.coe_lt_coe_iff.mp hs)
      refine mem_iUnion.mpr ⟨(r,s),?_⟩
      unfold K
      rw [if_pos hrs]
      exact Or.inl ⟨((le_lex _ _).mpr (Or.inl hr)),((le_lex _ _).mpr (Or.inl hs'))⟩
    · obtain ⟨r,hr,hr'⟩ := EReal.exists_rat_btwn_of_lt h
      obtain ⟨s,hs,hs'⟩ := EReal.exists_rat_btwn_of_lt hr'
      have hrs : r<s := by exact_mod_cast (EReal.coe_lt_coe_iff.mp hs)
      refine mem_iUnion.mpr ⟨(r,s),?_⟩
      unfold K
      rw [if_pos hrs]
      exact Or.inr ⟨((le_lex _ _).mpr (Or.inl hs')),((le_lex _ _).mpr (Or.inl hr))⟩
  · intro hz
    obtain ⟨r,hr⟩ := mem_iUnion.mp hz
    unfold K at hr
    split_ifs at hr with h
    · have hrs : (((r.1 : ℝ) : EReal)) < ((r.2 : ℝ) : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        exact_mod_cast h
      change fst z.1 ≠ fst z.2
      rcases hr with hh | hh
      · exact ((fst_le hh.1).trans_lt (hrs.trans_le (fst_le hh.2))).ne
      · exact ((fst_le hh.2).trans_lt (hrs.trans_le (fst_le hh.1))).ne.symm
    · exact False.elim hr

theorem DEnd_finite : DEnd.Finite := by
  let B : Set L := range (fun i : Fin 3 => pt ⊥ i)
  let T : Set L := range (fun i : Fin 3 => pt ⊤ i)
  have hf : ((B×ˢB) ∪ (T×ˢT)).Finite :=
    ((finite_range _).prod (finite_range _)).union ((finite_range _).prod (finite_range _))
  apply hf.subset
  intro z hz
  rcases hz.2.2 with h | h
  · exact Or.inl ⟨⟨snd z.1,by change pt _ (snd z.1)=z.1; rw [← h,pt_eta]⟩,
      ⟨snd z.2,by change pt _ (snd z.2)=z.2; rw [← h,hz.2.1,pt_eta]⟩⟩
  · exact Or.inr ⟨⟨snd z.1,by change pt _ (snd z.1)=z.1; rw [← h,pt_eta]⟩,
      ⟨snd z.2,by change pt _ (snd z.2)=z.2; rw [← h,hz.2.1,pt_eta]⟩⟩

theorem D_lindelof : IsLindelof D := by
  unfold D
  apply IsLindelof.union
  · rw [D0_iUnion]
    exact isLindelof_iUnion (fun r => (K_compact r).isLindelof)
  · exact DEnd_finite.isLindelof

theorem D_offdiag (z : L×L) (hz : z∈D) : z.1 ≠ z.2 := by
  intro he
  rcases hz with hz | hz
  · exact hz (congrArg fst he)
  · exact hz.1 he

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

theorem D_dense_offdiag (x y : L) (hne : x≠y) : (x,y) ∈ closure D := by
  by_cases h : fst x=fst y
  · by_cases hend : fst x=⊥ ∨ fst x=⊤
    · exact subset_closure (Or.inr ⟨hne,h,hend⟩)
    · have hb : fst x ≠ ⊥ := fun he => hend (Or.inl he)
      have ht : fst x ≠ ⊤ := fun he => hend (Or.inr he)
      have hidx : snd x≠snd y := by
        intro hh
        apply hne
        rw [← pt_eta x,← pt_eta y,h,hh]
      apply mem_closure_iff.mpr
      intro U hU hxU
      by_cases hi : snd x=1
      · have hyi : snd y≠1 := fun he => hidx (hi.trans he.symm)
        let V : Set L := (fun z : L => (x,z)) ⁻¹' U
        have hV : IsOpen V := hU.preimage (Continuous.prodMk_right x)
        obtain ⟨z,hz,hz'⟩ := nearby_other y (h ▸ hb) (h ▸ ht) hyi V hV hxU
        refine ⟨(x,z),hz,Or.inl ?_⟩
        change fst x ≠ fst z
        rw [h]
        exact hz'.symm
      · let V : Set L := (fun z : L => (z,y)) ⁻¹' U
        have hV : IsOpen V := hU.preimage (Continuous.prodMk_left y)
        obtain ⟨z,hz,hz'⟩ := nearby_other x hb ht hi V hV hxU
        refine ⟨(z,y),hz,Or.inl ?_⟩
        change fst z ≠ fst y
        rwa [← h]
  · exact subset_closure (Or.inl h)

theorem P18_candidate :
    CompactSpace L ∧ (¬ ∃ E : Set L, E.Countable ∧ Dense E) ∧
    ∃ S : Set (L×L), IsLindelof S ∧ (∀ z∈S, z.1≠z.2) ∧
      ∀ x y : L, x≠y → (x,y)∈closure S :=
  ⟨compact_L,nonseparable,D,D_lindelof,D_offdiag,D_dense_offdiag⟩

#print axioms lexSup_lub
#print axioms compact_L
#print axioms nonseparable
#print axioms D_lindelof
#print axioms D_dense_offdiag
#print axioms P18_candidate
end
end LexTriple
