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
