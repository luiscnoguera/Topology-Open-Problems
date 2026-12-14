import Mathlib

open Set Topology

namespace M532

set_option linter.unusedSectionVars false

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
variable (g : K → ℝ) (hg : Continuous g)

abbrev Double := {z : K × ℝ // z.2 = 0 ∨ z.2 = g z.1}

def p (z : Double g) : K := z.val.1
def a (x : K) : Double g := ⟨(x, 0), Or.inl rfl⟩
def b (x : K) : Double g := ⟨(x, g x), Or.inr rfl⟩

theorem cp : Continuous (p g) := continuous_fst.comp continuous_subtype_val
theorem ca : Continuous (a g) :=
  (continuous_id.prodMk continuous_const).subtype_mk _
include hg in
theorem cb : Continuous (b g) :=
  (continuous_id.prodMk hg).subtype_mk _

theorem pa (x : K) : p g (a g x) = x := rfl
theorem pb (x : K) : p g (b g x) = x := rfl

theorem cover (z : Double g) : z ∈ range (a g) ∪ range (b g) := by
  rcases z.property with h | h
  · exact Or.inl ⟨p g z, Subtype.ext (Prod.ext rfl h.symm)⟩
  · exact Or.inr ⟨p g z, Subtype.ext (Prod.ext rfl h.symm)⟩

theorem glue (x : K) (hx : g x = 0) : a g x = b g x :=
  Subtype.ext (Prod.ext rfl hx.symm)

theorem a_not_b (x : K) (hx : g x ≠ 0) : a g x ∉ range (b g) := by
  rintro ⟨y, h⟩
  have hxy : y = x := congrArg (p g) h
  subst y
  exact hx (congrArg (fun z : Double g => z.val.2) h)

theorem b_not_a (x : K) (hx : g x ≠ 0) : b g x ∉ range (a g) := by
  rintro ⟨y, h⟩
  have hxy : y = x := congrArg (p g) h
  subst y
  exact hx (congrArg (fun z : Double g => z.val.2) h.symm)

include hg in
theorem compact_double : CompactSpace (Double g) := by
  constructor
  have h : (univ : Set (Double g)) = range (a g) ∪ range (b g) :=
    Subset.antisymm (fun z _ => cover g z) (subset_univ _)
  rw [h]
  exact (isCompact_range (ca g)).union (isCompact_range (cb g hg))

include hg in
theorem open_p : IsOpenMap (p g) := by
  intro U hU
  have h : p g '' U = (a g ⁻¹' U) ∪ (b g ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases cover g z with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro (hx | hx)
      · exact ⟨a g x, hx, rfl⟩
      · exact ⟨b g x, hx, rfl⟩
  rw [h]
  exact (hU.preimage (ca g)).union (hU.preimage (cb g hg))

include hg in
/-- A compact subset with empty interior cannot project onto the base:
each of its closed sheet traces has empty interior. -/
theorem projection_proper (hd : Dense {x | g x ≠ 0})
    {W : Set (Double g)} (hc : IsCompact W) (hi : interior W = ∅)
    [Nonempty K] : p g '' W ≠ univ := by
  classical
  have hbclosed : IsClosed (range (b g)) := (isCompact_range (cb g hg)).isClosed
  have haclosed : IsClosed (range (a g)) := (isCompact_range (ca g)).isClosed
  have hA : interior (a g ⁻¹' W) = ∅ := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, hxg⟩ := (dense_iff_inter_open.mp hd) _
      isOpen_interior (Set.nonempty_iff_ne_empty.mpr hn)
    let U := (p g ⁻¹' interior (a g ⁻¹' W)) ∩ (range (b g))ᶜ
    have hU : IsOpen U := (isOpen_interior.preimage (cp g)).inter hbclosed.isOpen_compl
    have hsub : U ⊆ W := by
      intro z hz
      rcases cover g z with ⟨y, rfl⟩ | hzB
      · have hy : y ∈ interior (a g ⁻¹' W) := hz.1
        exact (interior_subset hy : y ∈ a g ⁻¹' W)
      · exact (hz.2 hzB).elim
    have hxU : a g x ∈ U := ⟨hx, a_not_b g x hxg⟩
    have := interior_maximal hsub hU hxU
    rw [hi] at this
    exact this
  have hB : interior (b g ⁻¹' W) = ∅ := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, hxg⟩ := (dense_iff_inter_open.mp hd) _
      isOpen_interior (Set.nonempty_iff_ne_empty.mpr hn)
    let U := (p g ⁻¹' interior (b g ⁻¹' W)) ∩ (range (a g))ᶜ
    have hU : IsOpen U := (isOpen_interior.preimage (cp g)).inter haclosed.isOpen_compl
    have hsub : U ⊆ W := by
      intro z hz
      rcases cover g z with hzA | ⟨y, rfl⟩
      · exact (hz.2 hzA).elim
      · have hy : y ∈ interior (b g ⁻¹' W) := hz.1
        exact (interior_subset hy : y ∈ b g ⁻¹' W)
    have hxU : b g x ∈ U := ⟨hx, b_not_a g x hxg⟩
    have := interior_maximal hsub hU hxU
    rw [hi] at this
    exact this
  have h : p g '' W = (a g ⁻¹' W) ∪ (b g ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases cover g z with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro (hx | hx)
      · exact ⟨a g x, hx, rfl⟩
      · exact ⟨b g x, hx, rfl⟩
  rw [h]
  intro he
  have hi' := interior_union_isClosed_of_interior_empty
    (hc.isClosed.preimage (ca g)) hB
  rw [he, interior_univ, hA] at hi'
  exact Set.univ_nonempty.ne_empty hi'

def ProperRel (x y : K) : Prop :=
  ∃ A : Set K, IsCompact A ∧ IsPreconnected A ∧ A ≠ univ ∧ x ∈ A ∧ y ∈ A

def Tendril {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ A : Set X, IsCompact A ∧ IsPreconnected A ∧ interior A = ∅ ∧ x ∈ A ∧ y ∈ A

include hg in
theorem tendril_projects [Nonempty K] (hd : Dense {x | g x ≠ 0})
    {x y : Double g} (h : Tendril x y) : ProperRel (p g x) (p g y) := by
  obtain ⟨W, hc, hp, hi, hx, hy⟩ := h
  exact ⟨p g '' W, hc.image (cp g), hp.image _ (cp g).continuousOn,
    projection_proper g hg hd hc hi, mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩

include hg in
theorem lift_small (hsmall : ∀ A : Set K, IsCompact A → IsPreconnected A →
    A ≠ univ → interior A = ∅)
    {A : Set K} (hc : IsCompact A) (hp : IsPreconnected A) (hne : A ≠ univ) :
    interior (p g ⁻¹' A) = ∅ := by
  rw [← (open_p g hg).preimage_interior_eq_interior_preimage (cp g),
    hsmall A hc hp hne, preimage_empty]

include hg in
theorem tendril_lifts
    (hsmall : ∀ A : Set K, IsCompact A → IsPreconnected A →
      A ≠ univ → interior A = ∅)
    (htrans : ∀ x y z : K, ProperRel x y → ProperRel y z → ProperRel x z)
    (hcross : ∀ x : K, ∃ z, g z = 0 ∧ ProperRel x z)
    {x y : Double g} (h : ProperRel (p g x) (p g y)) :
    Tendril x y := by
  obtain ⟨z, hz, hxz⟩ := hcross (p g y)
  have hxyz := htrans _ _ _ h hxz
  obtain ⟨A, hAc, hAp, hAn, hxA, hzA⟩ := hxyz
  obtain ⟨B, hBc, hBp, hBn, hyB, hzB⟩ := hxz
  have hproperUnion : A ∪ B ≠ univ := by
    intro he
    have hi := interior_union_isClosed_of_interior_empty hAc.isClosed
      (hsmall B hBc hBp hBn)
    rw [he, interior_univ, hsmall A hAc hAp hAn] at hi
    exact (Set.nonempty_iff_ne_empty.mp ⟨p g x, mem_univ _⟩) hi
  have hcupc : IsCompact (A ∪ B) := hAc.union hBc
  have hcupp : IsPreconnected (A ∪ B) := IsPreconnected.union' ⟨z, hzA, hzB⟩ hAp hBp
  let C := A ∪ B
  let W := a g '' C ∪ b g '' C
  have hzC : z ∈ C := Or.inl hzA
  have hWc : IsCompact W := (hcupc.image (ca g)).union (hcupc.image (cb g hg))
  have hWp : IsPreconnected W := by
    apply IsPreconnected.union'
    · exact ⟨a g z, mem_image_of_mem _ hzC, ⟨z, hzC, (glue g z hz).symm⟩⟩
    · exact hcupp.image _ (ca g).continuousOn
    · exact hcupp.image _ (cb g hg).continuousOn
  have hsub : W ⊆ p g ⁻¹' C := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact ht
  have hi : interior W = ∅ := by
    apply Set.eq_empty_of_subset_empty
    have hh := interior_mono hsub
    rwa [lift_small g hg hsmall hcupc hcupp hproperUnion] at hh
  have hmem : ∀ w : Double g, p g w ∈ C → w ∈ W := by
    intro w hw
    rcases cover g w with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl (mem_image_of_mem _ hw)
    · exact Or.inr (mem_image_of_mem _ hw)
  exact ⟨W, hWc, hWp, hi, hmem x (Or.inl hxA), hmem y (Or.inr hyB)⟩

include hg in
theorem m532_double [Nonempty K] [ConnectedSpace K]
    (hd : Dense {x | g x ≠ 0})
    (hsmall : ∀ A : Set K, IsCompact A → IsPreconnected A →
      A ≠ univ → interior A = ∅)
    (htrans : ∀ x y z : K, ProperRel x y → ProperRel y z → ProperRel x z)
    (hcross : ∀ x : K, ∃ z, g z = 0 ∧ ProperRel x z)
    (hdense : ∀ x : K, Dense {y | ProperRel x y})
    (hseparate : ∃ x y : K, ¬ ProperRel x y) :
    CompactSpace (Double g) ∧ IsConnected (univ : Set (Double g)) ∧
    (∃ A B : Set (Double g), IsCompact A ∧ IsCompact B ∧
      IsConnected A ∧ IsConnected B ∧ A ≠ univ ∧ B ≠ univ ∧ A ∪ B = univ) ∧
    (∀ x : Double g, Dense {y | Tendril x y}) ∧
    (∃ x y : Double g, ¬ Tendril x y) := by
  classical
  have hnK : (univ : Set K).Nonempty := univ_nonempty
  obtain ⟨k, _⟩ := hnK
  obtain ⟨z, hz, _⟩ := hcross k
  have hglue : (range (a g) ∩ range (b g)).Nonempty :=
    ⟨a g z, ⟨z, rfl⟩, ⟨z, (glue g z hz).symm⟩⟩
  have ha : IsConnected (range (a g)) := by
    rw [← image_univ]
    exact isConnected_univ.image _ (ca g).continuousOn
  have hb : IsConnected (range (b g)) := by
    rw [← image_univ]
    exact isConnected_univ.image _ (cb g hg).continuousOn
  have hcov : range (a g) ∪ range (b g) = univ :=
    subset_antisymm (subset_univ _) (fun x _ => cover g x)
  have hconn : IsConnected (univ : Set (Double g)) := by
    rw [← hcov]
    exact ⟨ha.nonempty.mono subset_union_left, IsPreconnected.union' hglue ha.isPreconnected hb.isPreconnected⟩
  obtain ⟨w, _, hwg⟩ := (dense_iff_inter_open.mp hd) univ isOpen_univ univ_nonempty
  have hna : range (a g) ≠ univ := by
    intro he
    exact b_not_a g w hwg (he.symm ▸ mem_univ _)
  have hnb : range (b g) ≠ univ := by
    intro he
    exact a_not_b g w hwg (he.symm ▸ mem_univ _)
  refine ⟨compact_double g hg, hconn, ⟨range (a g), range (b g),
    isCompact_range (ca g), isCompact_range (cb g hg), ha, hb, hna, hnb, hcov⟩,
    ?_, ?_⟩
  · intro x
    apply (hdense (p g x)).preimage (open_p g hg) |>.mono
    intro y hy
    exact tendril_lifts g hg hsmall htrans hcross hy
  · obtain ⟨x, y, hxy⟩ := hseparate
    exact ⟨a g x, a g y, fun h => hxy (tendril_projects g hg hd h)⟩

end M532
#print axioms M532.projection_proper
#print axioms M532.tendril_projects
#print axioms M532.tendril_lifts
#print axioms M532.m532_double
