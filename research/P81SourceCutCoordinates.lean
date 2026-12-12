import P81CutTransport

namespace P81SourceCoordinates
open Set Topology
open P81Cut P81CutTransport

variable {X L : Type} [TopologicalSpace X] [TopologicalSpace L]

def LiftedOpen (p : L → X) (D : Set L) : Prop :=
  ∃ U : Set X, IsOpen U ∧ p ⁻¹' U = D

abbrev FrameCut (p : L → X) :=
  {c : Cut L // (∀ q, LiftedOpen p (c.lower q)) ∧
    (∀ q, LiftedOpen p (c.upper q))}

theorem source_cut_coordinates (p : L → X) (hs : Function.Surjective p)
    (c : FrameCut p) :
    ∃! a : Cut X, ∀ q : ℚ, p ⁻¹' a.lower q = c.val.lower q ∧
      p ⁻¹' a.upper q = c.val.upper q := by
  classical
  choose U hU heU using c.property.1
  choose V hV heV using c.property.2
  have hUmem (q : ℚ) (l : L) : p l ∈ U q ↔ l ∈ c.val.lower q := by
    change l ∈ p ⁻¹' U q ↔ _
    rw [heU q]
  have hVmem (q : ℚ) (l : L) : p l ∈ V q ↔ l ∈ c.val.upper q := by
    change l ∈ p ⁻¹' V q ↔ _
    rw [heV q]
  let a : Cut X :=
    { lower := U
      upper := V
      lower_open := hU
      upper_open := hV
      lower_nonempty := by
        intro x
        obtain ⟨l,rfl⟩ := hs x
        obtain ⟨q,hq⟩ := c.val.lower_nonempty l
        exact ⟨q,(hUmem q l).mpr hq⟩
      upper_nonempty := by
        intro x
        obtain ⟨l,rfl⟩ := hs x
        obtain ⟨q,hq⟩ := c.val.upper_nonempty l
        exact ⟨q,(hVmem q l).mpr hq⟩
      lower_mono := by
        intro q r h x hx
        obtain ⟨l,rfl⟩ := hs x
        exact (hUmem q l).mpr (c.val.lower_mono h ((hUmem r l).mp hx))
      upper_mono := by
        intro q r h x hx
        obtain ⟨l,rfl⟩ := hs x
        exact (hVmem r l).mpr (c.val.upper_mono h ((hVmem q l).mp hx))
      lower_round := by
        intro q x hx
        obtain ⟨l,rfl⟩ := hs x
        obtain ⟨r,hr,hmem⟩ := c.val.lower_round q l ((hUmem q l).mp hx)
        exact ⟨r,hr,(hUmem r l).mpr hmem⟩
      upper_round := by
        intro q x hx
        obtain ⟨l,rfl⟩ := hs x
        obtain ⟨r,hr,hmem⟩ := c.val.upper_round q l ((hVmem q l).mp hx)
        exact ⟨r,hr,(hVmem r l).mpr hmem⟩
      disjoint := by
        intro q r h
        apply Set.disjoint_left.mpr
        intro x hx hy
        obtain ⟨l,rfl⟩ := hs x
        exact (Set.disjoint_left.mp (c.val.disjoint q r h))
          ((hUmem q l).mp hx) ((hVmem r l).mp hy)
      cover := by
        intro q r h
        apply eq_univ_of_forall
        intro x
        obtain ⟨l,rfl⟩ := hs x
        have hl : l ∈ c.val.lower q ∪ c.val.upper r := by
          rw [c.val.cover q r h]
          exact mem_univ _
        rcases hl with hl | hl
        · exact Or.inl ((hUmem q l).mpr hl)
        · exact Or.inr ((hVmem r l).mpr hl) }
  refine ⟨a,fun q => ⟨heU q,heV q⟩,?_⟩
  intro b hb
  apply cut_extensional
  · funext q
    exact pullback_injective p hs ((hb q).1.trans (heU q).symm)
  · funext q
    exact pullback_injective p hs ((hb q).2.trans (heV q).symm)

noncomputable def sourceEncode (p : C(L,X)) (a : Cut X) : FrameCut p := by
  let c := encode ((decode a).comp p)
  refine ⟨c,?_,?_⟩
  · intro q
    refine ⟨a.lower q,a.lower_open q,?_⟩
    ext l
    change p l ∈ a.lower q ↔ (q : ℝ) < decode a (p l)
    exact lower_iff a (p l) q
  · intro q
    refine ⟨a.upper q,a.upper_open q,?_⟩
    ext l
    change p l ∈ a.upper q ↔ decode a (p l) < (q : ℝ)
    exact upper_iff a (p l) q

theorem sourceEncode_coordinates (p : C(L,X)) (a : Cut X) (q : ℚ) :
    p ⁻¹' a.lower q = (sourceEncode p a).val.lower q ∧
      p ⁻¹' a.upper q = (sourceEncode p a).val.upper q := by
  constructor
  · ext l
    change p l ∈ a.lower q ↔ (q : ℝ) < decode a (p l)
    exact lower_iff a (p l) q
  · ext l
    change p l ∈ a.upper q ↔ decode a (p l) < (q : ℝ)
    exact upper_iff a (p l) q

theorem sourceEncode_bijective (p : C(L,X)) (hs : Function.Surjective p) :
    Function.Bijective (sourceEncode p) := by
  constructor
  · intro a b h
    apply cut_extensional
    · funext q
      apply pullback_injective p hs
      change p ⁻¹' a.lower q = p ⁻¹' b.lower q
      rw [(sourceEncode_coordinates p a q).1,(sourceEncode_coordinates p b q).1,h]
    · funext q
      apply pullback_injective p hs
      change p ⁻¹' a.upper q = p ⁻¹' b.upper q
      rw [(sourceEncode_coordinates p a q).2,(sourceEncode_coordinates p b q).2,h]
  · intro c
    obtain ⟨a,ha,_⟩ := source_cut_coordinates p hs c
    refine ⟨a,Subtype.ext (cut_extensional _ _ ?_ ?_)⟩
    · funext q
      exact ((sourceEncode_coordinates p a q).1).symm.trans (ha q).1
    · funext q
      exact ((sourceEncode_coordinates p a q).2).symm.trans (ha q).2

noncomputable def sourceCutEquiv (p : C(L,X)) (hs : Function.Surjective p) :
    FrameCut p ≃ C(X,ℝ) :=
  (Equiv.ofBijective (sourceEncode p) (sourceEncode_bijective p hs)).symm.trans
    cutEquiv

#print axioms source_cut_coordinates
#print axioms sourceEncode_coordinates
#print axioms sourceEncode_bijective
#print axioms sourceCutEquiv
end P81SourceCoordinates
