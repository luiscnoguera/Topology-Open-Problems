import Mathlib

open Set Topology

namespace P84BaireBudget

variable {B K T I : Type*}
variable [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace T]

def ConstantSection (H : B × K → T) (V : Set K) : Set B :=
  {x | ∀ c ∈ V, ∀ d ∈ V, H (x,c) = H (x,d)}

theorem isClosed_constantSection [T2Space T] {H : B × K → T}
    (hH : Continuous H) (V : Set K) : IsClosed (ConstantSection H V) := by
  have he : ConstantSection H V =
      ⋂ c : V, ⋂ d : V, {x | H (x,(c : K)) = H (x,(d : K))} := by
    ext x
    simp only [ConstantSection, mem_setOf_eq, mem_iInter]
    constructor
    · intro hx c d
      exact hx c c.property d d.property
    · intro hx c hc d hd
      exact hx ⟨c,hc⟩ ⟨d,hd⟩
  rw [he]
  apply isClosed_iInter
  intro c
  apply isClosed_iInter
  intro d
  have hc : Continuous (fun x : B => (x,(c : K))) :=
    continuous_id.prodMk continuous_const
  have hd : Continuous (fun x : B => (x,(d : K))) :=
    continuous_id.prodMk continuous_const
  exact isClosed_eq (hH.comp hc) (hH.comp hd)

/-- Countably many codes on generic vertical fibers force entire basic
vertical patches to have one code on a dense union of horizontal open sets.
This is the Baire step used in the forced-merging obstruction. -/
theorem dense_constantSection_interiors [BaireSpace B] [BaireSpace K]
    [Nonempty K] [T2Space T] [Countable I]
    {H : B × K → T} (hH : Continuous H) (V : I → Set K)
    (hV : ∀ U : Set K, IsOpen U → U.Nonempty →
      ∃ i, (V i).Nonempty ∧ V i ⊆ U)
    {S : Set B} (hS : IsGδ S) (hdS : Dense S)
    (hcount : ∀ x ∈ S, (range (fun c : K => H (x,c))).Countable) :
    Dense (⋃ i : {i : I // (V i).Nonempty},
      interior (ConstantSection H (V i))) := by
  apply hS.dense_iUnion_interior_of_closed hdS
    (fun (i : {i : I // (V i).Nonempty}) => isClosed_constantSection hH (V i.1))
  intro x hx
  let g : K → T := fun c => H (x,c)
  have hg : Continuous g :=
    hH.comp (continuous_const.prodMk continuous_id)
  have hct : (range g).Countable := hcount x hx
  letI : Countable (range g) := hct.to_subtype
  have hcov : (⋃ z : range g, g ⁻¹' {(z : T)}) = univ := by
    apply eq_univ_of_forall
    intro c
    exact mem_iUnion.mpr ⟨⟨g c, ⟨c,rfl⟩⟩, rfl⟩
  obtain ⟨z, hz⟩ := nonempty_interior_of_iUnion_of_closed
    (fun z : range g => isClosed_singleton.preimage hg) hcov
  obtain ⟨i, hi, hsub⟩ := hV _ isOpen_interior hz
  refine mem_iUnion.mpr ⟨⟨i,hi⟩, ?_⟩
  intro c hc d hd
  have hcz : g c = (z : T) := interior_subset (hsub hc)
  have hdz : g d = (z : T) := interior_subset (hsub hd)
  exact hcz.trans hdz.symm

#print axioms isClosed_constantSection
#print axioms dense_constantSection_interiors

end P84BaireBudget
