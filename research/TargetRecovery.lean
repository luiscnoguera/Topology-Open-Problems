import P56P57Certificates
open Set TestSpaceCertificates
universe u
namespace TargetRecovery
variable {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
def NatTop (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z] :
    TopologicalSpace C(Y,Z) := Greatest (Concrete Y Z) (univ : Set (Labelled C(Y,Z)))
def PostLabel (q : C(Z,W)) (a : Labelled C(Y,Z)) : Labelled C(Y,W) :=
  ⟨a.carrier,a.topology,fun x => q.comp (a.label x)⟩
theorem joint_observation (q : C(Z,W))
    (ho : ∀ U : Set Z, IsOpen U → ∃ V : Set W, IsOpen V ∧ U = q ⁻¹' V)
    (a : Labelled C(Y,Z)) : Joint Y Z a ↔ Joint Y W (PostLabel q a) := by
  letI : TopologicalSpace a.carrier := a.topology
  change Continuous (fun p : a.carrier × Y => a.label p.1 p.2) ↔
    Continuous (fun p : a.carrier × Y => q (a.label p.1 p.2))
  constructor
  · intro h
    exact q.continuous.comp h
  · intro h
    apply continuous_def.mpr
    intro U hU
    obtain ⟨V,hV,rfl⟩ := ho U hU
    exact h.isOpen_preimage _ hV
theorem natural_post_pullback (q : C(Z,W)) (V : Set C(Y,W))
    (hV : (NatTop Y W).IsOpen V) :
    (NatTop Y Z).IsOpen ((fun f : C(Y,Z) => q.comp f) ⁻¹' V) := by
  intro a ha hr
  let b := PostLabel q a
  have hj : Joint Y Z a := (concrete_RC_iff Y Z a).mp hr
  have hb : RC (Concrete Y W) b := (concrete_RC_iff Y W b).mpr (by
    letI : TopologicalSpace b.carrier := b.topology
    change Continuous (fun p : b.carrier × Y => q (a.label p.1 p.2))
    exact q.continuous.comp hj)
  exact hV b (mem_univ _) hb
theorem natural_saturated (q : C(Z,W))
    (ho : ∀ U : Set Z, IsOpen U → ∃ V : Set W, IsOpen V ∧ U = q ⁻¹' V)
    (U : Set C(Y,Z)) (hU : (NatTop Y Z).IsOpen U)
    (f g : C(Y,Z)) (he : q.comp f = q.comp g) (hf : f ∈ U) : g ∈ U := by
  let a : Labelled C(Y,Z) := ⟨ULift.{u} Bool,⊤,fun b => if b.down then f else g⟩
  have hj : Joint Y W (PostLabel q a) := by
    letI : TopologicalSpace (ULift.{u} Bool) := ⊤
    change Continuous (fun p : ULift.{u} Bool × Y => q ((if p.1.down then f else g) p.2))
    have hh : (fun p : ULift.{u} Bool × Y => q ((if p.1.down then f else g) p.2)) =
      (fun p : ULift.{u} Bool × Y => q (f p.2)) := by
      funext p
      by_cases hp : p.1.down = true
      · simp [hp]
      · simp only [if_neg hp]
        exact (congrArg (fun k : C(Y,W) => k p.2) he).symm
    rw [hh]
    exact q.continuous.comp (f.continuous.comp continuous_snd)
  have hr := (concrete_RC_iff Y Z a).mpr ((joint_observation q ho a).mpr hj)
  have hopen := hU a (mem_univ _) hr
  change (⊤ : TopologicalSpace (ULift.{u} Bool)).IsOpen (a.label ⁻¹' U) at hopen
  change a.label ⁻¹' U = ∅ ∨ a.label ⁻¹' U = univ at hopen
  rcases hopen with h|h
  · have ht : (⟨true⟩ : ULift.{u} Bool) ∈ a.label ⁻¹' U := by simpa [a] using hf
    rw [h] at ht
    exact False.elim ht
  · have ht : (⟨false⟩ : ULift.{u} Bool) ∈ a.label ⁻¹' U := by rw [h]; trivial
    simpa [a] using ht
theorem natural_quotient (q : C(Z,W)) (r : C(W,Z))
    (ho : ∀ U : Set Z, IsOpen U → ∃ V : Set W, IsOpen V ∧ U = q ⁻¹' V)
    (hs : ∀ w, q (r w) = w) (U : Set C(Y,Z)) :
    (NatTop Y Z).IsOpen U ↔ ∃ V : Set C(Y,W), (NatTop Y W).IsOpen V ∧
      U = (fun f : C(Y,Z) => q.comp f) ⁻¹' V := by
  constructor
  · intro hU
    let V := (fun g : C(Y,W) => r.comp g) ⁻¹' U
    have hV := natural_post_pullback r U hU
    refine ⟨V,hV,?_⟩
    ext f
    have he : q.comp f = q.comp (r.comp (q.comp f)) := by
      ext y
      change q (f y) = q (r (q (f y)))
      rw [hs]
    exact ⟨fun hf => natural_saturated q ho U hU f _ he hf,
      fun hf => natural_saturated q ho U hU _ f he.symm hf⟩
  · rintro ⟨V,hV,rfl⟩
    exact natural_post_pullback q V hV
theorem observation_test (q : C(Z,W)) (V : Set W) (K : Set Y) :
    {f : C(Y,Z) | ∀ y ∈ K, f y ∈ q ⁻¹' V} =
      (fun f : C(Y,Z) => q.comp f) ⁻¹' {g | ∀ y ∈ K, g y ∈ V} := rfl
theorem observation_family (q : C(Z,W)) (V : Set W) (A : Set (Set Y)) :
    {f : C(Y,Z) | f ⁻¹' (q ⁻¹' V) ∈ A} =
      (fun f : C(Y,Z) => q.comp f) ⁻¹' {g | g ⁻¹' V ∈ A} := rfl
#print axioms joint_observation
#print axioms natural_quotient
#print axioms observation_test
#print axioms observation_family
end TargetRecovery
