import P56P57Certificates
open Set TestSpaceCertificates
universe u
namespace ClassRecovery
variable {M : Type u} (S : RectSpec M)
abbrev SpaceClass := (X : Type u) → TopologicalSpace X → Prop
def Labels (A : SpaceClass.{u}) : Set (Labelled M) := {s | A s.carrier s.topology}
def Safe (t : TopologicalSpace M) (X : Type u) (q : TopologicalSpace X) : Prop :=
  ∀ g : X → M, RC S ⟨X,q,g⟩ → OpenLe t (Profile ⟨X,q,g⟩)
def Witness (U : Set M) (X : Type u) (q : TopologicalSpace X) : Prop :=
  ∃ g : X → M, RC S ⟨X,q,g⟩ ∧ ¬ q.IsOpen (g ⁻¹' U)
def IdentityLabel (t : TopologicalSpace M) : Labelled M := ⟨M,t,id⟩
theorem id_profile (t : TopologicalSpace M) : Profile (IdentityLabel t) = t := by
  ext U
  change t.IsOpen (id ⁻¹' U) ↔ t.IsOpen U
  simp
theorem identity_pullback (t : TopologicalSpace M) (s : Labelled M)
    (h : RC S (IdentityLabel t)) (hc : OpenLe t (Profile s)) : RC S s := by
  intro x i
  obtain ⟨R, hR, U, ho, hx, hsub⟩ := h (s.label x) i
  exact ⟨R,hR,s.label ⁻¹' U,hc U ho,hx,fun z hz => hsub hz⟩
theorem greatest_eq_iff (A : SpaceClass.{u}) (t : TopologicalSpace M) :
    Greatest S (Labels A) = t ↔
      (∀ X q, A X q → Safe S t X q) ∧
      (∀ U, ¬ t.IsOpen U → ∃ X q, A X q ∧ Witness S U X q) := by
  classical
  constructor
  · intro h
    constructor
    · intro X q ha g hg U hu
      have hu' : (Greatest S (Labels A)).IsOpen U := h.symm ▸ hu
      exact hu' ⟨X,q,g⟩ ha hg
    · intro U hu
      have hn : ¬ (Greatest S (Labels A)).IsOpen U := by rwa [h]
      change ¬ (∀ s ∈ Labels A, RC S s → (Profile s).IsOpen U) at hn
      push_neg at hn
      obtain ⟨s,hs,hr,hbad⟩ := hn
      exact ⟨s.carrier,s.topology,hs,s.label,hr,hbad⟩
  · rintro ⟨hs,hw⟩
    ext U
    constructor
    · intro hu
      by_contra hn
      obtain ⟨X,q,ha,g,hg,hbad⟩ := hw U hn
      exact hbad (hu ⟨X,q,g⟩ ha hg)
    · intro hu s ha hr
      exact hs s.carrier s.topology ha s.label hr U hu
theorem P58 (A : SpaceClass.{u}) :
    A M (Greatest S (Labels A)) ↔
      ∃ t : TopologicalSpace M, A M t ∧
        (∀ X q, A X q → Safe S t X q) ∧
        (∀ U, ¬ t.IsOpen U → ∃ X q, A X q ∧ Witness S U X q) := by
  constructor
  · intro h
    exact ⟨_,h,(greatest_eq_iff S A _).mp rfl⟩
  · rintro ⟨t,ha,hs,hw⟩
    rwa [(greatest_eq_iff S A t).mpr ⟨hs,hw⟩]
theorem identity_forces_greatest (A : SpaceClass.{u}) (t : TopologicalSpace M)
    (ha : A M t) (hs : ∀ X q, A X q → Safe S t X q)
    (hi : RC S (IdentityLabel t)) : Greatest S (Labels A) = t := by
  ext U
  constructor
  · intro hu
    have h := hu (IdentityLabel t) ha hi
    rwa [id_profile] at h
  · intro hu s hmem hr
    exact hs s.carrier s.topology hmem s.label hr U hu
theorem P59 (A : SpaceClass.{u}) :
    (A M (Greatest S (Labels A)) ∧ Admits S (Labels A) (Greatest S (Labels A))) ↔
      ∃ t : TopologicalSpace M, A M t ∧ RC S (IdentityLabel t) ∧
        (∀ X q, A X q → Safe S t X q) := by
  constructor
  · rintro ⟨ha,had⟩
    let t := Greatest S (Labels A)
    have hi : RC S (IdentityLabel t) := had (IdentityLabel t) ha (by
      rw [id_profile]; exact openLe_refl t)
    exact ⟨t,ha,hi,(greatest_eq_iff S A t).mp rfl |>.1⟩
  · rintro ⟨t,ha,hi,hs⟩
    rw [identity_forces_greatest S A t ha hs hi]
    exact ⟨ha,fun s _ hc => identity_pullback S t s hi hc⟩
#print axioms id_profile
#print axioms identity_pullback
#print axioms greatest_eq_iff
#print axioms P58
#print axioms identity_forces_greatest
#print axioms P59
section ConcreteBook
variable (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]
theorem P58_book (A : SpaceClass.{u}) :
    A C(Y,Z) (Greatest (Concrete Y Z) (Labels A)) ↔
      ∃ t : TopologicalSpace C(Y,Z), A C(Y,Z) t ∧
        (∀ X q, A X q → Safe (Concrete Y Z) t X q) ∧
        (∀ U, ¬ t.IsOpen U → ∃ X q, A X q ∧ Witness (Concrete Y Z) U X q) :=
  P58 (Concrete Y Z) A
theorem P59_book (A : SpaceClass.{u}) :
    (A C(Y,Z) (Greatest (Concrete Y Z) (Labels A)) ∧
      BookAdmits Y Z (Labels A) (Greatest (Concrete Y Z) (Labels A))) ↔
      ∃ t : TopologicalSpace C(Y,Z), A C(Y,Z) t ∧
        Joint Y Z (IdentityLabel t) ∧ (∀ X q, A X q → Safe (Concrete Y Z) t X q) := by
  rw [book_admits_iff]
  exact (P59 (Concrete Y Z) A).trans (by
    simp only [concrete_RC_iff])
#print axioms P58_book
#print axioms P59_book
end ConcreteBook
end ClassRecovery
