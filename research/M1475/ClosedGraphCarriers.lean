import Mathlib
open Set Topology
namespace ClosedGraphCarriers

def GraphOn {X Y : Type*} (A : Set X) (f : A → Y) : Set (X × Y) :=
  {p | ∃ a : A, p = (a.val, f a)}

theorem vertical_unique {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (A : Set X) (f : A → Y) (hf : Continuous f)
    (a : A) (y : Y) (h : (a.val, y) ∈ closure (GraphOn A f)) :
    y = f a := by
  by_contra hne
  obtain ⟨V, W, hV, hW, haV, hyW, hdis⟩ := t2_separation (Ne.symm hne)
  have hpre : IsOpen (f ⁻¹' V) := hV.preimage hf
  obtain ⟨U, hU, hEq⟩ := isOpen_induced_iff.mp hpre
  have haU : a.val ∈ U := by
    have ha : a ∈ f ⁻¹' V := haV
    rw [← hEq] at ha
    exact ha
  have hrect : IsOpen (U ×ˢ W) := hU.prod hW
  have hsub : GraphOn A f ⊆ (U ×ˢ W)ᶜ := by
    rintro p ⟨b, rfl⟩ hb
    have hbV : f b ∈ V := by
      have hbU : b ∈ Subtype.val ⁻¹' U := hb.1
      rw [hEq] at hbU
      exact hbU
    exact Set.disjoint_left.mp hdis hbV hb.2
  exact (closure_minimal hsub hrect.isClosed_compl h) ⟨haU, hyW⟩

def Recovered {X Y : Type*} (C : Set (X × Y)) : Set (X × Y) :=
  {p | p ∈ C ∧ (∀ y, (p.1,y) ∈ C → y = p.2) ∧
    (∀ x, (x,p.2) ∈ C → x = p.1)}

theorem recovered_forward {X Y : Type*} (C : Set (X × Y))
    (x : X) (y z : Y) (hy : (x,y) ∈ Recovered C)
    (hz : (x,z) ∈ Recovered C) : z = y :=
  hy.2.1 z hz.1

theorem recovered_backward {X Y : Type*} (C : Set (X × Y))
    (x z : X) (y : Y) (hx : (x,y) ∈ Recovered C)
    (hz : (z,y) ∈ Recovered C) : z = x :=
  hx.2.2 z hz.1

theorem recovered_extension {X Y : Type*} (C R : Set (X × Y))
    (hsub : R ⊆ C)
    (hv : ∀ x y, (x,y) ∈ R → ∀ z, (x,z) ∈ C → z = y)
    (hh : ∀ x y, (x,y) ∈ R → ∀ z, (z,y) ∈ C → z = x) :
    R ⊆ Recovered C := by
  rintro ⟨x,y⟩ hxy
  exact ⟨hsub hxy, hv x y hxy, hh x y hxy⟩

end ClosedGraphCarriers
#print axioms ClosedGraphCarriers.vertical_unique
#print axioms ClosedGraphCarriers.recovered_forward
#print axioms ClosedGraphCarriers.recovered_backward
#print axioms ClosedGraphCarriers.recovered_extension
