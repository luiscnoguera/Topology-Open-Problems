import Mathlib
open Set Topology
namespace ClosedGraphCore

def Core {X Y : Type*} (R : Set (X × Y)) : Set (X × Y) :=
  {p | p ∈ R ∧ (∀ z, (p.1,z) ∈ R → z = p.2) ∧
    (∀ w, (w,p.2) ∈ R → w = p.1)}

theorem openRectangleAvoidsClosure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (G : Set (X × Y)) (U : Set X) (V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint (U ×ˢ V) G)
    (x : X) (y : Y) (hx : x ∈ U) (hy : y ∈ V) :
    (x,y) ∉ closure G := by
  have hs : G ⊆ (U ×ˢ V)ᶜ := by
    intro p hp hpUV
    exact Set.disjoint_left.mp hd hpUV hp
  have hc : IsClosed (U ×ˢ V)ᶜ := (hU.prod hV).isClosed_compl
  intro hp
  exact closure_minimal hs hc hp ⟨hx,hy⟩

theorem coreContains {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set (X × Y)) (x : X) (y : Y) (hxy : (x,y) ∈ G)
    (hvert : ∀ z : Y, z ≠ y → ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ z ∈ V ∧ Disjoint (U ×ˢ V) G)
    (horiz : ∀ w : X, w ≠ x → ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ w ∈ U ∧ y ∈ V ∧ Disjoint (U ×ˢ V) G) :
    (x,y) ∈ Core (closure G) := by
  refine ⟨subset_closure hxy,?_,?_⟩
  · intro z hz
    by_contra hn
    obtain ⟨U,V,hU,hV,hx,hzV,hd⟩ := hvert z hn
    exact openRectangleAvoidsClosure G U V hU hV hd x z hx hzV hz
  · intro w hw
    by_contra hn
    obtain ⟨U,V,hU,hV,hwU,hy,hd⟩ := horiz w hn
    exact openRectangleAvoidsClosure G U V hU hV hd w y hwU hy hw

theorem coreFunctional {X Y : Type*} (R : Set (X × Y))
    {x : X} {y z : Y} (hy : (x,y) ∈ Core R) (hz : (x,z) ∈ Core R) :
    y = z := (hy.2.1 z hz.1).symm

theorem coreInjective {X Y : Type*} (R : Set (X × Y))
    {x w : X} {y : Y} (hx : (x,y) ∈ Core R) (hw : (w,y) ∈ Core R) :
    x = w := (hx.2.2 w hw.1).symm

end ClosedGraphCore
#print axioms ClosedGraphCore.openRectangleAvoidsClosure
#print axioms ClosedGraphCore.coreContains
#print axioms ClosedGraphCore.coreFunctional
#print axioms ClosedGraphCore.coreInjective
