import Mathlib
open Set
namespace FiniteRemainderAction

def Defect {D F : Type*} (r : D → F) (g : D → D) (u : F → F) : Set D :=
  {x | r (g x) ≠ u (r x)}

theorem defectCompose {D F : Type*} (r : D → F)
    (g h : D → D) (u v : F → F) :
    Defect r (g ∘ h) (u ∘ v) ⊆ Defect r h v ∪ h ⁻¹' Defect r g u := by
  intro x hx
  by_contra hout
  have hh : r (h x) = v (r x) := by
    by_contra hn
    exact hout (Or.inl hn)
  have hg : r (g (h x)) = u (r (h x)) := by
    by_contra hn
    exact hout (Or.inr hn)
  exact hx (by change r (g (h x)) = u (v (r x)); rw [hg, hh])

theorem finiteDefectCompose {D F : Type*} (r : D → F)
    (g h : D → D) (u v : F → F) (hi : Function.Injective h)
    (hg : (Defect r g u).Finite) (hh : (Defect r h v).Finite) :
    (Defect r (g ∘ h) (u ∘ v)).Finite := by
  have hp : (h ⁻¹' Defect r g u).Finite :=
    Set.Finite.preimage (fun _ _ _ _ he => hi he) hg
  exact (hh.union hp).subset (defectCompose r g h u v)

theorem goodFiberOutsideExceptions {D F : Type*} (r : D → F)
    (g : D → D) (u : F → F) (K : Set D) (p : F)
    (x : D) (hx : r x = p)
    (havoid : x ∉ Defect r g u ∪ g ⁻¹' K) :
    r (g x) = u p ∧ g x ∉ K := by
  constructor
  · by_contra hn
    apply havoid
    exact Or.inl (by simpa [Defect, hx] using hn)
  · intro hk
    exact havoid (Or.inr hk)

end FiniteRemainderAction
#print axioms FiniteRemainderAction.defectCompose
#print axioms FiniteRemainderAction.finiteDefectCompose
#print axioms FiniteRemainderAction.goodFiberOutsideExceptions
