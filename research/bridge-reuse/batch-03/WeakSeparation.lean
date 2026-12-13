import Mathlib.Data.Countable.Basic
import Mathlib.Order.WithBot

open Set Function

theorem bridge_countable_weak_separation {X I : Type*} [Countable I]
    (V : X → Set X) (N : I → Set X)
    (hnet : ∀ x : X, ∃ i, x ∈ N i ∧ N i ⊆ V x)
    (hweak : ∀ x y : X, x ≠ y → x ∉ V y ∨ y ∉ V x) :
    Countable X := by
  classical
  choose i hmem hsub using hnet
  apply Function.Injective.countable (f := i)
  intro x y hxy
  by_contra hne
  have hxy' : x ∈ V y := hsub y (hxy ▸ hmem x)
  have hyx' : y ∈ V x := hsub x (hxy.symm ▸ hmem y)
  exact (hweak x y hne).elim (fun h => h hxy') (fun h => h hyx')

#print axioms bridge_countable_weak_separation

theorem bridge_order_right_rays_weak_separation {X : Type*} [LinearOrder X]
    (x y : X) (h : x ≠ y) :
    x ∉ Ici y ∨ y ∉ Ici x := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact Or.inl (not_le_of_gt hlt)
  · exact Or.inr (not_le_of_gt hlt)

#print axioms bridge_order_right_rays_weak_separation
