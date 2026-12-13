import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

open Set

namespace P84NullFibers

-- Near x, only finitely many classes can contain pairs at distance ≥ ε.
theorem closed_of_locally_null {X Y : Type*} [MetricSpace X]
    (f : X → Y) (S : Set X) (hS : IsClosed S)
    (hFiber : ∀ y, IsClosed (f ⁻¹' {y}))
    (hNull : ∀ x : X, ∀ ε > 0, ∃ r > 0, ∃ bad : Set Y, bad.Finite ∧
      ∀ u ∈ Metric.ball x r, ∀ v, f v = f u → f u ∉ bad → dist u v < ε) :
    IsClosed (f ⁻¹' (f '' S)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_contra hn
  have hxS : x ∉ S := fun h => hn ⟨x, h, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hxS
  obtain ⟨r, hr, bad, hbad, hsmall⟩ := hNull x (ε/2) (by positivity)
  let F : Set X := ⋃ y ∈ bad \ {f x}, f ⁻¹' {y}
  have hF : IsClosed F :=
    (hbad.diff (t := {f x})).isClosed_biUnion (fun y _ => hFiber y)
  have hxF : x ∉ F := by
    simp [F]
  obtain ⟨s, hs, hsF⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hxF
  have hmin : 0 < min (ε/2) (min r s) := lt_min (by positivity) (lt_min hr hs)
  obtain ⟨u, hu, hus⟩ := Metric.mem_closure_iff.mp hx _ hmin
  have hdist := hus.trans_le (min_le_left _ _)
  have hur : u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact hus.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huf : u ∉ F := hsF (by
    rw [Metric.mem_ball, dist_comm]
    exact hus.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨v, hv, hfv⟩ := hu
  have hfx : f u ≠ f x := fun he => hn ⟨v, hv, hfv.trans he⟩
  have hfu : f u ∉ bad := fun hb =>
    huf (mem_iUnion.2 ⟨f u, mem_iUnion.2 ⟨⟨hb, hfx⟩, rfl⟩⟩)
  have hduv := hsmall u hur v hfv hfu
  have hve : v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_comm]
    calc
      dist x v ≤ dist x u + dist u v := dist_triangle _ _ _
      _ < ε := by linarith
  exact hball hve hv

#print axioms closed_of_locally_null
end P84NullFibers
