import P91P92WeakBases

open Set Topology TopologicalSpace
namespace FiberBoundaryControl

def Cantor := ℕ → Bool

local instance : TopologicalSpace Cantor := inferInstanceAs (TopologicalSpace (ℕ → Bool))
local instance : CompactSpace Cantor := inferInstanceAs (CompactSpace (ℕ → Bool))

theorem cantor_uncountable : ¬ Countable Cantor := by
  intro h
  letI : Countable (ℕ → Bool) := h
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hg (fun n => !(g n n))
  have he : g n n = !(g n n) := congrFun hn n
  cases hh : g n n <;> simp [hh] at he

/-- A closed, open, continuous surjection can have a compact fiber with
uncountable boundary. Hence neither merely compact nor sigma-compact fibers
automatically supply the boundary hypothesis used by P84/P92. -/
theorem compact_fiber_unbounded_boundary :
    let f : ℝ × Cantor → ℝ := Prod.fst
    MetrizableSpace (ℝ × Cantor) ∧ Continuous f ∧ IsOpenMap f ∧ IsClosedMap f ∧ Function.Surjective f ∧
    (∀ y : ℝ, IsCompact (f ⁻¹' ({y} : Set ℝ))) ∧
    ¬ (WeakBaseTransfer.boundaryFiber f 0).Countable := by
  dsimp
  have hfiber (y : ℝ) : (Prod.fst : ℝ × Cantor → ℝ) ⁻¹' ({y} : Set ℝ) =
      ({y} : Set ℝ) ×ˢ (univ : Set Cantor) := by
    ext p
    simp
  have hInterior : interior ((Prod.fst : ℝ × Cantor → ℝ) ⁻¹' ({0} : Set ℝ)) = ∅ := by
    rw [hfiber 0,interior_prod_eq,interior_singleton]
    simp
  have hCompact (y : ℝ) : IsCompact ((Prod.fst : ℝ × Cantor → ℝ) ⁻¹' ({y} : Set ℝ)) := by
    rw [hfiber y]
    exact isCompact_singleton.prod isCompact_univ
  have hsurj : Function.Surjective (Prod.fst : ℝ × Cantor → ℝ) :=
    fun x => ⟨(x,fun _ => false),rfl⟩
  refine ⟨?_,continuous_fst,isOpenMap_fst,isClosedMap_fst_of_compactSpace,hsurj,hCompact,?_⟩
  · exact inferInstanceAs (MetrizableSpace (ℝ × (ℕ → Bool)))
  intro hc
  let F := WeakBaseTransfer.boundaryFiber (Prod.fst : ℝ × Cantor → ℝ) 0
  let j : Cantor → F := fun c => ⟨(0,c),by simp [F,WeakBaseTransfer.boundaryFiber,hInterior]⟩
  have hj : Function.Injective j := fun _ _ he => congrArg (fun w : F => w.val.2) he
  letI : Countable F := hc.to_subtype
  exact cantor_uncountable (hj.countable)

#print axioms cantor_uncountable
#print axioms compact_fiber_unbounded_boundary
end FiberBoundaryControl
