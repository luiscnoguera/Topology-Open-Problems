import Mathlib

/-! The interval interpolation bridge for P1144 endpoint relations.
Continuity and compact graph convergence are addressed in the manuscript. -/

namespace P1144Endpoints

variable {T X : Type*} [LinearOrder T]

/-- Reconstruct the unique ordered section once every intermediate slice
factors the endpoint pair and arrivals at a fixed time are unique. -/
theorem reconstruct_interval (R : X → X → Prop) (time : X → T)
    (trans : Transitive R)
    (unique : ∀ {x y z}, R x y → R x z → time y = time z → y = z)
    (factor : ∀ {x y}, R x y → ∀ t ∈ Set.Icc (time x) (time y),
      ∃ z, time z = t ∧ R x z ∧ R z y)
    {a b : X} (hab : R a b) :
    ∃ sectionMap : Set.Icc (time a) (time b) → X,
      (∀ t, time (sectionMap t) = t.val) ∧
      (∀ s t, s ≤ t → R (sectionMap s) (sectionMap t)) ∧
      (∀ t x, time x = t.val → R a x → x = sectionMap t) := by
  classical
  have existsPoint (t : Set.Icc (time a) (time b)) :
      ∃ z, time z = t.val ∧ R a z ∧ R z b := factor hab t.val t.property
  choose f ht haf hfb using existsPoint
  refine ⟨f,ht,?_,?_⟩
  · intro s t hst
    have ht' : t.val ∈ Set.Icc (time (f s)) (time b) :=
      ⟨by rw [ht s]; exact hst,t.property.2⟩
    obtain ⟨z,hz,hsz,_⟩ := factor (hfb s) t.val ht'
    have he := unique (trans (haf s) hsz) (haf t) (hz.trans (ht t).symm)
    exact he ▸ hsz
  · intro t x hx hax
    exact unique hax (haf t) (hx.trans (ht t).symm)

/-- Equality of time cannot coexist with two distinct graph values when
all ordered pairs of candidate graph points satisfy the endpoint test. -/
theorem graph_fibers_unique (R : X → X → Prop) (time : X → T) (S : Set X)
    (sameTime : ∀ x y, R x y → time x = time y → x = y)
    (orderedPairs : ∀ x ∈ S, ∀ y ∈ S, time x ≤ time y → R x y) :
    Set.InjOn time S := by
  intro x hx y hy he
  exact sameTime x y (orderedPairs x hx y hy he.le) he

#print axioms reconstruct_interval
#print axioms graph_fibers_unique
end P1144Endpoints
