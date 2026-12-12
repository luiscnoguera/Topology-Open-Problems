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

/-- Every nondecreasing list of requested times has a coherent chain of
choices. Adding a new requested time uses only factorization to the
original terminal endpoint. -/
theorem chain_of_schedule (R : X → X → Prop) (time : X → T)
    (factor : ∀ {x y}, R x y → ∀ t ∈ Set.Icc (time x) (time y),
      ∃ z, time z = t ∧ R x z ∧ R z y)
    {a b : X} (hab : R a b) (schedule : ℕ → T)
    (hfirst : schedule 0 = time a) (hm : Monotone schedule)
    (hbound : ∀ n, schedule n ≤ time b) :
    ∃ seq : ℕ → X, (∀ n, time (seq n) = schedule n) ∧
      (∀ n, R (seq n) (seq (n+1))) ∧ seq 0 = a := by
  classical
  have pick (n : ℕ) (x : {x : X // time x = schedule n ∧ R x b}) :
      ∃ y : {y : X // time y = schedule (n+1) ∧ R y b}, R x.val y.val := by
    obtain ⟨z,hz,hxz,hzb⟩ := factor x.property.2 (schedule (n+1))
      ⟨by rw [x.property.1]; exact hm (Nat.le_succ n), hbound (n+1)⟩
    exact ⟨⟨z,hz,hzb⟩,hxz⟩
  let seq : (n : ℕ) → {x : X // time x = schedule n ∧ R x b} :=
    Nat.rec ⟨a,hfirst.symm,hab⟩ (fun n x => (pick n x).choose)
  refine ⟨fun n => (seq n).val,fun n => (seq n).property.1,?_,rfl⟩
  intro n
  exact (pick n (seq n)).choose_spec

/-- The closure of an ordered sample chain still satisfies the two-point
test. Passing through the symmetric closed relation handles ties
without making a continuity assumption on the order comparisons. -/
theorem closure_chain {Y : Type*} [TopologicalSpace Y] (R : Y → Y → Prop)
    (time : Y → T) (S : Set Y)
    (closedR : IsClosed {p : Y × Y | R p.1 p.2})
    (monotoneR : ∀ x y, R x y → time x ≤ time y)
    (sameTime : ∀ x y, R x y → time x = time y → x = y)
    (orderedPairs : ∀ x ∈ S, ∀ y ∈ S, time x ≤ time y → R x y) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, time x ≤ time y → R x y := by
  let C : Set (Y × Y) := {p | R p.1 p.2} ∪ {p | R p.2 p.1}
  have closedC : IsClosed C := closedR.union (closedR.preimage continuous_swap)
  have hsub : S ×ˢ S ⊆ C := by
    intro p hp
    rcases le_total (time p.1) (time p.2) with h | h
    · exact Or.inl (orderedPairs _ hp.1 _ hp.2 h)
    · exact Or.inr (orderedPairs _ hp.2 _ hp.1 h)
  intro x hx y hy ht
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have he := closure_minimal hsub closedC hxy
  rcases he with he | he
  · exact he
  · have eq := sameTime y x he (le_antisymm (monotoneR y x he) ht)
    subst y
    exact he

#print axioms closure_chain
#print axioms chain_of_schedule
#print axioms reconstruct_interval
#print axioms graph_fibers_unique
end P1144Endpoints
