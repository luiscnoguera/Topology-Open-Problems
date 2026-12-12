import Mathlib

open Set Filter Topology
namespace P1144TimeSeams

private theorem cantor_not_countable : ¬ Countable (ℕ → Bool) := by
  intro hc
  letI := hc
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k,hk⟩ := hf (fun n => !(f n n))
  have e := congrFun hk k
  change f k k = !(f k k) at e
  cases h : f k k <;> simp [h] at e

/-- A nonempty residual set either has an isolated point or is uncountable.
The space can be a closed time interval with its relative topology. -/
theorem isolated_residual {T : Type*} [MetricSpace T] [CompleteSpace T]
    (B : Set T) (hc : IsClosed B) (hn : B.Nonempty) (hcount : B.Countable) :
    ∃ t ∈ B, ∃ W ∈ 𝓝 t, W ∩ B ⊆ {t} := by
  classical
  by_contra h
  have hp : Perfect B := ⟨hc,preperfect_iff_nhds.mpr (by
    intro t ht W hW
    by_contra he
    apply h
    refine ⟨t,ht,W,hW,?_⟩
    intro y hy
    exact mem_singleton_iff.mpr (not_not.mp (fun hne => he ⟨y,hy,hne⟩)))⟩
  obtain ⟨f,hf,_,hi⟩ := hp.exists_nat_bool_injection hn
  letI : Countable B := hcount.to_subtype
  exact cantor_not_countable
    (Function.Injective.countable (f := fun x => (⟨f x,hf (mem_range_self x)⟩ : B))
      (fun x y he => hi (congrArg Subtype.val he)))

theorem no_countable_residual {T : Type*} [MetricSpace T] [CompleteSpace T]
    (G B : Set T) (ho : IsOpen G) (hcount : B.Countable) (hbad : Gᶜ ⊆ B)
    (hseam : ∀ t ∉ G, ∀ W ∈ 𝓝 t, W ∩ Gᶜ ⊆ {t} → t ∈ G) :
    G = univ := by
  apply eq_univ_of_forall
  intro t
  by_contra ht
  obtain ⟨s,hs,W,hW,hsub⟩ :=
    isolated_residual Gᶜ ho.isClosed_compl ⟨t,ht⟩ (hcount.mono hbad)
  exact hs (hseam s hs W hW hsub)

/-- Endpoints on a stationary bridge collapse to the same spacetime point,
when the duration tends to zero. The pair keeps both endpoints explicit. -/
theorem stationary_seam {X : Type*} [TopologicalSpace X] (a b : ℕ → ℝ)
    (x : ℕ → X) (s : ℝ) (y : X)
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 s))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => ((a n,x n),(b n,x n))) atTop (𝓝 ((s,y),(s,y))) :=
  (ha.prodMk_nhds hx).prodMk_nhds (hb.prodMk_nhds hx)

#print axioms isolated_residual
#print axioms no_countable_residual
#print axioms stationary_seam
end P1144TimeSeams
