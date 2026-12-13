import Mathlib

open Set Filter Topology

namespace P84StagedFibers

theorem hits_closed_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedMap f) {A : Set X} {y : Y}
    (hy : y ∈ closure (f '' A)) :
    ∃ x ∈ closure A, f x = y := by
  exact closure_minimal (image_mono subset_closure) (hf _ isClosed_closure) hy

theorem closed_activated_relation {X ι : Type*} [TopologicalSpace X]
    {V : ι → Set X} {R : ι → Set (X × X)}
    (hV : ∀ n, IsOpen (V n)) (hR : ∀ n, IsClosed (R n)) :
    IsClosed {p : X × X | ∀ n, p.1 ∈ V n → p ∈ R n} := by
  have he : {p : X × X | ∀ n, p.1 ∈ V n → p ∈ R n} =
      ⋂ n, (Prod.fst ⁻¹' V n)ᶜ ∪ R n := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
    simp [imp_iff_not_or]
  rw [he]
  exact isClosed_iInter fun n => ((hV n).preimage continuous_fst).isClosed_compl.union (hR n)

theorem closed_relation_recovers_distinct_label_limit {X Y Q : Type*} [MetricSpace X]
    [TopologicalSpace Y] {f : X → Y} {q : X → Q}
    (hf : IsClosedMap f) (hc : Continuous f)
    (hgraph : IsClosed {p : X × X | q p.1 = q p.2})
    (hsub : ∀ a b, q a = q b → f a = f b)
    {A : Set X} (hA : IsClosed A)
    {u v : ℕ → X} {x : X} (hux : Tendsto u atTop (𝓝 x))
    (hvA : ∀ i, v i ∈ A) (hvq : ∀ i, q (v i) = q (u i))
    (hmiss : ∀ i, f (u i) ≠ f x) :
    ∃ z ∈ A, q z = q x := by
  let y := f x
  have hfux : Tendsto (fun i => f (u i)) atTop (𝓝 y) := (hc.tendsto x).comp hux
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ closure (range v), f z = y := by
    apply hits_closed_lift hf
    apply mem_closure_of_tendsto hfux
    exact Eventually.of_forall fun i => ⟨v i, ⟨i, rfl⟩, hsub _ _ (hvq i)⟩
  have hzA : z ∈ A := closure_minimal (range_subset_iff.mpr hvA) hA hz
  have htail : ∀ N : ℕ, z ∈ closure (v '' Ici N) := by
    intro N
    let I := {i : ℕ | i < N}
    have hfin : (v '' I).Finite := (finite_lt_nat N).image v
    have hzsmall : z ∉ v '' I := by
      rintro ⟨i, _, hi⟩
      exact hmiss i ((hsub _ _ (hvq i)).symm.trans (congrArg f hi |>.trans hzy))
    have hcontain : range v ⊆ v '' I ∪ closure (v '' Ici N) := by
      rintro w ⟨i, rfl⟩
      rcases lt_or_ge i N with hi | hi
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr (subset_closure ⟨i, hi, rfl⟩)
    exact (closure_minimal hcontain (hfin.isClosed.union isClosed_closure) hz).resolve_left hzsmall
  have hp : (z, x) ∈ {p : X × X | q p.1 = q p.2} := by
    have hc' : (z, x) ∈ closure (range (fun i => (v i, u i))) := by
      rw [mem_closure_iff]
      intro U hU hpU
      obtain ⟨V, W, hV, hW, hzV, hxW, hVW⟩ := isOpen_prod_iff.mp hU z x hpU
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (hW.mem_nhds hxW))
      obtain ⟨w, hwV, i, hi, rfl⟩ := mem_closure_iff.mp (htail N) V hV hzV
      exact ⟨(v i, u i), hVW ⟨hwV, hN i hi⟩, ⟨i, rfl⟩⟩
    exact closure_minimal (range_subset_iff.mpr hvq) hgraph hc'
  exact ⟨z, hzA, hp⟩

#print axioms hits_closed_lift
#print axioms closed_activated_relation
#print axioms closed_relation_recovers_distinct_label_limit
end P84StagedFibers
