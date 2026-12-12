import Mathlib

open Set Filter Topology
namespace EscapingArms
universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- Fréchet extraction with the chosen closed neighborhood kept fixed. -/
theorem escaping_sequence [FrechetUrysohnSpace X] (p : X) (C D : Set X)
    (hC : C ∈ 𝓝 p) (hD : D ∉ 𝓝 p) :
    ∃ g : ℕ → X, Tendsto g atTop (𝓝 p) ∧ ∀ n, g n ∈ C \ D := by
  have hCnot : (C \ D)ᶜ ∉ 𝓝 p := by
    intro hn
    apply hD
    exact mem_of_superset (inter_mem hC hn) (by
      intro x hx
      by_contra hxD
      exact hx.2 ⟨hx.1,hxD⟩)
  have hcl : p ∈ closure (C \ D) := by
    rw [mem_closure_iff]
    intro U hU hp
    by_contra hn
    apply hCnot
    exact mem_of_superset (hU.mem_nhds hp) (fun x hx hxc => hn ⟨x,hx,hxc⟩)
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hcl
  exact ⟨g,ht,hg⟩

set_option maxHeartbeats 1200000 in
/-- The transfinite choice of escaping rows, for any well order with countable
proper initial segments. A network member can meet at most one resulting arm. -/
theorem choose_separated_arms [LinearOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (hinit : ∀ i : I, Countable {j : I // j < i})
    (p : X) (C : Set X) (P : Set (Set X))
    (hpc : ∀ x, {A ∈ P | x ∈ A}.Countable)
    (hEscape : ∀ Q : Set (Set X), Q ⊆ P → Q.Countable →
      ∃ g : ℕ → X, Tendsto g atTop (𝓝 p) ∧ ∀ n, g n ∈ C \ (insert p (⋃₀ Q))) :
    ∃ g : I → ℕ → X,
      (∀ i, Tendsto (g i) atTop (𝓝 p) ∧ ∀ n, g i n ∈ C \ {p}) ∧
      (∀ A ∈ P, {i | (range (g i) ∩ A).Nonempty}.Subsingleton) := by
  classical
  let Old (i : I) (prev : ∀ j, j < i → ℕ → X) : Set (Set X) :=
    ⋃ j : {j : I // j < i}, ⋃ n : ℕ, {A ∈ P | prev j.val j.property n ∈ A}
  have hsub (i : I) (prev : ∀ j, j < i → ℕ → X) : Old i prev ⊆ P := by
    intro A hA
    obtain ⟨j,hj⟩ := mem_iUnion.mp hA
    obtain ⟨n,hn⟩ := mem_iUnion.mp hj
    exact hn.1
  have hOld (i : I) (prev : ∀ j, j < i → ℕ → X) : (Old i prev).Countable := by
    letI := hinit i
    exact Set.countable_iUnion (fun j => Set.countable_iUnion (fun n => hpc (prev j.val j.property n)))
  let pick (i : I) (prev : ∀ j, j < i → ℕ → X) : ℕ → X :=
    (hEscape (Old i prev) (hsub i prev) (hOld i prev)).choose
  have H : ∃ g : I → ℕ → X, ∀ i, g i = pick i (fun j _ => g j) :=
    ⟨wf.fix pick, fun i => wf.fix_eq pick i⟩
  obtain ⟨g, gEq⟩ := H
  have hg (i : I) :
      Tendsto (g i) atTop (𝓝 p) ∧
      ∀ n, g i n ∈ C \ (insert p (⋃₀ (Old i (fun j _ => g j)))) := by
    rw [gEq i]
    exact (hEscape (Old i (fun j _ => g j)) (hsub i (fun j _ => g j)) (hOld i (fun j _ => g j))).choose_spec
  have separated : ∀ A ∈ P, ∀ ⦃i j : I⦄, i < j →
      (range (g i) ∩ A).Nonempty → ¬ (range (g j) ∩ A).Nonempty := by
    intro A hA i j hij hi hj
    obtain ⟨x,⟨n,rfl⟩,hn⟩ := hi
    obtain ⟨y,⟨m,rfl⟩,hm⟩ := hj
    have hAo : A ∈ Old j (fun k _ => g k) :=
      mem_iUnion.mpr ⟨⟨i,hij⟩, mem_iUnion.mpr ⟨n,hA,hn⟩⟩
    exact ((hg j).2 m).2 (mem_insert_of_mem _ (mem_sUnion.mpr ⟨A,hAo,hm⟩))
  refine ⟨g,?_,?_⟩
  · intro i
    exact ⟨(hg i).1,fun n => ⟨((hg i).2 n).1,fun hn => ((hg i).2 n).2
      (mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp hn)))⟩⟩
  · intro A hA i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (separated A hA h hi hj)
    · exact h
    · exact False.elim (separated A hA h hj hi)

#print axioms escaping_sequence
#print axioms choose_separated_arms
end EscapingArms
