import Mathlib
open Set Filter Topology

theorem separatedObservation {ι A : Type*} (K : ι → Set A)
    (h : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (x y : ι → A) (hx : ∀ i, x i ∈ K i) (hy : ∀ i, y i ∈ K i)
    (he : Set.range x = Set.range y) : x = y := by
  funext i
  have hm : x i ∈ Set.range y := by
    rw [← he]
    exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hm
  by_cases hij : i = j
  · subst j
    exact hj.symm
  · have hmem : x i ∈ K j := by rw [← hj]; exact hy j
    exact False.elim (Set.disjoint_left.mp (h i j hij) (hx i) hmem)

theorem retractImageFix {A B : Type*} (i : A → B) (r : B → A)
    (h : Function.LeftInverse r i) (s : Set A) : r '' (i '' s) = s := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [h y] using hy
  · intro hx
    exact ⟨i x, ⟨x, hx, rfl⟩, h x⟩

theorem commutationLimit {A : Type*} [MetricSpace A]
    (f g : A → A) (hf : Continuous f) (u : ℕ → A → A) (h : A → A)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (h x)))
    (he : ∀ x, Tendsto (fun n => dist (f (u n x)) (u n (g x))) atTop (𝓝 0)) :
    ∀ x, f (h x) = h (g x) := by
  intro x
  have h1 : Tendsto (fun n => f (u n x)) atTop (𝓝 (f (h x))) :=
    hf.continuousAt.tendsto.comp (ht x)
  have hd : Tendsto (fun n => dist (f (u n x)) (u n (g x))) atTop
      (𝓝 (dist (f (h x)) (h (g x)))) := h1.dist (ht (g x))
  exact dist_eq_zero.mp (tendsto_nhds_unique hd (he x))

theorem prefixCopiesMeet {A B : Type*} (g0 g1 : A → A) (head : B → A)
    (t : B) (h : g0 (head t) = g1 (head t)) :
    (Set.range (fun z : B => (g0 (head z), z)) ∩
      Set.range (fun z : B => (g1 (head z), z))).Nonempty := by
  refine ⟨(g0 (head t), t), ⟨⟨t, rfl⟩, ⟨t, ?_⟩⟩⟩
  exact congrArg (fun a => (a, t)) h.symm

#print axioms separatedObservation
#print axioms retractImageFix
#print axioms commutationLimit
#print axioms prefixCopiesMeet
