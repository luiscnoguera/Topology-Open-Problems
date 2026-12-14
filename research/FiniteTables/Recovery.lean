import Mathlib
open Set Filter Topology
theorem passTableEntry {X : Type*} [MetricSpace X] {S : Set X} (hs : IsClosed S)
    {u : ℕ → X} {x : X} (h : Tendsto u atTop (𝓝 x)) (he : ∀ᶠ n in atTop, u n ∈ S) :
    x ∈ S := by
  exact IsClosed.mem_of_frequently_of_tendsto hs (Eventually.frequently he) h
#print axioms passTableEntry

-- The same subsequence recovers every row and every closed side condition.
theorem recoverTable {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (u : ℕ → ℕ → Y) (C : ℕ → Set (ℕ → Y))
    (closed : ∀ j, IsClosed (C j))
    (trials : ∀ j, ∀ᶠ n in atTop, u n ∈ C j) :
    ∃ f : ℕ → Y, (∀ j, f ∈ C j) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto (fun n => u (φ n) i) atTop (𝓝 (f i)) := by
  obtain ⟨f, _, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (u n))
  refine ⟨f, fun j => (closed j).mem_of_tendsto ht (hφ.tendsto_atTop.eventually (trials j)),
    φ, hφ, fun i => ?_⟩
  exact ((continuous_apply i).tendsto f).comp ht

#print axioms recoverTable

theorem recoverControl {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (x : ℕ → X) (f : ℕ → Y) (u : ℕ → ℕ → Y)
    (lim : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (f i)))
    (b r : ℕ → ℝ) (pos : ∀ k, 0 < b k) (small : ∀ ε > 0, ∃ k, r k < ε)
    (trial : ∀ i j k, dist (x i) (x j) < b k →
      ∀ᶠ n in atTop, dist (u n i) (u n j) ≤ r k) :
    ∀ ε > 0, ∃ δ > 0, ∀ i j, dist (x i) (x j) < δ → dist (f i) (f j) < ε := by
  intro ε he
  obtain ⟨k, hk⟩ := small ε he
  refine ⟨b k, pos k, fun i j hij => lt_of_le_of_lt ?_ hk⟩
  exact passTableEntry (S := Set.Iic (r k)) isClosed_Iic
    ((lim i).dist (lim j)) (trial i j k hij)

#print axioms recoverControl

theorem twoOrbits {X : Type*} (R : X → X → Prop) (tag : X → Bool)
    (inv : ∀ a b, R a b → tag a = tag b)
    (move : ∀ a b, tag a = tag b → R a b)
    (p q : X) (diff : tag p ≠ tag q) :
    ¬ R p q ∧ ∀ x, R p x ∨ R q x := by
  refine ⟨fun h => diff (inv p q h), fun x => ?_⟩
  by_cases h : tag p = tag x
  · exact Or.inl (move p x h)
  · right
    apply move
    cases hp : tag p <;> cases hq : tag q <;> cases hx : tag x <;> simp_all

#print axioms twoOrbits

-- A single root perturbation works for the whole finite tree.
theorem treeControl {X I : Type*} [MetricSpace X]
    (s : Finset I) (A B : I → Set X) (ε : ℝ)
    (close : ∀ i ∈ s, ∀ a ∈ A i, ∃ b ∈ B i, dist a b < ε) :
    ∀ a ∈ ⋃ i ∈ s, A i, ∃ b ∈ ⋃ i ∈ s, B i, dist a b < ε := by
  intro a ha
  obtain ⟨i, hi, hai⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨b, hb, hd⟩ := close i hi a hai
  exact ⟨b, Set.mem_iUnion₂.mpr ⟨i, hi, hb⟩, hd⟩

#print axioms treeControl

-- No open set in the endpoint plane inside a closed half-plane meets its diagonal.
theorem endpointBarrier (U : Set (ℝ × ℝ)) (ho : IsOpen U)
    (ord : ∀ p ∈ U, p.1 ≤ p.2) (x : ℝ) : (x,x) ∉ U := by
  intro hx
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho (x,x) hx
  have h : (x + ε/2, x) ∈ Metric.ball (x,x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    exact ⟨by rw [abs_of_pos (by positivity : 0 < ε/2)]; linarith, he⟩
  have bad : x + ε/2 ≤ x := ord _ (hb h)
  linarith

#print axioms endpointBarrier
