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
