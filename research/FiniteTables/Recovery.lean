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

-- A common bound for the matched images of approaching rows.
theorem recoverRows {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (x : X) (y : Y) (a : ℕ → X) (z : ℕ → Y)
    (h : Tendsto a atTop (𝓝 x))
    (b r : ℕ → ℝ) (pos : ∀ k, 0 < b k) (small : ∀ ε > 0, ∃ k, r k < ε)
    (near : ∀ ε > 0, ∀ δ > 0, ∃ p : X, ∃ q : Y, ∃ v : ℕ → X, ∃ w : ℕ → Y,
      dist p x < δ ∧ dist q y < ε ∧ Tendsto v atTop (𝓝 p) ∧ Tendsto w atTop (𝓝 q) ∧
      ∀ k, ∀ᶠ n in atTop, dist (a n) (v n) < b k → dist (z n) (w n) ≤ r k) :
    Tendsto z atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨k, hk⟩ := small _ ht
  obtain ⟨p,q,v,w,hp,hq,hv,hw,ctrl⟩ := near _ ht _ (pos k)
  rw [dist_comm] at hp
  filter_upwards [(h.dist hv).eventually (Iio_mem_nhds hp),
    Metric.tendsto_nhds.mp hw _ ht, ctrl k] with n hab hwq hzw
  have e := hzw hab
  linarith [dist_triangle (z n) (w n) y, dist_triangle (w n) q y]

#print axioms recoverRows

-- Select one finite rooted approximation for each nearby root.
theorem arcNetRecovery {X : Type*} [MetricSpace X] (K : Set X) (x : X)
    (net : Finset X) (t : ℝ) (ht : 0 < t)
    (cover : ∀ a ∈ K, ∃ y ∈ net, dist a y < t/3)
    (arc : X → X → Set X)
    (test : ∀ y ∈ net, ∃ δ > 0, ∀ z, dist z x < δ →
      ∃ w, dist y w < t/3 ∧ w ∈ arc z w ∧
        ∀ a ∈ arc z w, ∃ b ∈ K, dist a b < t/3) :
    ∀ᶠ z in 𝓝 x, ∃ W : X → X,
      (∀ a ∈ K, ∃ b ∈ ⋃ i ∈ net, arc z (W i), dist a b < t) ∧
      (∀ b ∈ ⋃ i ∈ net, arc z (W i), ∃ a ∈ K, dist b a < t) := by
  classical
  have all : ∀ᶠ z in 𝓝 x, ∀ y ∈ net, ∃ w, dist y w < t/3 ∧ w ∈ arc z w ∧
      ∀ a ∈ arc z w, ∃ b ∈ K, dist a b < t/3 := by
    clear cover
    induction net using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨δ,hδ,hs⟩ := test i (Finset.mem_insert_self i s)
      filter_upwards [Metric.ball_mem_nhds x hδ,
        ih (fun y hy => test y (Finset.mem_insert_of_mem hy))] with z hz hz' y hy
      rcases Finset.mem_insert.mp hy with e | h
      · subst y
        exact hs z hz
      · exact hz' y h
  filter_upwards [all] with z hz
  letI : Nonempty X := ⟨x⟩
  choose! W hW using hz
  refine ⟨W, ?_, ?_⟩
  · intro a ha
    obtain ⟨y,hy,h⟩ := cover a ha
    refine ⟨W y, Set.mem_iUnion₂.mpr ⟨y,hy,(hW y hy).2.1⟩, ?_⟩
    linarith [(hW y hy).1, dist_triangle a y (W y)]
  · intro b hb
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨a,ha,hab⟩ := (hW y hy).2.2 b h
    exact ⟨a,ha,by linarith⟩

#print axioms arcNetRecovery
