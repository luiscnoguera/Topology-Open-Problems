import P1004

/-! Reconstruct the core of Higes–Mitra's Nagata metric proof.
These are structural lemmas, not the full cover-construction theorem. -/
namespace NagataCertificates
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Laminar
variable {X : Type u}

def Meets (U V : Set X) : Prop := ∃ x, x ∈ U ∧ x ∈ V

def Laminar (F : Set (Set X)) : Prop :=
  ∀ U ∈ F, ∀ V ∈ F, Meets U V → U ⊆ V ∨ V ⊆ U

def absorb (F : Set (Set X)) (U : Set X) : Set X :=
  {x | x ∈ U ∨ ∃ V ∈ F, Meets V U ∧ x ∈ V}

theorem absorb_contains (F : Set (Set X)) (U : Set X) : U ⊆ absorb F U :=
  fun _ hx => Or.inl hx

/-- Once the earlier certificates are laminar, one-step absorption makes
every old certificate meeting the new one a subset of it. -/
theorem absorb_laminar (F : Set (Set X)) (hF : Laminar F)
    (U V : Set X) (hV : V ∈ F) (h : Meets V (absorb F U)) :
    V ⊆ absorb F U := by
  obtain ⟨x, hxV, hx⟩ := h
  rcases hx with hxU | ⟨W, hW, hWU, hxW⟩
  · exact fun y hy => Or.inr ⟨V, hV, ⟨x, hxV, hxU⟩, hy⟩
  · rcases hF V hV W hW ⟨x, hxV, hxW⟩ with hVW | hWV
    · exact fun y hy => Or.inr ⟨W, hW, hWU, hVW hy⟩
    · obtain ⟨z, hzW, hzU⟩ := hWU
      exact fun y hy => Or.inr ⟨V, hV, ⟨z, hWV hzW, hzU⟩, hy⟩

end Laminar

section Metric
variable {X : Type u} [MetricSpace X]

theorem absorb_close (F : Set (Set X)) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ V ∈ F, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D)
    (U : Set X) {x : X} (hx : x ∈ absorb F U) :
    ∃ y ∈ U, dist x y ≤ D := by
  rcases hx with hx | ⟨V, hV, ⟨y, hyV, hyU⟩, hx⟩
  · exact ⟨x, hx, by simpa using hD⟩
  · exact ⟨y, hyU, hb V hV x hx y hyV⟩

/-- Absorption preserves uniform mesh and loses at most twice the old mesh
in separation. No separation of the earlier family is needed. -/
theorem absorb_metric (F G : Set (Set X)) (D r : ℝ) (hD : 0 ≤ D)
    (hb : ∀ V ∈ F, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D)
    (hs : SeparatedFamily (r + 2*D) G) (hG : BoundedFamily G) :
    BoundedFamily (absorb F '' G) ∧ SeparatedFamily r (absorb F '' G) := by
  constructor
  · obtain ⟨E, hE⟩ := hG
    refine ⟨2*D+E, ?_⟩
    intro U hU x hx y hy
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨a, ha, hxa⟩ := absorb_close F D hD hb V hx
    obtain ⟨b, hb', hyb⟩ := absorb_close F D hD hb V hy
    have ht := dist_triangle x a y
    have ht' := dist_triangle a b y
    rw [dist_comm b y] at ht'
    have hd := hE V hV a ha b hb'
    linarith
  · intro U hU V hV hne x hx y hy
    obtain ⟨A, hA, rfl⟩ := hU
    obtain ⟨B, hB, rfl⟩ := hV
    have hAB : A ≠ B := fun h => hne (congrArg (absorb F) h)
    obtain ⟨a, ha, hxa⟩ := absorb_close F D hD hb A hx
    obtain ⟨b, hb', hyb⟩ := absorb_close F D hD hb B hy
    have hsep := hs A hA B hB hAB a ha b hb'
    have ht := dist_triangle a x b
    have ht' := dist_triangle x y b
    rw [dist_comm a x] at ht
    linarith

end Metric

section Distance
variable {X : Type u} {n : ℕ}

/-- A pair is certified at some level at most k in a finite-color hierarchy. -/
def Within (F : ℕ → Fin (n+1) → Set (Set X)) (k : ℕ) (x y : X) : Prop :=
  ∃ l ≤ k, ∃ i U, U ∈ F l i ∧ x ∈ U ∧ y ∈ U

theorem within_mono (F : ℕ → Fin (n+1) → Set (Set X)) {k l : ℕ} {x y : X}
    (h : k ≤ l) (hw : Within F k x y) : Within F l x y := by
  obtain ⟨m, hm, i, U, hU, hx, hy⟩ := hw
  exact ⟨m, hm.trans h, i, U, hU, hx, hy⟩

noncomputable def levelDistance (F : ℕ → Fin (n+1) → Set (Set X))
    (h : ∀ x y, ∃ k, Within F k x y) (x y : X) : ℕ := by
  classical
  exact Nat.find (h x y)

theorem level_spec (F : ℕ → Fin (n+1) → Set (Set X))
    (h : ∀ x y, ∃ k, Within F k x y) (x y : X) :
    Within F (levelDistance F h x y) x y := by
  classical
  exact Nat.find_spec (h x y)

theorem level_le (F : ℕ → Fin (n+1) → Set (Set X))
    (h : ∀ x y, ∃ k, Within F k x y) {x y : X} {k : ℕ}
    (hw : Within F k x y) : levelDistance F h x y ≤ k := by
  classical
  exact Nat.find_min' (h x y) hw

/-- A laminar finite-color hierarchy gives a metric with Nagata's N2_n
property, assuming a one-level enlargement rule for touching certificates. -/
theorem hierarchical_nagata
    (F : ℕ → Fin (n+1) → Set (Set X))
    (h : ∀ x y, ∃ k, Within F k x y)
    (hself : ∀ x, Within F 0 x x)
    (hzero : ∀ x y, Within F 0 x y → x = y)
    (hstep : ∀ k x y z, Within F k x y → Within F k y z → Within F (k+1) x z)
    (hnest : ∀ k l i U V, k ≤ l → U ∈ F k i → V ∈ F l i →
      Meets U V → U ⊆ V) :
    ∃ d : X → X → ℕ,
      (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x (y : Fin (n+2) → X), ∃ i j, i ≠ j ∧ d (y i) (y j) ≤ d x (y i)) := by
  classical
  let d := levelDistance F h
  have hz (x y : X) : d x y = 0 ↔ x = y := by
    constructor
    · intro he
      have hw := level_spec F h x y
      change d x y = 0 at he
      change Within F (d x y) x y at hw
      rw [he] at hw
      exact hzero x y hw
    · intro he
      subst y
      exact Nat.eq_zero_of_le_zero (level_le F h (hself x))
  have hs (x y : X) : d x y = d y x := by
    have hswap (k : ℕ) (a b : X) (hw : Within F k a b) : Within F k b a := by
      obtain ⟨l, hl, i, U, hU, ha, hb⟩ := hw
      exact ⟨l, hl, i, U, hU, hb, ha⟩
    exact le_antisymm (level_le F h (hswap _ _ _ (level_spec F h y x)))
      (level_le F h (hswap _ _ _ (level_spec F h x y)))
  refine ⟨d, hz, hs, ?_, ?_⟩
  · intro x y z
    by_cases hxy : d x y = 0
    · have he := (hz x y).mp hxy
      subst y
      simp [hxy]
    · by_cases hyz : d y z = 0
      · have he := (hz y z).mp hyz
        subst z
        simp [hyz]
      · let k := max (d x y) (d y z)
        have h1 : Within F k x y := within_mono F (le_max_left _ _) (level_spec F h x y)
        have h2 : Within F k y z := within_mono F (le_max_right _ _) (level_spec F h y z)
        have hle : d x z ≤ k+1 := level_le F h (hstep k x y z h1 h2)
        have hk : k+1 ≤ d x y+d y z := by
          dsimp [k]
          omega
        exact hle.trans hk
  · intro x y
    have hw : ∀ i : Fin (n+2), ∃ l ≤ d x (y i), ∃ c U,
        U ∈ F l c ∧ x ∈ U ∧ y i ∈ U := fun i => level_spec F h x (y i)
    choose l hl c U hU hx hy using hw
    have hpair : ∃ i j : Fin (n+2), i ≠ j ∧ c i = c j := by
      by_contra hn
      have hinj : Function.Injective c := by
        intro i j hij
        by_contra hne
        exact hn ⟨i, j, hne, hij⟩
      have hc := Fintype.card_le_of_injective c hinj
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨i, j, hij, hc⟩ := hpair
    by_cases hle : l i ≤ l j
    · have hsub : U i ⊆ U j :=
        hnest (l i) (l j) (c j) (U i) (U j) hle
          (hc ▸ hU i) (hU j) ⟨x, hx i, hx j⟩
      refine ⟨j, i, hij.symm, level_le F h ?_⟩
      exact ⟨l j, hl j, c j, U j, hU j, hy j, hsub (hy i)⟩
    · have hsub : U j ⊆ U i :=
        hnest (l j) (l i) (c i) (U j) (U i) (le_of_not_ge hle)
          (hc.symm ▸ hU j) (hU i) ⟨x, hx j, hx i⟩
      refine ⟨i, j, hij, level_le F h ?_⟩
      exact ⟨l i, hl i, c i, U i, hU i, hy i, hsub (hy j)⟩

end Distance
#print axioms absorb_laminar
#print axioms absorb_metric
#print axioms hierarchical_nagata
end NagataCertificates


namespace NagataCertificates
open P1004
section CoverSteps
variable {X : Type u} [MetricSpace X] {I : Type u}

def thicken (r : ℝ) (U : Set X) : Set X :=
  {x | ∃ y ∈ U, dist x y < r}

/-- Turn separated colored covers into covers with a controlled
pair Lebesgue radius, without increasing the number of colors. -/
theorem thicken_cover (F : I → Set (Set X)) (r D : ℝ)
    (hr : 0 < r)
    (hb : ∀ i U, U ∈ F i → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hs : ∀ i, SeparatedFamily (3*r) (F i))
    (hc : ∀ x : X, ∃ i U, U ∈ F i ∧ x ∈ U) :
    ∃ G : I → Set (Set X),
      (∀ i U, U ∈ G i → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D+2*r) ∧
      (∀ i, SeparatedFamily r (G i)) ∧
      (∀ x y : X, dist x y < r → ∃ i U, U ∈ G i ∧ x ∈ U ∧ y ∈ U) := by
  let G : I → Set (Set X) := fun i => thicken r '' F i
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i U hU x hx y hy
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb', hyb⟩ := hy
    have ht := dist_triangle x a y
    have ht' := dist_triangle a b y
    rw [dist_comm b y] at ht'
    have hd := hb i V hV a ha b hb'
    linarith
  · intro i U hU V hV hne x hx y hy
    obtain ⟨A, hA, rfl⟩ := hU
    obtain ⟨B, hB, rfl⟩ := hV
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb', hyb⟩ := hy
    have hAB : A ≠ B := fun h => hne (congrArg (thicken r) h)
    have hsep := hs i A hA B hB hAB a ha b hb'
    have ht := dist_triangle a x b
    have ht' := dist_triangle x y b
    rw [dist_comm a x] at ht
    linarith
  · intro x y hxy
    obtain ⟨i, U, hU, hx⟩ := hc x
    exact ⟨i, thicken r U, ⟨U, hU, rfl⟩, ⟨x, hx, by simpa using hr⟩,
      ⟨x, hx, by simpa only [dist_comm y x] using hxy⟩⟩

/-- A legal extension of the hierarchy: absorb all earlier certificates of
each color, preserve separation and cover radius, and ensure old-to-new
nesting. This is the local induction step of the Nagata construction. -/
theorem hierarchy_step (E G : I → Set (Set X)) (r D R : ℝ)
    (hD : 0 ≤ D)
    (hE : ∀ i, Laminar (E i))
    (hb : ∀ i U, U ∈ E i → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hs : ∀ i, SeparatedFamily (r+2*D) (G i))
    (hG : ∀ i, BoundedFamily (G i))
    (hc : ∀ x y : X, dist x y < R → ∃ i U, U ∈ G i ∧ x ∈ U ∧ y ∈ U) :
    ∃ H : I → Set (Set X),
      (∀ i, BoundedFamily (H i)) ∧ (∀ i, SeparatedFamily r (H i)) ∧
      (∀ i U, U ∈ E i → ∀ V ∈ H i, Meets U V → U ⊆ V) ∧
      (∀ x y : X, dist x y < R → ∃ i U, U ∈ H i ∧ x ∈ U ∧ y ∈ U) := by
  let H : I → Set (Set X) := fun i => absorb (E i) '' G i
  have hmetric (i : I) := absorb_metric (E i) (G i) D r hD (hb i) (hs i) (hG i)
  refine ⟨H, fun i => (hmetric i).1, fun i => (hmetric i).2, ?_, ?_⟩
  · intro i U hU V hV hmeet
    obtain ⟨W, _, rfl⟩ := hV
    exact absorb_laminar (E i) (hE i) W U hU hmeet
  · intro x y hxy
    obtain ⟨i, U, hU, hx, hy⟩ := hc x y hxy
    exact ⟨i, absorb (E i) U, ⟨U, hU, rfl⟩,
      absorb_contains (E i) U hx, absorb_contains (E i) U hy⟩

end CoverSteps
#print axioms thicken_cover
#print axioms hierarchy_step
end NagataCertificates
