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
      d = levelDistance F h ∧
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
  refine ⟨d, rfl, hz, hs, ?_, ?_⟩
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
variable {X : Type u} [MetricSpace X] {I : Type*}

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


namespace NagataCertificates
open P1004
section HierarchyConstruction
variable {X : Type u} [MetricSpace X] {n : ℕ}

/-- Standard finite-color covering formulation of asdim <= n.
A common bound is harmless because the number of colors is finite. -/
def ColoredCovers (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (F : Fin (n+1) → Set (Set X)) (D : ℝ),
    0 ≤ D ∧
    (∀ i U, U ∈ F i → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
    (∀ i, SeparatedFamily r (F i)) ∧
    (∀ x : X, ∃ i U, U ∈ F i ∧ x ∈ U)

structure HierarchyState (X : Type u) [MetricSpace X] (n : ℕ) where
  old : Fin (n+1) → Set (Set X)
  last : Fin (n+1) → Set (Set X)
  mesh : ℝ
  nonneg : 0 ≤ mesh
  bounded : ∀ i U, U ∈ old i → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ mesh
  laminar : ∀ i, Laminar (old i)
  lastSub : ∀ i, last i ⊆ old i

def initialHierarchy (X : Type u) [MetricSpace X] (n : ℕ) : HierarchyState X n where
  old := fun _ => Set.range (fun x : X => ({x} : Set X))
  last := fun _ => Set.range (fun x : X => ({x} : Set X))
  mesh := 0
  nonneg := le_rfl
  bounded := by
    rintro i U ⟨z, rfl⟩ x hx y hy
    have he : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    rw [he, dist_self]
  laminar := by
    rintro i U ⟨x, rfl⟩ V ⟨y, rfl⟩ ⟨z, hz, hz'⟩
    have he : x = y := (Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hz')
    exact Or.inl (fun w hw => Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hw).trans he))
  lastSub := fun _ => fun _ h => h

/-- Legal next stage with a pair radius exceeding twice all earlier meshes.
The accumulated family retains laminarity in each color. -/
theorem grow_hierarchy (hc : ColoredCovers X n) (S : HierarchyState X n) (k : ℕ) :
    ∃ T : HierarchyState X n,
      S.mesh ≤ T.mesh ∧
      (∀ i, S.old i ⊆ T.old i) ∧
      (∀ i U, U ∈ S.old i → ∀ V ∈ T.last i, Meets U V → U ⊆ V) ∧
      (∀ i U, U ∈ T.last i → ∀ V ∈ T.last i, Meets U V → U = V) ∧
      (∀ x y : X, dist x y < 2*S.mesh+(k : ℝ)+2 →
        ∃ i U, U ∈ T.last i ∧ x ∈ U ∧ y ∈ U) := by
  classical
  let R : ℝ := 2*S.mesh+(k : ℝ)+2
  have hR : 0 < R := by dsimp [R]; have := S.nonneg; positivity
  obtain ⟨F, D, hD, hb, hs, hcov⟩ := hc (3*R) (by positivity)
  obtain ⟨G, hGb, hGs, hGc⟩ := thicken_cover (X := X) (I := Fin (n+1)) F R D hR hb hs hcov
  let H : Fin (n+1) → Set (Set X) := fun i => absorb (S.old i) '' G i
  have hsep (i : Fin (n+1)) : SeparatedFamily 1 (H i) := by
    have h : SeparatedFamily (1+2*S.mesh) (G i) := by
      intro U hU V hV hn x hx y hy
      have hle : 1+2*S.mesh ≤ R := by
        dsimp [R]
        have hkn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      exact hle.trans (hGs i U hU V hV hn x hx y hy)
    exact (absorb_metric (S.old i) (G i) S.mesh 1 S.nonneg (S.bounded i) h
      ⟨D+2*R, hGb i⟩).2
  have hbound (i : Fin (n+1)) (U : Set X) (hU : U ∈ H i) :
      ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*S.mesh+D+2*R := by
    obtain ⟨V, hV, rfl⟩ := hU
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := absorb_close (S.old i) S.mesh S.nonneg (S.bounded i) V hx
    obtain ⟨b, hb', hyb⟩ := absorb_close (S.old i) S.mesh S.nonneg (S.bounded i) V hy
    have h1 := dist_triangle x a y
    have h2 := dist_triangle a b y
    rw [dist_comm b y] at h2
    have h3 := hGb i V hV a ha b hb'
    linarith
  have hnest (i : Fin (n+1)) (U : Set X) (hU : U ∈ S.old i) (V : Set X)
      (hV : V ∈ H i) (hm : Meets U V) : U ⊆ V := by
    obtain ⟨W, _, rfl⟩ := hV
    exact absorb_laminar (S.old i) (S.laminar i) W U hU hm
  have heq (i : Fin (n+1)) (U : Set X) (hU : U ∈ H i) (V : Set X)
      (hV : V ∈ H i) (hm : Meets U V) : U = V := by
    by_contra hn
    obtain ⟨x, hx, hy⟩ := hm
    have h := hsep i U hU V hV hn x hx x hy
    rw [dist_self] at h
    norm_num at h
  let M : ℝ := 2*S.mesh+D+2*R
  have hM : S.mesh ≤ M := by dsimp [M]; have := S.nonneg; linarith
  let T : HierarchyState X n := {
    old := fun i => S.old i ∪ H i
    last := H
    mesh := M
    nonneg := S.nonneg.trans hM
    bounded := by
      intro i U hU x hx y hy
      rcases hU with hU | hU
      · exact (S.bounded i U hU x hx y hy).trans hM
      · exact hbound i U hU x hx y hy
    laminar := by
      intro i U hU V hV hm
      rcases hU with hU | hU
      · rcases hV with hV | hV
        · exact S.laminar i U hU V hV hm
        · exact Or.inl (hnest i U hU V hV hm)
      · rcases hV with hV | hV
        · obtain ⟨x, hx, hy⟩ := hm
          exact Or.inr (hnest i V hV U hU ⟨x, hy, hx⟩)
        · have h := heq i U hU V hV hm
          subst V
          exact Or.inl (fun _ h => h)
    lastSub := fun _ _ h => Or.inr h
  }
  refine ⟨T, hM, fun _ _ h => Or.inl h, hnest, heq, ?_⟩
  intro x y hxy
  obtain ⟨i, U, hU, hx, hy⟩ := hGc x y hxy
  exact ⟨i, absorb (S.old i) U, ⟨U, hU, rfl⟩,
    absorb_contains (S.old i) U hx, absorb_contains (S.old i) U hy⟩

/-- Build the infinite hierarchy by dependent choices of legal extensions;
the mesh bounds and cofinal pair radii also control the reconstructed metric. -/
theorem colored_hierarchy (hc : ColoredCovers X n) :
    ∃ (F : ℕ → Fin (n+1) → Set (Set X)) (D : ℕ → ℝ),
      (∀ x y, ∃ k, Within F k x y) ∧
      (∀ x, Within F 0 x x) ∧
      (∀ x y, Within F 0 x y → x = y) ∧
      (∀ k x y z, Within F k x y → Within F k y z → Within F (k+1) x z) ∧
      (∀ k l i U V, k ≤ l → U ∈ F k i → V ∈ F l i → Meets U V → U ⊆ V) ∧
      (∀ k x y, Within F k x y → dist x y ≤ D k) ∧
      (∀ (k : ℕ) (x y : X), dist x y < (k : ℝ) → Within F (k+1) x y) := by
  classical
  choose next hn using fun (k : ℕ) (S : HierarchyState X n) => grow_hierarchy hc S k
  let S : ℕ → HierarchyState X n := Nat.rec (initialHierarchy X n) (fun k prev => next k prev)
  let F : ℕ → Fin (n+1) → Set (Set X) := fun k => (S k).last
  have step (k : ℕ) :
      (S k).mesh ≤ (S (k+1)).mesh ∧
      (∀ i, (S k).old i ⊆ (S (k+1)).old i) ∧
      (∀ i U, U ∈ (S k).old i → ∀ V ∈ F (k+1) i, Meets U V → U ⊆ V) ∧
      (∀ i U, U ∈ F (k+1) i → ∀ V ∈ F (k+1) i, Meets U V → U = V) ∧
      (∀ x y : X, dist x y < 2*(S k).mesh+(k : ℝ)+2 →
        ∃ i U, U ∈ F (k+1) i ∧ x ∈ U ∧ y ∈ U) := hn k (S k)
  have hm (i : Fin (n+1)) : Monotone (fun k => (S k).old i) :=
    monotone_nat_of_le_succ (fun k => (step k).2.1 i)
  have hb (k : ℕ) (x y : X) (h : Within F k x y) : dist x y ≤ (S k).mesh := by
    obtain ⟨l, hl, i, U, hU, hx, hy⟩ := h
    exact (S k).bounded i U (hm i hl ((S l).lastSub i hU)) x hx y hy
  have hco (k : ℕ) (x y : X) (h : dist x y < (k : ℝ)) : Within F (k+1) x y := by
    have h' : dist x y < 2*(S k).mesh+(k : ℝ)+2 := by have := (S k).nonneg; linarith
    obtain ⟨i, U, hU, hx, hy⟩ := (step k).2.2.2.2 x y h'
    exact ⟨k+1, le_rfl, i, U, hU, hx, hy⟩
  refine ⟨F, fun k => (S k).mesh, ?_, ?_, ?_, ?_, ?_, hb, hco⟩
  · intro x y
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x y)
    exact ⟨k+1, hco k x y hk⟩
  · intro x
    exact ⟨0, le_rfl, ⟨0, Nat.zero_lt_succ n⟩, {x}, ⟨x, rfl⟩, by simp, by simp⟩
  · intro x y hw
    have h := hb 0 x y hw
    change dist x y ≤ 0 at h
    exact dist_le_zero.mp h
  · intro k x y z hxy hyz
    have h : dist x z < 2*(S k).mesh+(k : ℝ)+2 := by
      have h1 := hb k x y hxy
      have h2 := hb k y z hyz
      have h3 := dist_triangle x y z
      have h4 : (0 : ℝ) ≤ k := by positivity
      linarith
    obtain ⟨i, U, hU, hx, hz⟩ := (step k).2.2.2.2 x z h
    exact ⟨k+1, le_rfl, i, U, hU, hx, hz⟩
  · intro k l i U V hkl hU hV hmeet
    by_cases he : k = l
    · subst l
      cases k with
      | zero =>
        obtain ⟨a, rfl⟩ := hU
        obtain ⟨b, rfl⟩ := hV
        obtain ⟨x, hx, hy⟩ := hmeet
        have h : a = b := (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)
        exact fun w hw => Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hw).trans h)
      | succ k =>
        have h := (step k).2.2.2.1 i U hU V hV hmeet
        subst V
        exact fun _ h => h
    · cases l with
      | zero => omega
      | succ l =>
        have hkl' : k ≤ l := by omega
        exact (step l).2.2.1 i U (hm i hkl' ((S k).lastSub i hU)) V hV hmeet

end HierarchyConstruction
#print axioms grow_hierarchy
#print axioms colored_hierarchy
end NagataCertificates


namespace NagataCertificates
section CoarseMetric
variable {X : Type u} [MetricSpace X] {n : ℕ}

/-- Complete numerical metric reconstruction from finite colored covers.
Both directions of uniform coarse control are part of the conclusion. -/
theorem colored_nagata_metric (hc : ColoredCovers X n) :
    ∃ d : X → X → ℕ,
      (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x (y : Fin (n+2) → X), ∃ i j, i ≠ j ∧ d (y i) (y j) ≤ d x (y i)) ∧
      (∀ R : ℝ, ∃ k : ℕ, ∀ x y, dist x y ≤ R → d x y ≤ k) ∧
      (∀ k : ℕ, ∃ D : ℝ, ∀ x y, d x y ≤ k → dist x y ≤ D) := by
  obtain ⟨F, D, h, hself, hzero, hstep, hnest, hb, hco⟩ := colored_hierarchy hc
  obtain ⟨d, hd, hz, hs, ht, hn⟩ := hierarchical_nagata F h hself hzero hstep hnest
  refine ⟨d, hz, hs, ht, hn, ?_, ?_⟩
  · intro R
    obtain ⟨k, hk⟩ := exists_nat_gt R
    refine ⟨k+1, ?_⟩
    intro x y hxy
    rw [hd]
    exact level_le F h (hco k x y (hxy.trans_lt hk))
  · intro k
    refine ⟨D k, ?_⟩
    intro x y hxy
    rw [hd] at hxy
    exact hb k x y (within_mono F hxy (level_spec F h x y))

/-- The integer metric has finite balls if the original metric has finite
bounded balls, as happens for a separated net of a proper metric space. -/
theorem finite_ball_transfer (d : X → X → ℕ)
    (h : ∀ k : ℕ, ∃ D : ℝ, ∀ x y, d x y ≤ k → dist x y ≤ D)
    (hf : ∀ (x : X) (R : ℝ), {y : X | dist x y ≤ R}.Finite) :
    ∀ (x : X) (k : ℕ), {y : X | d x y ≤ k}.Finite := by
  intro x k
  obtain ⟨D, hD⟩ := h k
  exact (hf x D).subset (fun y hy => hD x y hy)

end CoarseMetric
#print axioms colored_nagata_metric
#print axioms finite_ball_transfer
end NagataCertificates


namespace NagataCertificates
open P1004
section ProperNet
variable {X : Type u} [MetricSpace X]

def NetSeparated (Z : Set X) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 1 ≤ dist x y

theorem exists_separated_net :
    ∃ Z : Set X, NetSeparated Z ∧ ∀ x : X, ∃ z : Z, dist x z.val < 1 := by
  classical
  let S : Set (Set X) := {Z | NetSeparated Z}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc h
    refine ⟨⋃₀ c, ?_, fun s hs x hx => Set.mem_sUnion.mpr ⟨s, hs, hx⟩⟩
    intro x hx y hy hne
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hy
    rcases h.total hA hB with hab | hba
    · exact hc hB x (hab hxA) y hyB hne
    · exact hc hA x hxA y (hba hyB) hne
  obtain ⟨Z, hZ⟩ := zorn_subset S hchain
  refine ⟨Z, hZ.prop, ?_⟩
  intro x
  by_contra hn
  have hfar : ∀ y ∈ Z, 1 ≤ dist x y := by
    intro y hy
    exact le_of_not_gt (fun h => hn ⟨⟨y,hy⟩,h⟩)
  have hnew : insert x Z ∈ S := by
    intro a ha b hb hne
    rcases Set.mem_insert_iff.mp ha with hax | ha
    · subst a
      rcases Set.mem_insert_iff.mp hb with hbx | hb
      · exact (hne hbx.symm).elim
      · exact hfar b hb
    · rcases Set.mem_insert_iff.mp hb with hbx | hb
      · subst b
        rw [dist_comm]
        exact hfar a ha
      · exact hZ.prop a ha b hb hne
  have he : Z = insert x Z := hZ.eq_of_subset hnew (Set.subset_insert x Z)
  have hx : x ∈ Z := he.symm ▸ Set.mem_insert x Z
  exact hn ⟨⟨x,hx⟩, by simp⟩

theorem separated_balls_finite [ProperSpace X] (Z : Set X) (hZ : NetSeparated Z)
    (z : Z) (R : ℝ) : {y : Z | dist z y ≤ R}.Finite := by
  classical
  let K := Metric.closedBall z.val R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcov : K ⊆ ⋃ x : X, Metric.ball x (1/3 : ℝ) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨x, by simp [Metric.mem_ball]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : X => Metric.ball x (1/3 : ℝ)) (fun _ => Metric.isOpen_ball) hcov
  let A := {y : Z | dist z y ≤ R}
  have hchoose (y : A) : ∃ q ∈ t, dist y.val.val q < (1/3 : ℝ) := by
    have hy : y.val.val ∈ K := by
      change dist y.val.val z.val ≤ R
      rw [dist_comm]
      exact y.property
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ht hy)
    obtain ⟨hqt, hyq⟩ := Set.mem_iUnion.mp hq
    exact ⟨q,hqt,hyq⟩
  choose p hp hp' using hchoose
  let j : A → {q // q ∈ t} := fun y => ⟨p y, hp y⟩
  have hj : Function.Injective j := by
    intro a b hab
    have he : p a = p b := congrArg Subtype.val hab
    have ha := hp' a
    have hb := hp' b
    have hdist := dist_triangle a.val.val (p a) b.val.val
    rw [he, dist_comm (p b) b.val.val] at hdist
    rw [he] at ha
    have hab' : a.val.val = b.val.val := by
      by_contra hn
      have hsep := hZ _ a.val.property _ b.val.property hn
      linarith
    exact Subtype.ext (Subtype.ext hab')
  letI : Finite A := Finite.of_injective j hj
  exact Set.toFinite _

theorem colored_restrict (Z : Set X) {n : ℕ} (h : ColoredCovers X n) :
    ColoredCovers Z n := by
  intro r hr
  obtain ⟨F,D,hD,hb,hs,hc⟩ := h r hr
  let G : Fin (n+1) → Set (Set Z) := fun i =>
    {V | ∃ U ∈ F i, V = Subtype.val ⁻¹' U}
  refine ⟨G,D,hD,?_,?_,?_⟩
  · intro i U hU x hx y hy
    obtain ⟨V,hV,rfl⟩ := hU
    exact hb i V hV x.val hx y.val hy
  · intro i U hU V hV hne x hx y hy
    obtain ⟨A,hA,rfl⟩ := hU
    obtain ⟨B,hB,rfl⟩ := hV
    exact hs i A hA B hB (fun he => hne (congrArg (fun W : Set X => Subtype.val ⁻¹' W) he))
      x.val hx y.val hy
  · intro x
    obtain ⟨i,U,hU,hx⟩ := hc x.val
    exact ⟨i,Subtype.val ⁻¹' U,⟨U,hU,rfl⟩,hx⟩

/-- Full proper-target statement, expressed with explicit metric structure
and a coarse inverse given by choosing a nearby point of a separated net. -/
theorem proper_nagata_target [ProperSpace X] {n : ℕ} (h : ColoredCovers X n) :
    ∃ (Z : Set X) (m : MetricSpace Z) (f : X → Z),
      @ProperSpace Z m.toPseudoMetricSpace ∧
      (∀ x : Z, ∀ y : Fin (n+2) → Z, ∃ i j, i ≠ j ∧
        m.toDist.dist (y i) (y j) ≤ m.toDist.dist x (y i)) ∧
      (∀ R : ℝ, ∃ C : ℝ, ∀ x y : X, dist x y ≤ R → m.toDist.dist (f x) (f y) ≤ C) ∧
      (∀ R : ℝ, ∃ C : ℝ, ∀ x y : Z, m.toDist.dist x y ≤ R → dist x.val y.val ≤ C) ∧
      (∀ x : X, dist x (f x).val < 1) ∧ (∀ z : Z, f z.val = z) := by
  classical
  obtain ⟨Z,hZ,hnear⟩ := exists_separated_net (X := X)
  have hnear' : ∀ x : X, ∃ z : Z, dist x z.val < 1 ∧
      ∀ hx : x ∈ Z, z = ⟨x,hx⟩ := by
    intro x
    by_cases hx : x ∈ Z
    · exact ⟨⟨x,hx⟩,by simp,fun _ => rfl⟩
    · obtain ⟨z,hz⟩ := hnear x
      exact ⟨z,hz,fun h => (hx h).elim⟩
  choose f hf using hnear'
  obtain ⟨d,hzero,hsym,htri,hnag,hforward,hback⟩ :=
    colored_nagata_metric (colored_restrict Z h)
  have hfinite := finite_ball_transfer d hback (separated_balls_finite Z hZ)
  let m : MetricSpace Z := {
    dist := fun x y => (d x y : ℝ)
    dist_self := fun x => by rw [(hzero x x).mpr rfl]; norm_num
    dist_comm := fun x y => by rw [hsym x y]
    dist_triangle := fun x y z => by exact_mod_cast htri x y z
    eq_of_dist_eq_zero := fun {x y} hxy => (hzero x y).mp (by exact_mod_cast hxy)
  }
  refine ⟨Z,m,f,?_,?_,?_,?_,fun x => (hf x).1,fun z => (hf z.val).2 z.property⟩
  · refine @ProperSpace.mk Z m.toPseudoMetricSpace ?_
    intro x R
    obtain ⟨k,hk⟩ := exists_nat_gt R
    have hball : (@Metric.closedBall Z m.toPseudoMetricSpace x R).Finite := by
      apply (hfinite x k).subset
      intro y hy
      change (d y x : ℝ) ≤ R at hy
      rw [hsym y x] at hy
      exact_mod_cast (hy.trans hk.le)
    exact @Set.Finite.isCompact Z m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ hball
  · intro x y
    obtain ⟨i,j,hij,hij'⟩ := hnag x y
    refine ⟨i,j,hij,?_⟩
    change (d (y i) (y j) : ℝ) ≤ (d x (y i) : ℝ)
    exact_mod_cast hij'
  · intro R
    obtain ⟨k,hk⟩ := hforward (R+2)
    refine ⟨(k : ℝ), ?_⟩
    intro x y hxy
    have h1 := dist_triangle (f x).val x (f y).val
    have h2 := dist_triangle x y (f y).val
    rw [dist_comm (f x).val x] at h1
    have h3 := (hf x).1
    have h4 := (hf y).1
    have hle : dist (f x).val (f y).val ≤ R+2 := by linarith
    change (d (f x) (f y) : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk (f x) (f y) hle
  · intro R
    obtain ⟨k,hk⟩ := exists_nat_gt R
    obtain ⟨D,hD⟩ := hback k
    refine ⟨D,?_⟩
    intro x y hxy
    change (d x y : ℝ) ≤ R at hxy
    exact hD x y (by exact_mod_cast (hxy.trans hk.le))

end ProperNet
#print axioms exists_separated_net
#print axioms separated_balls_finite
#print axioms proper_nagata_target
end NagataCertificates


namespace NagataCertificates
open P1004
section LinearCharacterization
variable {X : Type u} [MetricSpace X] {n : ℕ}

theorem grow_linear_hierarchy (hc : ColoredCovers X n) (S : HierarchyState X n) (k : ℕ) :
    ∃ T : HierarchyState X n,
      S.mesh ≤ T.mesh ∧
      (∀ i, S.old i ⊆ T.old i) ∧
      (∀ i U, U ∈ S.old i → ∀ V ∈ T.last i, Meets U V → U ⊆ V) ∧
      (∀ i U, U ∈ T.last i → ∀ V ∈ T.last i, Meets U V → U = V) ∧
      (∀ x y : X, dist x y < 2*S.mesh+(k : ℝ)+2 →
        ∃ i U, U ∈ T.last i ∧ x ∈ U ∧ y ∈ U) ∧
      (∀ i, SeparatedFamily (S.mesh+1) (T.last i)) := by
  classical
  let R : ℝ := 3*S.mesh+(k : ℝ)+2
  have hR : 0 < R := by dsimp [R]; have := S.nonneg; positivity
  obtain ⟨F, D, hD, hb, hs, hcov⟩ := hc (3*R) (by positivity)
  obtain ⟨G, hGb, hGs, hGc⟩ := thicken_cover (X := X) (I := Fin (n+1)) F R D hR hb hs hcov
  let H : Fin (n+1) → Set (Set X) := fun i => absorb (S.old i) '' G i
  have hsep (i : Fin (n+1)) : SeparatedFamily (S.mesh+1) (H i) := by
    have h : SeparatedFamily (S.mesh+1+2*S.mesh) (G i) := by
      intro U hU V hV hn x hx y hy
      have hle : S.mesh+1+2*S.mesh ≤ R := by
        dsimp [R]
        have hkn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      exact hle.trans (hGs i U hU V hV hn x hx y hy)
    exact (absorb_metric (S.old i) (G i) S.mesh (S.mesh+1) S.nonneg (S.bounded i) h
      ⟨D+2*R, hGb i⟩).2
  have hbound (i : Fin (n+1)) (U : Set X) (hU : U ∈ H i) :
      ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*S.mesh+D+2*R := by
    obtain ⟨V, hV, rfl⟩ := hU
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := absorb_close (S.old i) S.mesh S.nonneg (S.bounded i) V hx
    obtain ⟨b, hb', hyb⟩ := absorb_close (S.old i) S.mesh S.nonneg (S.bounded i) V hy
    have h1 := dist_triangle x a y
    have h2 := dist_triangle a b y
    rw [dist_comm b y] at h2
    have h3 := hGb i V hV a ha b hb'
    linarith
  have hnest (i : Fin (n+1)) (U : Set X) (hU : U ∈ S.old i) (V : Set X)
      (hV : V ∈ H i) (hm : Meets U V) : U ⊆ V := by
    obtain ⟨W, _, rfl⟩ := hV
    exact absorb_laminar (S.old i) (S.laminar i) W U hU hm
  have heq (i : Fin (n+1)) (U : Set X) (hU : U ∈ H i) (V : Set X)
      (hV : V ∈ H i) (hm : Meets U V) : U = V := by
    by_contra hn
    obtain ⟨x, hx, hy⟩ := hm
    have h := hsep i U hU V hV hn x hx x hy
    rw [dist_self] at h
    linarith [S.nonneg]
  let M : ℝ := 2*S.mesh+D+2*R
  have hM : S.mesh ≤ M := by dsimp [M]; have := S.nonneg; linarith
  let T : HierarchyState X n := {
    old := fun i => S.old i ∪ H i
    last := H
    mesh := M
    nonneg := S.nonneg.trans hM
    bounded := by
      intro i U hU x hx y hy
      rcases hU with hU | hU
      · exact (S.bounded i U hU x hx y hy).trans hM
      · exact hbound i U hU x hx y hy
    laminar := by
      intro i U hU V hV hm
      rcases hU with hU | hU
      · rcases hV with hV | hV
        · exact S.laminar i U hU V hV hm
        · exact Or.inl (hnest i U hU V hV hm)
      · rcases hV with hV | hV
        · obtain ⟨x, hx, hy⟩ := hm
          exact Or.inr (hnest i V hV U hU ⟨x, hy, hx⟩)
        · have h := heq i U hU V hV hm
          subst V
          exact Or.inl (fun _ h => h)
    lastSub := fun _ _ h => Or.inr h
  }
  refine ⟨T, hM, fun _ _ h => Or.inl h, hnest, heq, ?_, hsep⟩
  intro x y hxy
  obtain ⟨i, U, hU, hx, hy⟩ := hGc x y (hxy.trans_le (by dsimp [R]; linarith [S.nonneg]))
  exact ⟨i, absorb (S.old i) U, ⟨U, hU, rfl⟩,
    absorb_contains (S.old i) U hx, absorb_contains (S.old i) U hy⟩

/-- Build the infinite hierarchy by dependent choices of legal extensions;
the mesh bounds and cofinal pair radii also control the reconstructed metric. -/
theorem linear_hierarchy (hc : ColoredCovers X n) :
    ∃ (F : ℕ → Fin (n+1) → Set (Set X)) (D : ℕ → ℝ),
      (∀ x y, ∃ k, Within F k x y) ∧
      (∀ x, Within F 0 x x) ∧
      (∀ x y, Within F 0 x y → x = y) ∧
      (∀ k x y z, Within F k x y → Within F k y z → Within F (k+1) x z) ∧
      (∀ k l i U V, k ≤ l → U ∈ F k i → V ∈ F l i → Meets U V → U ⊆ V) ∧
      (∀ k x y, Within F k x y → dist x y ≤ D k) ∧
      (∀ (k : ℕ) (x y : X), dist x y < (k : ℝ) → Within F (k+1) x y) ∧
      (∀ k i, SeparatedFamily (D k+1) (F (k+1) i)) ∧
      (∀ k x, ∃ i U, U ∈ F (k+1) i ∧ x ∈ U) := by
  classical
  choose next hn using fun (k : ℕ) (S : HierarchyState X n) => grow_linear_hierarchy hc S k
  let S : ℕ → HierarchyState X n := Nat.rec (initialHierarchy X n) (fun k prev => next k prev)
  let F : ℕ → Fin (n+1) → Set (Set X) := fun k => (S k).last
  have step (k : ℕ) :
      (S k).mesh ≤ (S (k+1)).mesh ∧
      (∀ i, (S k).old i ⊆ (S (k+1)).old i) ∧
      (∀ i U, U ∈ (S k).old i → ∀ V ∈ F (k+1) i, Meets U V → U ⊆ V) ∧
      (∀ i U, U ∈ F (k+1) i → ∀ V ∈ F (k+1) i, Meets U V → U = V) ∧
      (∀ x y : X, dist x y < 2*(S k).mesh+(k : ℝ)+2 →
        ∃ i U, U ∈ F (k+1) i ∧ x ∈ U ∧ y ∈ U) ∧
      (∀ i, SeparatedFamily ((S k).mesh+1) (F (k+1) i)) := hn k (S k)
  have hm (i : Fin (n+1)) : Monotone (fun k => (S k).old i) :=
    monotone_nat_of_le_succ (fun k => (step k).2.1 i)
  have hb (k : ℕ) (x y : X) (h : Within F k x y) : dist x y ≤ (S k).mesh := by
    obtain ⟨l, hl, i, U, hU, hx, hy⟩ := h
    exact (S k).bounded i U (hm i hl ((S l).lastSub i hU)) x hx y hy
  have hco (k : ℕ) (x y : X) (h : dist x y < (k : ℝ)) : Within F (k+1) x y := by
    have h' : dist x y < 2*(S k).mesh+(k : ℝ)+2 := by have := (S k).nonneg; linarith
    obtain ⟨i, U, hU, hx, hy⟩ := (step k).2.2.2.2.1 x y h'
    exact ⟨k+1, le_rfl, i, U, hU, hx, hy⟩
  refine ⟨F, fun k => (S k).mesh, ?_, ?_, ?_, ?_, ?_, hb, hco, (fun k i => (step k).2.2.2.2.2 i), ?_⟩
  · intro x y
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x y)
    exact ⟨k+1, hco k x y hk⟩
  · intro x
    exact ⟨0, le_rfl, ⟨0, Nat.zero_lt_succ n⟩, {x}, ⟨x, rfl⟩, by simp, by simp⟩
  · intro x y hw
    have h := hb 0 x y hw
    change dist x y ≤ 0 at h
    exact dist_le_zero.mp h
  · intro k x y z hxy hyz
    have h : dist x z < 2*(S k).mesh+(k : ℝ)+2 := by
      have h1 := hb k x y hxy
      have h2 := hb k y z hyz
      have h3 := dist_triangle x y z
      have h4 : (0 : ℝ) ≤ k := by positivity
      linarith
    obtain ⟨i, U, hU, hx, hz⟩ := (step k).2.2.2.2.1 x z h
    exact ⟨k+1, le_rfl, i, U, hU, hx, hz⟩
  · intro k l i U V hkl hU hV hmeet
    by_cases he : k = l
    · subst l
      cases k with
      | zero =>
        obtain ⟨a, rfl⟩ := hU
        obtain ⟨b, rfl⟩ := hV
        obtain ⟨x, hx, hy⟩ := hmeet
        have h : a = b := (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)
        exact fun w hw => Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp hw).trans h)
      | succ k =>
        have h := (step k).2.2.2.1 i U hU V hV hmeet
        subst V
        exact fun _ h => h
    · cases l with
      | zero => omega
      | succ l =>
        have hkl' : k ≤ l := by omega
        exact (step l).2.2.1 i U (hm i hkl' ((S k).lastSub i hU)) V hV hmeet

  · intro k x
    have h : dist x x < 2*(S k).mesh+(k : ℝ)+2 := by
      rw [dist_self]
      have := (S k).nonneg
      positivity
    obtain ⟨i,U,hU,hx,_⟩ := (step k).2.2.2.2.1 x x h
    exact ⟨i,U,hU,hx⟩


/-- An integer metric on the same set, with both coarse controls and
n+1 colored covers at every positive integer scale k, with mesh <= k. -/
def LinearIntegerMetric (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  ∃ d : X → X → ℕ,
    (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x (y : Fin (n+2) → X), ∃ i j, i ≠ j ∧ d (y i) (y j) ≤ d x (y i)) ∧
    (∀ R : ℝ, ∃ k : ℕ, ∀ x y, dist x y ≤ R → d x y ≤ k) ∧
    (∀ k : ℕ, ∃ D : ℝ, ∀ x y, d x y ≤ k → dist x y ≤ D) ∧
    (∀ k : ℕ, 0 < k → ∃ F : Fin (n+1) → Set (Set X),
      (∀ i U, U ∈ F i → ∀ x ∈ U, ∀ y ∈ U, d x y ≤ k) ∧
      (∀ i U, U ∈ F i → ∀ V, V ∈ F i → U ≠ V →
        ∀ x ∈ U, ∀ y ∈ V, k ≤ d x y) ∧
      (∀ x : X, ∃ i U, U ∈ F i ∧ x ∈ U))

theorem linear_integer_metric_of_colored (hc : ColoredCovers X n) :
    LinearIntegerMetric X n := by
  obtain ⟨F,D,h,hself,hzero,hstep,hnest,hb,hco,hsep,hcov⟩ := linear_hierarchy hc
  obtain ⟨d,hd,hz,hs,ht,hn⟩ := hierarchical_nagata F h hself hzero hstep hnest
  refine ⟨d,hz,hs,ht,hn,?_,?_,?_⟩
  · intro R
    obtain ⟨k,hk⟩ := exists_nat_gt R
    refine ⟨k+1,?_⟩
    intro x y hxy
    rw [hd]
    exact level_le F h (hco k x y (hxy.trans_lt hk))
  · intro k
    refine ⟨D k,?_⟩
    intro x y hxy
    rw [hd] at hxy
    exact hb k x y (within_mono F hxy (level_spec F h x y))
  · intro k hk
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨F (k+1),?_,?_,hcov k⟩
      · intro i U hU x hx y hy
        rw [hd]
        exact level_le F h ⟨k+1,le_rfl,i,U,hU,hx,hy⟩
      · intro i U hU V hV hne x hx y hy
        by_contra hlt
        have hle : d x y ≤ k := by omega
        rw [hd] at hle
        have hdist := hb k x y (within_mono F hle (level_spec F h x y))
        have hfar := hsep k i U hU V hV hne x hx y hy
        linarith

theorem colored_of_linear_integer_metric (h : LinearIntegerMetric X n) :
    ColoredCovers X n := by
  obtain ⟨d,_,_,_,_,hf,hb,hcover⟩ := h
  intro r hr
  obtain ⟨k,hk⟩ := hf r
  obtain ⟨D,hD⟩ := hb (k+1)
  obtain ⟨F,hmesh,hsep,hcov⟩ := hcover (k+1) (Nat.zero_lt_succ k)
  refine ⟨F,max D 0,le_max_right _ _,?_,?_,hcov⟩
  · intro i U hU x hx y hy
    exact (hD x y (hmesh i U hU x hx y hy)).trans (le_max_left _ _)
  · intro i U hU V hV hne x hx y hy
    by_contra hlt
    have hxy := hk x y (lt_of_not_ge hlt).le
    have hfar := hsep i U hU V hV hne x hx y hy
    omega

theorem P1007_metric_characterization :
    ColoredCovers X n ↔ LinearIntegerMetric X n :=
  ⟨linear_integer_metric_of_colored,colored_of_linear_integer_metric⟩

end LinearCharacterization
#print axioms grow_linear_hierarchy
#print axioms linear_hierarchy
#print axioms P1007_metric_characterization
end NagataCertificates
