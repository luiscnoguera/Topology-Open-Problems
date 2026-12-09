import P1004

/-! Coarse embedding monotonicity of the complete Radul ordinal bound.
The scale inflation is chosen before the obstruction extension. -/
namespace CoarseRank
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

def Controlled (f : X → Y) : Prop :=
  (∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ C) ∧
  (∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ R → dist x y ≤ C)

theorem good_preimage (f : X → Y) (hf : Controlled f)
    (c : ℕ → ℕ) (hc : ∀ r : ℕ, ∀ x y, dist x y < (r : ℝ) →
      dist (f x) (f y) < (c r : ℝ)) (s : Finset ℕ)
    (hg : Good Y (s.image c)) : Good X s := by
  obtain ⟨F, hb, hs, hcov⟩ := hg
  let G : ℕ → Set (Set X) := fun r => {V | ∃ U ∈ F (c r), V = f ⁻¹' U}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨D, hD⟩ := hb (c r) (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    obtain ⟨C, hC⟩ := hf.2 D
    refine ⟨C, ?_⟩
    intro V hV x hx y hy
    obtain ⟨U,hU,rfl⟩ := hV
    exact hC x y (hD U hU (f x) hx (f y) hy)
  · intro r hr V hV W hW hne x hx y hy
    obtain ⟨U,hU,rfl⟩ := hV
    obtain ⟨T,hT,rfl⟩ := hW
    have hne' : U ≠ T := fun h => hne (congrArg (fun A : Set Y => f ⁻¹' A) h)
    have hsep := hs (c r) (Finset.mem_image.mpr ⟨r,hr,rfl⟩) U hU T hT hne' (f x) hx (f y) hy
    exact le_of_not_gt (fun h => (not_lt_of_ge hsep) (hc r x y h))
  · intro x
    obtain ⟨q,hq,U,hU,hx⟩ := hcov (f x)
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨r,hr,f ⁻¹' U,⟨U,hU,rfl⟩,hx⟩

theorem increasing_control (f : X → Y) (hf : Controlled f) :
    ∃ c : ℕ → ℕ, StrictMono c ∧
      ∀ r : ℕ, ∀ x y, dist x y < (r : ℝ) → dist (f x) (f y) < (c r : ℝ) := by
  classical
  have h : ∀ r : ℕ, ∃ q : ℕ, ∀ x y, dist x y < (r : ℝ) → dist (f x) (f y) < (q : ℝ) := by
    intro r
    obtain ⟨C,hC⟩ := hf.1 (r : ℝ)
    obtain ⟨q,hq⟩ := exists_nat_gt C
    exact ⟨q,fun x y hxy => (hC x y hxy.le).trans_lt hq⟩
  choose q hq using h
  let c : ℕ → ℕ := Nat.rec (q 0) (fun i prev => max (q (i+1)) (prev+1))
  have hdom (r : ℕ) : q r ≤ c r := by
    cases r with
    | zero => exact le_rfl
    | succ i => exact le_max_left _ _
  refine ⟨c, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    change c i < max (q (i+1)) (c i+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  · intro r x y hxy
    exact (hq r x y hxy).trans_le (by exact_mod_cast hdom r)

theorem coarse_rank_le (f : X → Y) (hf : Controlled f)
    (alpha : Ordinal.{0}) (hY : RadulLE Y ∅ alpha) : RadulLE X ∅ alpha := by
  obtain ⟨c,hc,hcontrol⟩ := increasing_control f hf
  let M : Finset ℕ → Finset ℕ → Prop := fun s t => s.image c = t
  have hsim : ∀ a b, M a b → ∀ a', Edge X a' a → ∃ b', Edge Y b' b ∧ M a' b' := by
    intro a b hab a' he
    change a.image c = b at hab
    subst b
    obtain ⟨r,hr,rfl,hbad⟩ := he
    refine ⟨insert (c r) (a.image c),⟨c r,?_,rfl,?_⟩,?_⟩
    · intro hm
      obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hm
      exact hr (hc.injective heq ▸ hq)
    · intro hg
      apply hbad
      apply good_preimage f hf c hcontrol (insert r a)
      rwa [Finset.image_insert]
    · exact Finset.image_insert _ _ _
  obtain ⟨hy,hyb⟩ := acc_of_radul Y hY
  obtain ⟨hx,hxb⟩ := acc_rank_simulation M hsim ∅ hy ∅ (by simp [M])
  exact radul_of_acc X hx alpha (hxb.trans hyb)

theorem coarse_rank_equiv (f : X → Y) (g : Y → X)
    (hf : Controlled f) (hg : Controlled g) (alpha : Ordinal.{0}) :
    RadulLE X ∅ alpha ↔ RadulLE Y ∅ alpha :=
  ⟨coarse_rank_le g hg alpha,coarse_rank_le f hf alpha⟩

/-- A pair of bornologous quasi-inverse maps supplies both controls.
Only bounded errors in the composites are used. -/
theorem controlled_of_inverse (f : X → Y) (g : Y → X) (E : ℝ)
    (hf : ∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ C)
    (hg : ∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist x y ≤ R → dist (g x) (g y) ≤ C)
    (he : ∀ x, dist x (g (f x)) ≤ E) : Controlled f := by
  refine ⟨hf,?_⟩
  intro R
  obtain ⟨C,hC⟩ := hg R
  refine ⟨C+2*E,?_⟩
  intro x y hxy
  have h1 := dist_triangle x (g (f x)) y
  have h2 := dist_triangle (g (f x)) (g (f y)) y
  rw [dist_comm (g (f y)) y] at h2
  have h3 := hC (f x) (f y) hxy
  linarith [he x,he y]

theorem coarse_equivalence_radul (f : X → Y) (g : Y → X) (E F : ℝ)
    (hf : ∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ C)
    (hg : ∀ R : ℝ, ∃ C : ℝ, ∀ x y, dist x y ≤ R → dist (g x) (g y) ≤ C)
    (he : ∀ x, dist x (g (f x)) ≤ E)
    (hF : ∀ y, dist y (f (g y)) ≤ F) (alpha : Ordinal.{0}) :
    RadulLE X ∅ alpha ↔ RadulLE Y ∅ alpha :=
  coarse_rank_equiv f g (controlled_of_inverse f g E hf hg he)
    (controlled_of_inverse g f F hg hf hF) alpha

#print axioms good_preimage
#print axioms coarse_rank_le
#print axioms coarse_equivalence_radul
end CoarseRank
