import Mathlib

/-! Seven genuine metrics give an additive obstruction on four generators.
No scalar homogeneity, continuity or passage to degenerate metrics is needed. -/
namespace SevenMetricObstruction
set_option autoImplicit false
set_option warningAsError true
abbrev A := Fin 4
abbrev K := A → A → ℝ

def Pseudo (p : K) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x = 0) ∧
  (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)

def Strict (p : K) : Prop := Pseudo p ∧ ∀ x y, x ≠ y → 0 < p x y

def bit (i : Fin 7) (x : A) : ℝ :=
  if i.val < 4 then (if x.val=i.val then 1 else 0)
  else (if x.val=0 ∨ x.val=i.val-3 then 1 else 0)

def cut (i : Fin 7) (x y : A) : ℝ := |bit i x-bit i y|
def d (x y : A) : ℝ := if x=y then 0 else 1
noncomputable def eps (i : Fin 7) : ℝ := if i.val<4 then 1/8 else 1/6
noncomputable def p (i : Fin 7) : K := fun x y => cut i x y + eps i*d x y

theorem cut_pseudo (i : Fin 7) : Pseudo (cut i) := by
  refine ⟨fun _ _ => abs_nonneg _,fun x => by simp [cut],fun _ _ => abs_sub_comm _ _,?_⟩
  intro x y z
  exact abs_sub_le _ _ _

theorem d_pseudo : Pseudo d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    by_cases h : x=y <;> simp [d,h]
  · intro x
    simp [d]
  · intro x y
    by_cases h : x=y
    · subst y
      rfl
    · simp [d,h,Ne.symm h]
  · intro x y z
    by_cases h : x=y
    · subst y
      simp [d]
    · by_cases h' : y=z
      · subst z
        simp [d]
      · by_cases h'' : x=z <;> simp [d,h,h',h'',Ne.symm h']

theorem eps_pos (i : Fin 7) : 0<eps i := by
  unfold eps
  split <;> norm_num

theorem p_strict (i : Fin 7) : Strict (p i) := by
  obtain ⟨hc1,hc2,hc3,hc4⟩ := cut_pseudo i
  obtain ⟨hd1,hd2,hd3,hd4⟩ := d_pseudo
  have he := (eps_pos i).le
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y
    exact add_nonneg (hc1 x y) (mul_nonneg he (hd1 x y))
  · intro x
    simp [p,hc2,hd2]
  · intro x y
    simp only [p,hc3 x y,hd3 x y]
  · intro x y z
    have h := mul_le_mul_of_nonneg_left (hd4 x y z) he
    unfold p
    linarith [hc4 x y z]
  · intro x y h
    unfold p
    rw [show d x y=1 by simp [d,h],mul_one]
    exact add_pos_of_nonneg_of_pos (hc1 x y) (eps_pos i)

theorem strict_add {s t : K} (hs : Strict s) (ht : Strict t) : Strict (s+t) := by
  obtain ⟨⟨hs1,hs2,hs3,hs4⟩,hs5⟩ := hs
  obtain ⟨⟨ht1,ht2,ht3,ht4⟩,ht5⟩ := ht
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y
    exact add_nonneg (hs1 x y) (ht1 x y)
  · intro x
    simp [Pi.add_apply,hs2,ht2]
  · intro x y
    simp only [Pi.add_apply,hs3 x y,ht3 x y]
  · intro x y z
    simp only [Pi.add_apply]
    linarith [hs4 x y z,ht4 x y z]
  · intro x y h
    exact add_pos (hs5 x y h) (ht5 x y h)

/-- Both sides equal (2+1/2) times the equilateral metric. -/
theorem seven_identity : p 0+p 1+p 2+p 3=p 4+p 5+p 6 := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [p,eps,cut,bit,d,Pi.add_apply,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

section
variable {V : Type*} [AddCommGroup V]

/-- No additive selection of translation-invariant metric lengths
extending every genuine metric on four labelled points. The target
may be any abelian group, so in particular any real vector space. -/
theorem no_additive_length_extension (v : A → V) (N : K → V → ℝ)
    (htri : ∀ s, Strict s → ∀ x y, N s (x+y) ≤ N s x+N s y)
    (hsym : ∀ s, Strict s → ∀ x, N s (-x)=N s x)
    (hadd : ∀ s t, Strict s → Strict t → N (s+t)=N s+N t)
    (hres : ∀ s, Strict s → ∀ a b, N s (v a-v b)=s a b) : False := by
  let z := v 0+v 1-v 2-v 3
  have hpair (i : Fin 7) (a b c d' : A)
      (he : z=(v a-v b)+(v c-v d')) : N (p i) z ≤ p i a b+p i c d' := by
    have ht := htri (p i) (p_strict i) (v a-v b) (v c-v d')
    rw [← he,hres _ (p_strict i),hres _ (p_strict i)] at ht
    exact ht
  have hlower (i : Fin 7) (a b c d' : A)
      (he : z=(v a-v b)+(v c-v d')) : p i a b-p i c d' ≤ N (p i) z := by
    have ht := htri (p i) (p_strict i) z (-(v c-v d'))
    rw [show z+ -(v c-v d')=v a-v b by rw [he]; abel,
      hsym _ (p_strict i),hres _ (p_strict i),hres _ (p_strict i)] at ht
    linarith
  have h0 := hlower 0 0 2 1 3 (by dsimp [z]; abel)
  have h1 := hlower 1 1 3 0 2 (by dsimp [z]; abel)
  have h2 := hlower 2 0 2 1 3 (by dsimp [z]; abel)
  have h3 := hlower 3 1 3 0 2 (by dsimp [z]; abel)
  have h4 := hpair 4 0 2 1 3 (by dsimp [z]; abel)
  have h5 := hpair 5 0 2 1 3 (by dsimp [z]; abel)
  have h6 := hpair 6 0 3 1 2 (by dsimp [z]; abel)
  norm_num [p,eps,cut,bit,d,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at h0 h1 h2 h3 h4 h5 h6
  have he := congrArg N seven_identity
  rw [hadd _ _ (strict_add (strict_add (p_strict 0) (p_strict 1)) (p_strict 2)) (p_strict 3),
    hadd _ _ (strict_add (p_strict 0) (p_strict 1)) (p_strict 2),
    hadd _ _ (p_strict 0) (p_strict 1),
    hadd _ _ (strict_add (p_strict 4) (p_strict 5)) (p_strict 6),
    hadd _ _ (p_strict 4) (p_strict 5)] at he
  have hh := congrFun he z
  simp only [Pi.add_apply] at hh
  linarith

end
#print axioms seven_identity
#print axioms no_additive_length_extension
end SevenMetricObstruction


namespace SevenMetricObstruction
section BiInvariant
variable {G : Type*} [Group G]

/-- The obstruction also works in noncommutative groups, provided
the selected lengths are conjugation-invariant. -/
theorem no_additive_biinvariant_length (v : A → G) (N : K → G → ℝ)
    (htri : ∀ s, Strict s → ∀ x y, N s (x*y) ≤ N s x+N s y)
    (hinv : ∀ s, Strict s → ∀ x, N s x⁻¹=N s x)
    (hconj : ∀ s, Strict s → ∀ x y, N s (x*y*x⁻¹)=N s y)
    (hadd : ∀ s t, Strict s → Strict t → N (s+t)=N s+N t)
    (hres : ∀ s, Strict s → ∀ a b, N s ((v a)⁻¹*v b)=s a b) : False := by
  let u := (v 0)⁻¹*v 2
  let w := (v 3)⁻¹*v 1
  -- Use an alternating word with two different pairings after cyclic shift.
  let z := (v 0)⁻¹*v 2*(v 1)⁻¹*v 3
  have hz : z=u*w⁻¹ := by simp [z,u,w,mul_assoc]
  have hr0 (i : Fin 7) : N (p i) u=p i 0 2 := hres _ (p_strict i) _ _
  have hr1 (i : Fin 7) : N (p i) (w⁻¹)=p i 1 3 := by
    simp only [w,mul_inv_rev,inv_inv]
    exact hres _ (p_strict i) _ _
  have hl (i : Fin 7) : p i 0 2-p i 1 3 ≤ N (p i) z := by
    have ht := htri _ (p_strict i) z w
    have hzw : z*w=u := by rw [hz,mul_assoc,inv_mul_cancel,mul_one]
    have hw : N (p i) w=p i 1 3 := by rw [← hinv _ (p_strict i) w,hr1]
    rw [hzw,hr0,hw] at ht
    linarith
  have hl' (i : Fin 7) : p i 1 3-p i 0 2 ≤ N (p i) z := by
    have ht := htri _ (p_strict i) u⁻¹ z
    have huz : u⁻¹*z=w⁻¹ := by rw [hz,← mul_assoc,inv_mul_cancel,one_mul]
    rw [huz,hr1,hinv _ (p_strict i),hr0] at ht
    linarith
  have hu (i : Fin 7) : N (p i) z ≤ p i 0 2+p i 1 3 := by
    rw [hz]
    simpa only [hr0,hr1] using htri _ (p_strict i) u w⁻¹
  -- Move the initial inverse letter to the end, then each pair is
  -- conjugate to a generator difference in the other matching.
  have hv (i : Fin 7) : N (p i) z ≤ p i 1 2+p i 0 3 := by
    have hc := hconj (p i) (p_strict i) (v 0) z
    have he : v 0*z*(v 0)⁻¹=(v 2*(v 1)⁻¹)*(v 3*(v 0)⁻¹) := by
      dsimp [z]
      group
    rw [he] at hc
    have h2 : N (p i) (v 2*(v 1)⁻¹)=p i 1 2 := by
      rw [← hres _ (p_strict i) 1 2]
      have hh := hconj (p i) (p_strict i) (v 1) ((v 1)⁻¹*v 2)
      simpa only [← mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel,one_mul] using hh
    have h3 : N (p i) (v 3*(v 0)⁻¹)=p i 0 3 := by
      rw [← hres _ (p_strict i) 0 3]
      have hh := hconj (p i) (p_strict i) (v 0) ((v 0)⁻¹*v 3)
      simpa only [← mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel,one_mul] using hh
    have hh := htri _ (p_strict i) (v 2*(v 1)⁻¹) (v 3*(v 0)⁻¹)
    rw [hc,h2,h3] at hh
    exact hh
  have h0 := hl 0
  have h1 := hl' 1
  have h2 := hl 2
  have h3 := hl' 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hv 6
  norm_num [p,eps,cut,bit,d,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at h0 h1 h2 h3 h4 h5 h6
  have he := congrArg N seven_identity
  rw [hadd _ _ (strict_add (strict_add (p_strict 0) (p_strict 1)) (p_strict 2)) (p_strict 3),
    hadd _ _ (strict_add (p_strict 0) (p_strict 1)) (p_strict 2),
    hadd _ _ (p_strict 0) (p_strict 1),
    hadd _ _ (strict_add (p_strict 4) (p_strict 5)) (p_strict 6),
    hadd _ _ (p_strict 4) (p_strict 5)] at he
  have hh := congrFun he z
  simp only [Pi.add_apply] at hh
  linarith

end BiInvariant
#print axioms no_additive_biinvariant_length
end SevenMetricObstruction
