import Mathlib
open Set Topology

theorem blendStrict (f : ℝ → ℝ) (hf : Monotone f) (e : ℝ)
    (he : 0 < e) (he1 : e ≤ 1) :
    StrictMono (fun t => (1-e)*f t + e*t) := by
  intro x y hxy
  have h1 : (1-e)*f x ≤ (1-e)*f y :=
    mul_le_mul_of_nonneg_left (hf hxy.le) (by linarith)
  have h2 : e*x < e*y := mul_lt_mul_of_pos_left hxy he
  exact add_lt_add_of_le_of_lt h1 h2

theorem blendError (f : ℝ → ℝ) (e t : ℝ)
    (he : 0 ≤ e) (ht : t ∈ Icc (0:ℝ) 1) (hf : f t ∈ Icc (0:ℝ) 1) :
    |(1-e)*f t + e*t - f t| ≤ e := by
  have h : (1-e)*f t + e*t - f t = e*(t-f t) := by ring
  rw [h, abs_mul, abs_of_nonneg he]
  have htf : |t-f t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hf.2],by linarith [ht.2,hf.1]⟩
  simpa using mul_le_mul_of_nonneg_left htf he

theorem coordinateRecovery {ι : Type*} {X : ι → Type*}
    (r : ∀ i, X i → X i) (h : ∀ i, Function.Injective (r i)) :
    Function.Injective (fun x : ∀ i, X i => fun i => r i (x i)) := by
  intro x y eq
  funext i
  exact h i (congrFun eq i)

theorem compatibleComposite {A B : Type*} (r : A → B)
    (f g : A → A) (u v : B → B)
    (hf : ∀ x, r (f x) = u (r x)) (hg : ∀ x, r (g x) = v (r x)) :
    ∀ x, r (f (g x)) = u (v (r x)) := by
  intro x
  rw [hf, hg]

#print axioms blendStrict
#print axioms blendError
#print axioms coordinateRecovery
#print axioms compatibleComposite
