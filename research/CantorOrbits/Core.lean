import Mathlib
open Set Topology

theorem affineFixedUnique (a b x y : ℝ) (ha : a ≠ 1)
    (hx : a*x+b=x) (hy : a*y+b=y) : x = y := by
  have h : (a-1)*(x-y)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · exact False.elim (ha (by linarith))
  · linarith

theorem affineIterateDifference (a b x y : ℝ) (n : ℕ) :
    (fun z : ℝ => a*z+b)^[n] x - (fun z : ℝ => a*z+b)^[n] y =
      a^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        a * ((fun z : ℝ => a*z+b)^[n] x) + b -
          (a * ((fun z : ℝ => a*z+b)^[n] y) + b) =
            a * ((fun z : ℝ => a*z+b)^[n] x -
              (fun z : ℝ => a*z+b)^[n] y) := by ring
        _ = a^(n+1)*(x-y) := by rw [ih, pow_succ]; ring

theorem retractIterate {A X : Type*} (f : A → A) (i : A → X) (r : X → A)
    (h : ∀ x, r (i x) = x) (x : A) (n : ℕ) :
    (fun z => i (f (r z)))^[n] (i x) = i (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact congrArg (fun a => i (f a)) (h (f^[n] x))

theorem oneStepChain {X : Type*} [MetricSpace X] (f : X → X)
    (x y : X) (e : ℝ) (h1 : dist (f x) (f y) < e/2)
    (h2 : dist (f y) x < e/2) : dist (f x) x < e := by
  have h := dist_triangle (f x) (f y) x
  linarith

#print axioms affineFixedUnique
#print axioms affineIterateDifference
#print axioms retractIterate
#print axioms oneStepChain
