import Mathlib

/-! Metric and algebraic kernels for the P1144 temporal-splice and relabeling note.
No compactness or topological extension theorem is claimed here. -/
namespace P1144SelectionMetrics

theorem label_chain_budget {X : Type*} [PseudoMetricSpace X]
    (v : ℕ → X) (δ : ℝ) (n : ℕ)
    (h : ∀ k < n, dist (v k) (v (k+1)) ≤ δ) :
    dist (v 0) (v n) ≤ (n : ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have h1 := h n (Nat.lt_succ_self n)
    have h2 := dist_triangle (v 0) (v n) (v (n+1))
    rw [Nat.cast_succ]
    linarith

def reanchor {T X : Type*} (G : T → X ≃ X) (a t : T) : X ≃ X :=
  (G a).symm.trans (G t)

theorem reanchored_track {T X : Type*} (G : T → X ≃ X)
    (a t : T) (x : X) :
    reanchor G a t (G a x) = G t x := by
  simp [reanchor]

theorem relabeled_shadow {T X : Type*} [PseudoMetricSpace X]
    (G F : T → X ≃ X) (h : X ≃ X) (a t : T) (x : X) (ε : ℝ)
    (hb : dist (G t x) (F t (h x)) ≤ ε) :
    dist (reanchor G a t (G a x)) (F t (h x)) ≤ ε := by
  rw [reanchored_track]
  exact hb

theorem variable_cut_reversal (slope shift x y s t : ℝ)
    (h : slope*(y-x) < shift*(t-s)) :
    slope*y+shift*(1-t) < slope*x+shift*(1-s) := by
  nlinarith

theorem lacunary_ratio_impossible (n m : ℝ)
    (hn : 16 ≤ n) (hm : 16 ≤ m)
    (h1 : (24/25 : ℝ)*m ≤ n+2)
    (h2 : (24/25 : ℝ)*n ≤ m+2)
    (gap : 2*n ≤ m ∨ 2*m ≤ n) : False := by
  rcases gap with h | h
  · linarith
  · linarith

theorem collapse_not_injective {X Y : Type*} (f : X → Y)
    (x y : X) (hne : x ≠ y) (h : f x = f y) :
    ¬ Function.Injective f := by
  intro hi
  exact hne (hi h)

#print axioms label_chain_budget
#print axioms reanchored_track
#print axioms relabeled_shadow
#print axioms variable_cut_reversal
#print axioms lacunary_ratio_impossible
#print axioms collapse_not_injective
end P1144SelectionMetrics
