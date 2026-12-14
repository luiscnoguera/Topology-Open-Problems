import Mathlib

namespace CL007Audit
open Set

/-- Uniform in the label index, not just eventual for each fixed label. -/
theorem codedBoundTransfer {P : Type*}
    (U : ℕ → ℕ → Set P) (O : ℕ → ℕ → ℕ → Set P)
    (d : P → ℕ → ℕ → ℕ) (code : ℕ → ℕ → ℕ) (g : ℕ → ℕ)
    (hcode : ∀ n m, n ≤ code n m)
    (hcorrect : ∀ p n m k, d p n m ≤ k → p ∈ O n m k → p ∈ U n m)
    (hbound : ∀ p, ∃ N, ∀ n m, N ≤ code n m → d p n m ≤ g (code n m)) :
    ∀ p, ∃ N, ∀ n ≥ N, ∀ m, p ∈ O n m (g (code n m)) → p ∈ U n m := by
  intro p
  obtain ⟨N, hN⟩ := hbound p
  refine ⟨N, ?_⟩
  intro n hn m hp
  exact hcorrect p n m _ (hN n m (le_trans hn (hcode n m))) hp

/-- A late stage can be chosen to satisfy all finitely many marker thresholds. -/
theorem finitePrefixThreshold (a : ℕ → ℕ) :
    ∃ t : ℕ → ℕ, (∀ n, n ≤ t n) ∧ (∀ n k, k < n → a k ≤ t n) := by
  have h : ∀ n : ℕ, ∃ t : ℕ, n ≤ t ∧ ∀ k < n, a k ≤ t := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro k hk
      omega
    | succ n ih =>
      obtain ⟨t, ht, htk⟩ := ih
      refine ⟨max (n + 1) (max t (a n)), le_max_left _ _, ?_⟩
      intro k hk
      by_cases he : k = n
      · subst k
        exact le_trans (le_max_right t (a n)) (le_max_right (n+1) (max t (a n)))
      · have hl : k < n := by omega
        exact le_trans (htk k hl)
          (le_trans (le_max_left t (a n)) (le_max_right (n+1) (max t (a n))))
  choose t ht using h
  exact ⟨t, fun n => (ht n).1, fun n k hk => (ht n).2 k hk⟩

/-- Abstract combinatorial part of the constant-cover to sequence reduction.
The original combined Borel omega-cover and the countable enumeration of the
restricted index family are written mathematical inputs, not certified here. -/
theorem markerReindex {X : Type*}
    (U : ℕ → ℕ → Set (X × X)) (W : ℕ → Set (X × X))
    (marker : ℕ → X) (level : ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (V : ℕ → ℕ → Set X) (L : ℕ → ℕ → ℕ)
    (hmark : ∀ j, (marker (level j), marker (level j)) ∉ W j)
    (hsub : ∀ n j, n ≤ level j → W j ⊆ U n (label n j))
    (hOmega : ∀ n (F : Finset X), ∃ j, ∀ x ∈ F, x ∈ V n j)
    (hcap : ∀ p : X × X, ∃ N : ℕ, ∀ n ≥ N, ∀ j,
      p.1 ∈ V n j → p.2 ∈ V n j → p ∈ W (L n j)) :
    ∃ t : ℕ → ℕ, (∀ n, n ≤ t n) ∧
      (∀ n (F : Finset X), ∃ j, (∀ x ∈ F, x ∈ V (t n) j) ∧
        (∀ k < n, marker k ∈ V (t n) j)) ∧
      (∀ p : X × X, ∃ N : ℕ, ∀ n ≥ N, ∀ j,
        (∀ k < n, marker k ∈ V (t n) j) →
        p.1 ∈ V (t n) j → p.2 ∈ V (t n) j →
        p ∈ U n (label n (L (t n) j))) := by
  classical
  choose cutoff hcut using hcap
  obtain ⟨t, ht, htm⟩ := finitePrefixThreshold
    (fun k => cutoff (marker k, marker k))
  have hforce : ∀ n j, (∀ k < n, marker k ∈ V (t n) j) →
      n ≤ level (L (t n) j) := by
    intro n j hm
    by_contra hn
    have hk : level (L (t n) j) < n := Nat.lt_of_not_ge hn
    have hx := hm _ hk
    have hp := hcut (marker (level (L (t n) j)), marker (level (L (t n) j)))
      (t n) (htm n _ hk) j hx hx
    exact hmark (L (t n) j) hp
  refine ⟨t, ht, ?_, ?_⟩
  · intro n F
    let G := F ∪ (Finset.range n).image marker
    obtain ⟨j, hj⟩ := hOmega (t n) G
    refine ⟨j, ?_, ?_⟩
    · intro x hx
      exact hj x (by simp [G, hx])
    · intro k hk
      have hmem : marker k ∈ (Finset.range n).image marker :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      exact hj (marker k) (by simp [G, hmem])
  · intro p
    refine ⟨cutoff p, ?_⟩
    intro n hn j hm hx hy
    exact hsub n (L (t n) j) (hforce n j hm)
      (hcut p (t n) (le_trans hn (ht n)) j hx hy)

#print axioms codedBoundTransfer
#print axioms finitePrefixThreshold
#print axioms markerReindex
end CL007Audit

namespace CL007Audit
open Set

/-- Baire obstruction in explicit countable closed-set form.
The hypothesis hBaire is the ordinary category consequence for a nonempty
Baire space, indexed by Nat × Bool. No Luzin-set existence is formalized. -/
theorem denseColorsNoEventualPredictor {Y : Type*} [TopologicalSpace Y]
    (target : Y → Bool) (f : ℕ → Y → Bool)
    (hclosed : ∀ n b, IsClosed {y : Y | f n y = b})
    (hdense : ∀ (O : Set Y), IsOpen O → O.Nonempty →
      ∀ b : Bool, ∃ y ∈ O, target y = b)
    (hBaire : ∀ C : ℕ → Bool → Set Y,
      (∀ n b, IsClosed (C n b) ∧
        ∀ O : Set Y, IsOpen O → O.Nonempty → ¬ O ⊆ C n b) →
      ∃ y : Y, ∀ n b, y ∉ C n b)
    (hevent : ∀ y : Y, ∃ N : ℕ, ∀ n ≥ N, f n y = target y) :
    False := by
  let C : ℕ → Bool → Set Y := fun n b =>
    ⋂ k : {k : ℕ // n ≤ k}, {y : Y | f k.val y = b}
  have hC : ∀ n b, IsClosed (C n b) ∧
      ∀ O : Set Y, IsOpen O → O.Nonempty → ¬ O ⊆ C n b := by
    intro n b
    constructor
    · exact isClosed_iInter (fun k => hclosed k.val b)
    · intro O ho hne hsub
      obtain ⟨y, hy, hcolor⟩ := hdense O ho hne (!b)
      obtain ⟨N, hN⟩ := hevent y
      have hyC : y ∈ C n b := hsub hy
      let k : {k : ℕ // n ≤ k} := ⟨max n N, le_max_left _ _⟩
      have hk : f k.val y = b := Set.mem_iInter.mp hyC k
      have he : f k.val y = target y := hN (max n N) (le_max_right _ _)
      have hb : b = !b := hk.symm.trans (he.trans hcolor)
      cases b <;> simp at hb
  obtain ⟨y, hy⟩ := hBaire C hC
  obtain ⟨N, hN⟩ := hevent y
  apply hy N (target y)
  exact Set.mem_iInter.mpr (fun k => hN k.val k.property)

#print axioms denseColorsNoEventualPredictor
end CL007Audit
