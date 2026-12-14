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

namespace CL007Audit
open Set

/-- The first late hit of a sequence of clopen candidates has open fibers. -/
theorem firstHitOpen {Y : Type*} [TopologicalSpace Y]
    (A : ℕ → Set Y) (hA : ∀ j, IsOpen (A j) ∧ IsClosed (A j)) :
    ∀ j, IsOpen {y : Y | y ∈ A j ∧ ∀ i < j, y ∉ A i} := by
  have hprefix : ∀ j : ℕ, IsOpen {y : Y | ∀ i < j, y ∉ A i} := by
    intro j
    induction j with
    | zero =>
      have he : {y : Y | ∀ i < 0, y ∉ A i} = univ := by simp
      rw [he]
      exact isOpen_univ
    | succ j ih =>
      have he : {y : Y | ∀ i < j+1, y ∉ A i} =
          {y : Y | ∀ i < j, y ∉ A i} ∩ (A j)ᶜ := by
        ext y
        constructor
        · intro h
          exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
        · intro h i hi
          by_cases hij : i = j
          · subst i
            exact h.2
          · exact h.1 i (by omega)
      rw [he]
      exact ih.inter (hA j).2.isOpen_compl
  intro j
  exact (hA j).1.inter (hprefix j)

/-- Finite errors on selected occurrences alone still imply an eventual
binary predictor. Late-hit existence is the only covering input here. -/
theorem selectedLatePredictor {Y : Type*} [TopologicalSpace Y]
    (A : ℕ → Set Y) (stage : ℕ → ℕ) (label : ℕ → Y → Bool)
    (target : Y → Bool)
    (hA : ∀ j, IsOpen (A j) ∧ IsClosed (A j))
    (hlabel : ∀ j b, IsOpen {y : Y | label j y = b})
    (hhit : ∀ N y, ∃ j, N ≤ stage j ∧ y ∈ A j)
    (herror : ∀ y, ∃ M, ∀ j, M ≤ stage j → y ∈ A j → label j y = target y) :
    ∃ f : ℕ → Y → Bool, (∀ N b, IsClosed {y : Y | f N y = b}) ∧
      (∀ y, ∃ M, ∀ N ≥ M, f N y = target y) := by
  classical
  let B : ℕ → ℕ → Set Y := fun N j => if N ≤ stage j then A j else ∅
  have hB : ∀ N j, IsOpen (B N j) ∧ IsClosed (B N j) := by
    intro N j
    by_cases h : N ≤ stage j
    · simpa [B, h] using hA j
    · simp [B, h]
  have hex : ∀ N y, ∃ j, y ∈ B N j := by
    intro N y
    obtain ⟨j, hs, hj⟩ := hhit N y
    exact ⟨j, by simpa [B, hs] using hj⟩
  let pick : ℕ → Y → ℕ := fun N y => Nat.find (hex N y)
  let f : ℕ → Y → Bool := fun N y => label (pick N y) y
  have hspec : ∀ N y, y ∈ B N (pick N y) := fun N y => Nat.find_spec (hex N y)
  have hmin : ∀ N y i, i < pick N y → y ∉ B N i := by
    intro N y i hi
    exact Nat.find_min (hex N y) hi
  have hfiber : ∀ N b, IsOpen {y : Y | f N y = b} := by
    intro N b
    have he : {y : Y | f N y = b} =
        ⋃ j : ℕ, ({y : Y | y ∈ B N j ∧ ∀ i < j, y ∉ B N i} ∩
          {y : Y | label j y = b}) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_iUnion.mpr ⟨pick N y, ⟨⟨hspec N y, hmin N y⟩, hy⟩⟩
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        have hj' : pick N y = j := by
          apply le_antisymm
          · exact Nat.find_min' (hex N y) hj.1.1
          · by_contra hn
            exact hj.1.2 _ (Nat.lt_of_not_ge hn) (hspec N y)
        change label (pick N y) y = b
        rw [hj']
        exact hj.2
    rw [he]
    exact isOpen_iUnion (fun j => (firstHitOpen (B N) (hB N) j).inter (hlabel j b))
  refine ⟨f, ?_, ?_⟩
  · intro N b
    have he : {y : Y | f N y = b} = ({y : Y | f N y = !b})ᶜ := by
      ext y
      change (f N y = b) ↔ ¬ f N y = !b
      cases b <;> cases f N y <;> decide
    rw [he]
    exact (hfiber N (!b)).isClosed_compl
  · intro y
    obtain ⟨M, hM⟩ := herror y
    refine ⟨M, ?_⟩
    intro N hn
    have hp := hspec N y
    have hs : N ≤ stage (pick N y) := by
      by_contra h
      simp [B, h] at hp
    have hy : y ∈ A (pick N y) := by simpa [B, hs] using hp
    exact hM _ (le_trans hn hs) hy

#print axioms firstHitOpen
#print axioms selectedLatePredictor
end CL007Audit

namespace CL007Audit
open Set

/-- A bounded finite code or a cofinite code with a bounded next hit
suffices to bound the first common element. -/
theorem finiteOrTailHit (A B : Set ℕ) (h g : ℕ) (hAB : (A ∩ B).Nonempty)
    (hh : h ≤ g)
    (hnextA : (∃ j ∈ A, h ≤ j) → ∃ j ∈ A, h ≤ j ∧ j ≤ g)
    (hnextB : (∃ j ∈ B, h ≤ j) → ∃ j ∈ B, h ≤ j ∧ j ≤ g)
    (hshape : (∀ j ∈ A, j ≤ h) ∨ (∀ j ∈ B, j ≤ h) ∨
      (∀ j, h ≤ j → j ∈ A) ∨ (∀ j, h ≤ j → j ∈ B)) :
    ∃ j ∈ A ∩ B, j ≤ g := by
  obtain ⟨k, hk⟩ := hAB
  rcases hshape with ha | hb | ha | hb
  · exact ⟨k, hk, le_trans (ha k hk.1) hh⟩
  · exact ⟨k, hk, le_trans (hb k hk.2) hh⟩
  · by_cases hkg : k ≤ g
    · exact ⟨k, hk, hkg⟩
    · have hkh : h ≤ k := le_trans hh (le_of_lt (Nat.lt_of_not_ge hkg))
      obtain ⟨j, hj, hjh, hjg⟩ := hnextB ⟨k, hk.2, hkh⟩
      exact ⟨j, ⟨ha j hjh, hj⟩, hjg⟩
  · by_cases hkg : k ≤ g
    · exact ⟨k, hk, hkg⟩
    · have hkh : h ≤ k := le_trans hh (le_of_lt (Nat.lt_of_not_ge hkg))
      obtain ⟨j, hj, hjh, hjg⟩ := hnextA ⟨k, hk.1, hkh⟩
      exact ⟨j, ⟨hj, hb j hjh⟩, hjg⟩

#print axioms finiteOrTailHit
end CL007Audit
