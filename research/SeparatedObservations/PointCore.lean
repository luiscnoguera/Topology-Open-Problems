import Mathlib
open Set Metric

-- A designated point of each observation yields a lower Hausdorff bound.
theorem pointObservationLower {X : Type*} [MetricSpace X]
    {A B : Set X} {p q : X} (hq : q ∈ B)
    (hA : A = {p}) (hfin : EMetric.hausdorffEdist A B ≠ ⊤) :
    dist p q ≤ hausdorffDist A B := by
  have h := infDist_le_hausdorffDist_of_mem hq
    (by simpa [EMetric.hausdorffEdist_comm] using hfin : EMetric.hausdorffEdist B A ≠ ⊤)
  calc
    dist p q = infDist q A := by rw [hA, infDist_singleton, dist_comm q p]
    _ ≤ hausdorffDist B A := h
    _ = hausdorffDist A B := hausdorffDist_comm
#print axioms pointObservationLower

-- Outer layer: a singleton observation is separated from every competing row.
theorem familyObservationLower {Y : Type*} [MetricSpace Y]
    {S T : Set Y} {a : Y} {r : ℝ}
    (ha : a ∈ S) (ht : T.Nonempty)
    (hfin : EMetric.hausdorffEdist S T ≠ ⊤)
    (hlower : ∀ b ∈ T, r ≤ dist a b) :
    r ≤ hausdorffDist S T := by
  exact ((le_infDist ht).2 (fun b hb => hlower b hb)).trans
    (infDist_le_hausdorffDist_of_mem ha hfin)
#print axioms familyObservationLower

-- Gluing a short path supplies the two directions of the outer upper bound.
theorem familyObservationUpper {Y : Type*} [MetricSpace Y]
    {S T : Set Y} {r : ℝ} (hr : 0 ≤ r)
    (hST : ∀ a ∈ S, ∃ b ∈ T, dist a b ≤ r)
    (hTS : ∀ b ∈ T, ∃ a ∈ S, dist b a ≤ r) :
    hausdorffDist S T ≤ r := by
  exact hausdorffDist_le_of_mem_dist hr hST hTS
#print axioms familyObservationUpper

-- Unordered two-point observations retain their labels in disjoint carriers.
theorem separatedPair {X : Type*} {A B : Set X} (hd : Disjoint A B)
    {a a' b b' : X} (ha : a ∈ A) (ha' : a' ∈ A)
    (hb : b ∈ B) (hb' : b' ∈ B) (h : ({a,b} : Set X) = {a',b'}) :
    a = a' ∧ b = b' := by
  have h1 : a ∈ ({a',b'} : Set X) := by rw [← h]; simp
  have h2 : b ∈ ({a',b'} : Set X) := by rw [← h]; simp
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
  refine ⟨?_, ?_⟩
  · rcases h1 with he | he
    · exact he
    · exact False.elim (Set.disjoint_left.mp hd ha (by rw [he]; exact hb'))
  · rcases h2 with he | he
    · exact False.elim (Set.disjoint_left.mp hd (by rw [he]; exact ha') hb)
    · exact he
#print axioms separatedPair
