import P1004

/-! Quantitative finite-union bound, extracted from the P1004 rank scheduler.
This gives an upper bound, not an optimality result for Satkiewicz §3.5. -/
namespace OrdinalUnion
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Covers
variable {X : Type u} [MetricSpace X]

def GoodOn (A : Set X) (s : Finset ℕ) : Prop :=
  ∃ F : ℕ → Set (Set X),
    (∀ r ∈ s, BoundedFamily (F r)) ∧
    (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
    (∀ x ∈ A, ∃ r ∈ s, ∃ U ∈ F r, x ∈ U)

theorem goodOn_of_good (A : Set X) (s : Finset ℕ)
    (h : Good A s) : GoodOn A s := by
  obtain ⟨F, hb, hs, hc⟩ := h
  let G : ℕ → Set (Set X) := fun r =>
    {U | ∃ V ∈ F r, U = Subtype.val '' V}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨D, hD⟩ := hb r hr
    refine ⟨D, ?_⟩
    intro U hU x hx y hy
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', rfl⟩ := hy
    exact hD V hV a ha b hb'
  · intro r hr U hU V hV hne x hx y hy
    obtain ⟨P, hP, rfl⟩ := hU
    obtain ⟨Q, hQ, rfl⟩ := hV
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', rfl⟩ := hy
    have hpq : P ≠ Q := fun h => hne (congrArg (fun T : Set A => Subtype.val '' T) h)
    exact hs r hr P hP Q hQ hpq a ha b hb'
  · intro x hx
    obtain ⟨r, hr, V, hV, hxV⟩ := hc ⟨x, hx⟩
    exact ⟨r, hr, Subtype.val '' V, ⟨V, hV, rfl⟩, ⟨⟨x, hx⟩, hxV, rfl⟩⟩

theorem union_cover (A B : Set X) (hAB : A ∪ B = Set.univ)
    (a b : Finset ℕ) (hd : Disjoint a b)
    (ha : Good A a) (hb : Good B b) :
    Good X (a ∪ b) := by
  classical
  obtain ⟨F, hFb, hFs, hFc⟩ := goodOn_of_good A a ha
  obtain ⟨G, hGb, hGs, hGc⟩ := goodOn_of_good B b hb
  refine ⟨fun r => if r ∈ a then F r else G r, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r ∈ a
    · simpa only [if_pos h] using hFb r h
    · have h' : r ∈ b := (Finset.mem_union.mp hr).resolve_left h
      simpa only [if_neg h] using hGb r h'
  · intro r hr
    by_cases h : r ∈ a
    · simpa only [if_pos h] using hFs r h
    · have h' : r ∈ b := (Finset.mem_union.mp hr).resolve_left h
      simpa only [if_neg h] using hGs r h'
  · intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with hx | hx
    · obtain ⟨r, hr, U, hU, hxu⟩ := hFc x hx
      exact ⟨r, Finset.mem_union_left _ hr, U, by simpa only [if_pos hr] using hU, hxu⟩
    · obtain ⟨r, hr, U, hU, hxu⟩ := hGc x hx
      have hn : r ∉ a := fun h => Finset.disjoint_left.mp hd h hr
      exact ⟨r, Finset.mem_union_right _ hr, U, by simpa only [if_neg hn] using hU, hxu⟩

end Covers

section Rank
variable {X : Type u} [MetricSpace X]

/-- Two consecutive covering tasks: first A, then B.
Unlike the product scheduler, the outer task is completed only once. -/
theorem union_root_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hA : Acc (Edge A) (∅ : Finset ℕ))
    (hB : Acc (Edge B) (∅ : Finset ℕ)) :
    ∃ h : Acc (Edge X) (∅ : Finset ℕ),
      h.rank ≤ hB.rank + 1 + hA.rank := by
  classical
  let wa := wf_of_root A hA
  let wb := wf_of_root B hB
  let base : Ordinal.{0} := hB.rank + 1
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    p = base + rank wa s ∨
    ∃ a b : Finset ℕ, a ∪ b = s ∧ Disjoint a b ∧ Good A a ∧ p = rank wb b
  have hs : ∀ s p, W s p → ∀ t, Edge X t s →
      ∃ q, q < p ∧ W t q := by
    intro s p hp t ht
    obtain ⟨r, hr, rfl, hbad⟩ := ht
    rcases hp with hp | ⟨a, b, hab, hd, hga, hp⟩
    · by_cases hg : Good A (insert r s)
      · refine ⟨hB.rank, ?_, Or.inr ⟨insert r s, ∅, by simp, by simp, hg, rfl⟩⟩
        rw [hp]
        have hlt : hB.rank < base := by
          change hB.rank < Order.succ hB.rank
          exact Order.lt_succ _
        exact hlt.trans_le (Ordinal.le_add_right _ _)
      · refine ⟨base + rank wa (insert r s), ?_, Or.inl rfl⟩
        rw [hp]
        exact add_lt_add_left (rank_strict wa ⟨r, hr, rfl, hg⟩) _
    · have hra : r ∉ a := fun h => hr (hab ▸ Finset.mem_union_left b h)
      have hrb : r ∉ b := fun h => hr (hab ▸ Finset.mem_union_right a h)
      have hu : a ∪ insert r b = insert r s := by
        rw [← hab]
        ext q
        simp [or_assoc, or_left_comm, or_comm]
      have hd' : Disjoint a (insert r b) := by
        apply Finset.disjoint_left.mpr
        intro q hqa hqb
        rcases Finset.mem_insert.mp hqb with he | hqb
        · subst q
          exact hra hqa
        · exact Finset.disjoint_left.mp hd hqa hqb
      have hgb : ¬ Good B (insert r b) := by
        intro hg
        apply hbad
        rw [← hu]
        exact union_cover A B hAB a (insert r b) hd' hga hg
      refine ⟨rank wb (insert r b), ?_, Or.inr ⟨a, insert r b, hu, hd', hga, rfl⟩⟩
      rw [hp]
      exact rank_strict wb ⟨r, hrb, rfl, hgb⟩
  exact acc_rank_budget W hs _ ∅ (Or.inl rfl)

/-- Explicit upper bound in Radul's derivative convention. -/
theorem union_radul_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0})
    (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (beta + 1 + alpha) := by
  obtain ⟨ha, hla⟩ := acc_of_radul A hA
  obtain ⟨hb, hlb⟩ := acc_of_radul B hB
  obtain ⟨h, hle⟩ := union_root_bound A B hAB ha hb
  apply radul_of_acc X h
  exact hle.trans ((add_le_add_right (add_le_add_right hlb 1) ha.rank).trans
    (add_le_add_left hla (beta + 1)))

theorem union_radul_symmetric (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0})
    (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (min (beta + 1 + alpha) (alpha + 1 + beta)) := by
  by_cases h : beta + 1 + alpha ≤ alpha + 1 + beta
  · rw [min_eq_left h]
    exact union_radul_bound A B hAB alpha beta hA hB
  · rw [min_eq_right (le_of_not_ge h)]
    exact union_radul_bound B A (by simpa only [Set.union_comm] using hAB) beta alpha hB hA

end Rank

#print axioms goodOn_of_good
#print axioms union_cover
#print axioms union_root_bound
#print axioms union_radul_symmetric
end OrdinalUnion
