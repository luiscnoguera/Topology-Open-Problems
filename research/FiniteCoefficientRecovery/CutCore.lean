import Mathlib

open Set
namespace OrdinalCutRecovery

/-- Two endpoint readings plus two within-block errors control the
oscillation between the original points. -/
theorem four_error_bound (a b c d u v : ℝ) (ε M : ℝ)
    (ha : |a - b| ≤ ε) (hb : |b - u| ≤ ε)
    (hc : |v - c| ≤ ε) (hd : |c - d| ≤ ε)
    (hm : |u - v| ≤ M) :
    |a - d| ≤ M + 4 * ε := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hc
  have h4 := abs_le.mp hd
  have h5 := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2, h5.1, h5.2]

theorem two_error_bound (a b u M ε : ℝ)
    (ha : |a - b| ≤ ε) (hb : |b - u| ≤ ε) (hu : |u| ≤ M) :
    |a| ≤ M + 2 * ε := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hu
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

section Shrinking

variable {E : Type*}

/-- Rank-indexed shrinking; its points are observed at centers of the same rank. -/
def shrink (U : ℕ → Set E) (V : ℕ → E → Set E) (r : E → ℕ) (n : ℕ) : Set E :=
  U n ∩ {f | ∃ g, r g = n ∧ f ∈ V n g}

/-- The recurrence of an unbounded family of centers inside a fixed
cover member contradicts minimal rank. The compact-cluster hypothesis
is explicit, not an assumed metacompactness axiom. -/
theorem shrink_point_finite (U : ℕ → Set E) (V : ℕ → E → Set E) (r : E → ℕ)
    (hmin : ∀ g n, g ∈ U n → r g ≤ n)
    (hcluster : ∀ (f : E) (S : Set ℕ) (g : ℕ → E), S.Infinite →
      (∀ n ∈ S, f ∈ V n (g n)) →
      ∃ h : E, ∃ N : ℕ, h ∈ U N ∧
        ∃ n ∈ S, N < n ∧ g n ∈ U N)
    (f : E) : {n : ℕ | f ∈ shrink U V r n}.Finite := by
  classical
  by_contra hfin
  let S : Set ℕ := {n | f ∈ shrink U V r n}
  have hinf : S.Infinite := hfin
  have hex : ∀ n : ℕ, ∃ g : E, n ∈ S → r g = n ∧ f ∈ V n g := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨g, hg, hf⟩ := (show f ∈ shrink U V r n from hn).2
      exact ⟨g, fun _ => ⟨hg, hf⟩⟩
    · exact ⟨f, fun h => False.elim (hn h)⟩
  choose g hg using hex
  obtain ⟨h, N, _, n, hn, hlt, hgU⟩ :=
    hcluster f S g hinf (fun n hn => (hg n hn).2)
  have hr := hmin (g n) N hgU
  rw [(hg n hn).1] at hr
  exact (Nat.not_le_of_gt hlt) hr

theorem shrink_covers (U : ℕ → Set E) (V : ℕ → E → Set E) (r : E → ℕ)
    (hU : ∀ f, f ∈ U (r f)) (hV : ∀ n f, f ∈ V n f) (f : E) :
    f ∈ shrink U V r (r f) :=
  ⟨hU f, f, rfl, hV _ _⟩

theorem shrink_refines (U : ℕ → Set E) (V : ℕ → E → Set E) (r : E → ℕ) (n : ℕ) :
    shrink U V r n ⊆ U n := fun _ h => h.1

theorem shrink_open [TopologicalSpace E] (U : ℕ → Set E) (V : ℕ → E → Set E)
    (r : E → ℕ) (hU : ∀ n, IsOpen (U n)) (hV : ∀ n g, IsOpen (V n g))
    (n : ℕ) : IsOpen (shrink U V r n) := by
  have he : {f | ∃ g, r g = n ∧ f ∈ V n g} =
      ⋃ g : {g : E // r g = n}, V n g.1 := by
    ext f
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨g, hr, hf⟩
      exact ⟨⟨g, hr⟩, hf⟩
    · rintro ⟨g, hf⟩
      exact ⟨g.1, g.2, hf⟩
  unfold shrink
  rw [he]
  exact (hU n).inter (isOpen_iUnion fun g => hV n g.1)

end Shrinking

#print axioms four_error_bound
#print axioms two_error_bound
#print axioms shrink_point_finite
#print axioms shrink_open
end OrdinalCutRecovery
