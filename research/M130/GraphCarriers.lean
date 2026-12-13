import Mathlib

open Set Topology

namespace M130
set_option autoImplicit false
set_option warningAsError true

def LeftGaps (A : Set ℝ) : Set ℝ :=
  {x | x ∈ A ∧ ∃ a < x, Disjoint (Ioo a x) A}

def RightGaps (A : Set ℝ) : Set ℝ :=
  {x | x ∈ A ∧ ∃ b > x, Disjoint (Ioo x b) A}

/-- Each one-sided gap admits a rational marker. The gaps of different
points on the same side cannot share a marker. -/
theorem left_gap_countable (A : Set ℝ) : (LeftGaps A).Countable := by
  classical
  have H (x : LeftGaps A) : ∃ a : ℝ, a < x.val ∧ Disjoint (Ioo a x.val) A :=
    x.property.2
  choose a ha hd using H
  have R (x : LeftGaps A) : ∃ r : ℚ, a x < (r : ℝ) ∧ (r : ℝ) < x.val :=
    exists_rat_btwn (ha x)
  choose r hr hs using R
  have hi : Function.Injective r := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht : (r y : ℝ) < x.val := by rw [← he]; exact hs x
      exact Set.disjoint_left.mp (hd y) ⟨(hr y).trans ht,hlt⟩ x.property.1
    · have ht : (r x : ℝ) < y.val := by rw [he]; exact hs y
      exact Set.disjoint_left.mp (hd x) ⟨(hr x).trans ht,hgt⟩ y.property.1
  obtain ⟨f,hf⟩ := exists_injective_nat ℚ
  exact Set.countable_iff_exists_injective.mpr ⟨f ∘ r, hf.comp hi⟩

theorem right_gap_countable (A : Set ℝ) : (RightGaps A).Countable := by
  classical
  have H (x : RightGaps A) : ∃ b : ℝ, x.val < b ∧ Disjoint (Ioo x.val b) A :=
    x.property.2
  choose b hb hd using H
  have R (x : RightGaps A) : ∃ r : ℚ, x.val < (r : ℝ) ∧ (r : ℝ) < b x :=
    exists_rat_btwn (hb x)
  choose r hr hs using R
  have hi : Function.Injective r := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht : y.val < (r x : ℝ) := by rw [he]; exact hr y
      exact Set.disjoint_left.mp (hd x) ⟨hlt,ht.trans (hs x)⟩ y.property.1
    · have ht : x.val < (r y : ℝ) := by rw [← he]; exact hr x
      exact Set.disjoint_left.mp (hd y) ⟨hgt,ht.trans (hs y)⟩ x.property.1
  obtain ⟨f,hf⟩ := exists_injective_nat ℚ
  exact Set.countable_iff_exists_injective.mpr ⟨f ∘ r, hf.comp hi⟩

theorem gap_cover_countable (S : Set ℝ) (N : ℕ → Set ℝ)
    (h : ∀ s ∈ S, ∃ n, s ∈ LeftGaps (N n) ∨ s ∈ RightGaps (N n)) :
    S.Countable :=
  (countable_iUnion (fun n => (left_gap_countable (N n)).union
    (right_gap_countable (N n)))).mono
      (fun s hs => by
        obtain ⟨n,hn⟩ := h s hs
        exact mem_iUnion.mpr ⟨n,hn⟩)

/-- Countable graph cover of the square of a linear order with countable
initial segments. Applied to omega_1; no continuum hypothesis. -/
theorem graph_cover {I : Type*} [LinearOrder I]
    (h : ∀ i : I, (Iic i).Countable) :
    ∃ A B : ℕ → Set (I × I),
      (∀ p : I × I, ∃ n, p ∈ A n ∨ p ∈ B n) ∧
      (∀ n p q, p ∈ A n → q ∈ A n → p.1 = q.1 → p = q) ∧
      (∀ n p q, p ∈ B n → q ∈ B n → p.2 = q.2 → p = q) := by
  classical
  have H (i : I) : ∃ c : I → ℕ, InjOn c (Iic i) :=
    Set.countable_iff_exists_injOn.mp (h i)
  choose c hc using H
  let A : ℕ → Set (I × I) := fun n => {p | p.2 ≤ p.1 ∧ c p.1 p.2 = n}
  let B : ℕ → Set (I × I) := fun n => {p | p.1 ≤ p.2 ∧ c p.2 p.1 = n}
  refine ⟨A,B,?_,?_,?_⟩
  · intro p
    rcases le_total p.2 p.1 with hle | hle
    · exact ⟨c p.1 p.2,Or.inl ⟨hle,rfl⟩⟩
    · exact ⟨c p.2 p.1,Or.inr ⟨hle,rfl⟩⟩
  · intro n p q hp hq he
    change p.2 ≤ p.1 ∧ c p.1 p.2 = n at hp
    change q.2 ≤ q.1 ∧ c q.1 q.2 = n at hq
    apply Prod.ext he
    apply hc p.1 hp.1 (by simpa only [he] using hq.1)
    rw [hp.2,he,hq.2]
  · intro n p q hp hq he
    change p.1 ≤ p.2 ∧ c p.2 p.1 = n at hp
    change q.1 ≤ q.2 ∧ c q.2 q.1 = n at hq
    apply Prod.ext _ he
    apply hc p.2 hp.1 (by simpa only [he] using hq.1)
    rw [hp.2,he,hq.2]

/-- The seven-point carrier on a graph. The only points not already
in the endpoint-by-full-fibre rectangle are the middle-middle pair. -/
def GraphCarrier {S T X Y : Type*}
    (P : S → Set X) (F : T → Set Y) (m : S → X) (n : T → Y)
    (p : S × T) : Set (X × Y) :=
  (P p.1 ×ˢ F p.2) ∪ {(m p.1,n p.2)}

/-- Local graph control. Away from the fixed first label the entire
first fibre fits in its endpoint neighbourhood; at the fixed label
the graph forces the second label to stay fixed too. -/
theorem graph_port_control {S T X Y : Type*}
    (G : Set (S × T))
    (hg : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p = q)
    (P H : S → Set X) (F : T → Set Y) (m : S → X) (n : T → Y)
    (hP : ∀ s, P s ⊆ H s) (hm : ∀ s, m s ∈ H s)
    (hn : ∀ t, n t ∈ F t)
    (p : S × T) (hp : p ∈ G)
    (O : Set (X × Y)) (U : Set X) (V : Set Y)
    (A : Set S) (B : Set T)
    (hUV : U ×ˢ V ⊆ O)
    (hA : ∀ s ∈ A, s ≠ p.1 → H s ⊆ U)
    (hB : ∀ t ∈ B, F t ⊆ V)
    (hO : GraphCarrier P F m n p ⊆ O) :
    ∀ q ∈ G, q.1 ∈ A → q.2 ∈ B → GraphCarrier P F m n q ⊆ O := by
  intro q hq hqa hqb
  by_cases he : q.1 = p.1
  · rw [hg q hq p hp he]
    exact hO
  · intro z hz
    apply hUV
    rcases hz with hz | hz
    · exact ⟨hA q.1 hqa he (hP _ hz.1),hB q.2 hqb hz.2⟩
    · have hz' : z = (m q.1,n q.2) := mem_singleton_iff.mp hz
      rw [hz']
      exact ⟨hA q.1 hqa he (hm _),hB q.2 hqb (hn _)⟩

#print axioms left_gap_countable
#print axioms right_gap_countable
#print axioms gap_cover_countable
#print axioms graph_cover
#print axioms graph_port_control
end M130
