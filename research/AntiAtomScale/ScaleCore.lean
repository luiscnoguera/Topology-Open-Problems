import Mathlib

open Set Filter

namespace AntiAtomScale

/-- Halving the directed path budget gives the square axiom. -/
theorem halve_budget (a b r d : ℕ)
    (ha : (2*d)*a ≤ r) (hb : (2*d)*b ≤ r) :
    d*(a+b) ≤ r := by
  rw [Nat.mul_assoc] at ha hb
  rw [Nat.mul_add]
  omega

/-- Additive directed distances bound every chain in a transitive
subrelation of the short-path entourage. -/
theorem chain_budget {X : Type*} (T : X → X → Prop)
    (d : X → X → ℕ) (r : ℕ)
    (hrefl : ∀ x, T x x)
    (htrans : ∀ x y z, T x y → T y z → T x z)
    (hpos : ∀ x y, T x y → x ≠ y → 1 ≤ d x y)
    (hadd : ∀ x y z, T x y → T y z →
      d x z = d x y + d y z)
    (hbound : ∀ x y, T x y → d x y ≤ r)
    (x : ℕ → X) (m : ℕ)
    (hstep : ∀ i < m, T (x i) (x (i+1)) ∧ x i ≠ x (i+1)) :
    m ≤ r := by
  have H : ∀ i ≤ m, T (x 0) (x i) ∧ i ≤ d (x 0) (x i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hrefl _, Nat.zero_le _⟩
    | succ i ih =>
      intro hi
      have hil : i < m := by omega
      obtain ⟨hT,hD⟩ := ih (Nat.le_of_lt hil)
      obtain ⟨hs,hn⟩ := hstep i hil
      refine ⟨htrans _ _ _ hT hs, ?_⟩
      rw [hadd _ _ _ hT hs]
      have hp := hpos _ _ hs hn
      omega
  exact (H m le_rfl).2.trans (hbound _ _ (H m le_rfl).1)

/-- A strict rank separates every non-diagonal pair of T. -/
theorem rank_partition_diagonal {X I : Type*}
    (T : X → X → Prop) (block : X → I) (rank : X → ℕ)
    (hrefl : ∀ x, T x x)
    (hstrict : ∀ x y, T x y → x ≠ y → rank x < rank y) :
    {e : X × X | T e.1 e.2} ∩
      {e : X × X | block e.1 = block e.2 ∧ rank e.1 = rank e.2} =
      {e : X × X | e.1 = e.2} := by
  ext e
  constructor
  · intro he
    change e.1 = e.2
    by_contra hn
    exact (Nat.ne_of_lt (hstrict _ _ he.1 hn)) he.2.2
  · intro he
    change e.1 = e.2 at he
    refine ⟨?_, ?_⟩
    · change T e.1 e.2
      rw [he]
      exact hrefl _
    · change block e.1 = block e.2 ∧ rank e.1 = rank e.2
      simp [he]

theorem discrete_of_rank_cut {X : Type*}
    (U : Filter (X × X)) (T P : Set (X × X))
    (hT : T ∈ U) (hP : P ∈ U)
    (h : T ∩ P = {e : X × X | e.1 = e.2}) :
    {e : X × X | e.1 = e.2} ∈ U := by
  rw [← h]
  exact Filter.inter_mem hT hP

def leftEdge {X : Type*} (t : X × X × X) : X × X := (t.1,t.2.1)
def rightEdge {X : Type*} (t : X × X × X) : X × X := (t.2.1,t.2.2)
def endEdge {X : Type*} (t : X × X × X) : X × X := (t.1,t.2.2)

/-- A first-difference label remains in the same label ultrafilter
when the endpoint label is one of the two adjacent labels. -/
theorem joint_label_recovery {X I : Type*}
    (W : Ultrafilter (X × X × X)) (v : Ultrafilter I)
    (label : X × X → I) (L : Set (X × X))
    (ha : L ∈ W.map leftEdge) (hb : L ∈ W.map rightEdge)
    (h₁ : (W.map leftEdge).map label = v)
    (h₂ : (W.map rightEdge).map label = v)
    (hrec : ∀ x y z, (x,y) ∈ L → (y,z) ∈ L →
      (x,z) ∈ L ∧ (label (x,z) = label (x,y) ∨
        label (x,z) = label (y,z))) :
    L ∈ W.map endEdge ∧ (W.map endEdge).map label = v := by
  have hA : leftEdge ⁻¹' L ∈ (W : Filter (X × X × X)) := ha
  have hB : rightEdge ⁻¹' L ∈ (W : Filter (X × X × X)) := hb
  constructor
  · change endEdge ⁻¹' L ∈ (W : Filter (X × X × X))
    apply Filter.mem_of_superset (Filter.inter_mem hA hB)
    rintro ⟨x,y,z⟩ h
    exact (hrec x y z h.1 h.2).1
  · apply Ultrafilter.eq_of_le
    intro B hBv
    have hl : B ∈ (W.map leftEdge).map label := by rw [h₁]; exact hBv
    have hr : B ∈ (W.map rightEdge).map label := by rw [h₂]; exact hBv
    change leftEdge ⁻¹' (label ⁻¹' B) ∈ (W : Filter (X × X × X)) at hl
    change rightEdge ⁻¹' (label ⁻¹' B) ∈ (W : Filter (X × X × X)) at hr
    change endEdge ⁻¹' (label ⁻¹' B) ∈ (W : Filter (X × X × X))
    apply Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hA hB)
      (Filter.inter_mem hl hr))
    rintro ⟨x,y,z⟩ h
    have hrec' := (hrec x y z h.1.1 h.1.2).2
    change label (x,z) ∈ B
    rcases hrec' with he | he
    · rw [he]; exact h.2.1
    · rw [he]; exact h.2.2

theorem distinct_labels_disjoint {A I : Type*} (label : A → I)
    (v w : Ultrafilter I) (h : v ≠ w) :
    Disjoint {p : Ultrafilter A | p.map label = v}
      {p : Ultrafilter A | p.map label = w} := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact h (hp.symm.trans hq)

#print axioms halve_budget
#print axioms chain_budget
#print axioms rank_partition_diagonal
#print axioms discrete_of_rank_cut
#print axioms joint_label_recovery
#print axioms distinct_labels_disjoint

end AntiAtomScale
