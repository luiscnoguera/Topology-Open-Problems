import Mathlib
open Set Filter
namespace EvenRecovery

def leftEdge {X : Type*} (t : X × X × X) : X × X := (t.1,t.2.1)
def rightEdge {X : Type*} (t : X × X × X) : X × X := (t.2.1,t.2.2)
def endEdge {X : Type*} (t : X × X × X) : X × X := (t.1,t.2.2)

theorem equal_parity_budget (a b k d : ℕ)
    (ha : (2*d)*a ≤ k) (hb : (2*d)*b ≤ k)
    (hpar : a % 2 = b % 2) :
    d * (a+b) ≤ k ∧ (a+b)%2 = 0 := by
  constructor
  · calc
      d * (a+b) = d*a + d*b := Nat.mul_add _ _ _
      _ ≤ k := by
        rw [Nat.mul_assoc] at ha hb
        omega
  · omega

/-- Recovery through one bit of a shared edge ultrafilter. -/
theorem joint_binary_recovery {X : Type*} (p : Ultrafilter (X × X))
    (w : Ultrafilter (X × X × X)) (h₁ : w.map leftEdge = p)
    (h₂ : w.map rightEdge = p) (bit : X × X → Bool)
    (R S : Set (X × X)) (hR : R ∈ p)
    (hrec : ∀ x y z, (x,y) ∈ R → (y,z) ∈ R →
      bit (x,y) = bit (y,z) → (x,z) ∈ S) :
    S ∈ w.map endEdge := by
  have hex : ∃ b : Bool, {e | bit e = b} ∈ p := by
    by_cases h : {e | bit e = true} ∈ p
    · exact ⟨true,h⟩
    · refine ⟨false, ?_⟩
      have hc := Ultrafilter.compl_mem_iff_not_mem.mpr h
      apply Filter.mem_of_superset hc
      intro e he
      change ¬ bit e = true at he
      change bit e = false
      cases hh : bit e
      · rfl
      · exact False.elim (he hh)
  obtain ⟨b,hb⟩ := hex
  have h := Filter.inter_mem hR hb
  have ha : R ∩ {e | bit e = b} ∈ w.map leftEdge := by rw [h₁]; exact h
  have hc : R ∩ {e | bit e = b} ∈ w.map rightEdge := by rw [h₂]; exact h
  change leftEdge ⁻¹' (R ∩ {e | bit e = b}) ∈ (w : Filter (X × X × X)) at ha
  change rightEdge ⁻¹' (R ∩ {e | bit e = b}) ∈ (w : Filter (X × X × X)) at hc
  change endEdge ⁻¹' S ∈ (w : Filter (X × X × X))
  apply Filter.mem_of_superset (Filter.inter_mem ha hc)
  rintro ⟨x,y,z⟩ hxyz
  exact hrec x y z hxyz.1.1 hxyz.2.1
    (hxyz.1.2.trans hxyz.2.2.symm)

/-- Off-diagonal endpoints can be forced by the very same one-bit lemma,
using the direction of a strict linear order as the bit. -/
theorem ordered_endpoint {X : Type*} [LinearOrder X]
    (p : Ultrafilter (X × X)) (w : Ultrafilter (X × X × X))
    (h₁ : w.map leftEdge = p) (h₂ : w.map rightEdge = p)
    (hp : {e : X × X | e.1 ≠ e.2} ∈ p) :
    {e : X × X | e.1 ≠ e.2} ∈ w.map endEdge := by
  classical
  apply joint_binary_recovery p w h₁ h₂ (fun e => decide (e.1 < e.2)) _ _ hp
  intro x y z hxy hyz hbit
  change x ≠ y at hxy
  change y ≠ z at hyz
  change x ≠ z
  by_cases h : x < y
  · have h' : y < z := by
      have hb : decide (y < z) = true := hbit.symm.trans (decide_eq_true h)
      exact of_decide_eq_true hb
    exact ne_of_lt (h.trans h')
  · have h' : ¬ y < z := by
      intro hh
      have hb : decide (x < y) = true := hbit.trans (decide_eq_true hh)
      exact h (of_decide_eq_true hb)
    have hyx : y < x := lt_of_le_of_ne (le_of_not_gt h) hxy.symm
    have hzy : z < y := lt_of_le_of_ne (le_of_not_gt h') hyz.symm
    exact ne_of_gt (hzy.trans hyx)

theorem join_omits_diagonal {A : Type*}
    (K V : Filter A) (q : Ultrafilter A) (D : Set A)
    (hK : ∀ R ∈ K, R ∈ q) (hV : ∀ R ∈ V, R ∈ q)
    (hD : Dᶜ ∈ q) : D ∉ K ⊓ V := by
  intro hd
  obtain ⟨R,hR,S,hS,hRS⟩ := Filter.mem_inf_iff.mp hd
  have h : D ∈ q := by rw [hRS]; exact Filter.inter_mem (hK R hR) (hV S hS)
  exact (Ultrafilter.compl_mem_iff_not_mem.mp hD) h

#print axioms equal_parity_budget
#print axioms joint_binary_recovery
#print axioms ordered_endpoint
#print axioms join_omits_diagonal
end EvenRecovery
