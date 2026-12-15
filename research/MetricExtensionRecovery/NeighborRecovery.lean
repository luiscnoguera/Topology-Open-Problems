import Mathlib

namespace NeighborRecovery

def cut (p : Fin 4 → Bool) (i j : Fin 4) : ℕ :=
  if p i = p j then 0 else 1

theorem four_cut_identity (i j : Fin 4) :
    cut ![true,false,false,false] i j +
    cut ![false,true,false,false] i j +
    cut ![false,false,true,false] i j +
    cut ![false,false,false,true] i j =
    cut ![true,true,false,false] i j +
    cut ![true,false,true,false] i j +
    cut ![true,false,false,true] i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem norm_obstruction (a b c d e f g : ℝ)
    (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1)
    (he : e = 2) (hf : f = 0) (hg : g = 0)
    (h : a + b + c + d = e + f + g) : False := by
  linarith

theorem null_translate {V : Type*} [AddCommGroup V] (p : V → ℝ)
    (hadd : ∀ a b, p (a + b) ≤ p a + p b)
    (hneg : ∀ a, p (-a) = p a)
    (u v : V) (hv : p v = 0) : p (u + v) = p u := by
  apply le_antisymm
  · have h := hadd u v
    linarith
  · have h := hadd (u + v) (-v)
    rw [add_assoc, add_neg_cancel, add_zero, hneg, hv, add_zero] at h
    exact h

theorem three_cut_weights (a b c : ℝ)
    (hab : c ≤ a + b) (hac : b ≤ a + c) (hbc : a ≤ b + c) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      x + y = a ∧ x + z = b ∧ y + z = c := by
  refine ⟨(a+b-c)/2,(a+c-b)/2,(b+c-a)/2,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Equal kernel pairs of two surjections recover a unique bijection of targets. -/
noncomputable def recoverQuotient {K X Y : Type*}
    (q : K → X) (r : K → Y) (hq : Function.Surjective q) : X → Y :=
  fun x => r (Classical.choose (hq x))

theorem recover_comp {K X Y : Type*}
    (q : K → X) (r : K → Y) (hq : Function.Surjective q)
    (hk : ∀ a b, q a = q b ↔ r a = r b) (k : K) :
    recoverQuotient q r hq (q k) = r k := by
  exact (hk _ _).mp (Classical.choose_spec (hq (q k)))

theorem recover_bijective {K X Y : Type*}
    (q : K → X) (r : K → Y) (hq : Function.Surjective q)
    (hr : Function.Surjective r)
    (hk : ∀ a b, q a = q b ↔ r a = r b) :
    Function.Bijective (recoverQuotient q r hq) := by
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    rw [recover_comp q r hq hk a, recover_comp q r hq hk b] at h
    exact (hk a b).mpr h
  · intro y
    obtain ⟨k, rfl⟩ := hr y
    exact ⟨q k, recover_comp q r hq hk k⟩

theorem cancel_surjection {K X Y : Type*} (q : K → X)
    (hq : Function.Surjective q) (f g : X → Y)
    (h : f ∘ q = g ∘ q) : f = g := by
  funext x
  obtain ⟨k, rfl⟩ := hq x
  exact congrFun h k

#print axioms four_cut_identity
#print axioms norm_obstruction
#print axioms null_translate
#print axioms three_cut_weights
#print axioms recover_comp
#print axioms recover_bijective
#print axioms cancel_surjection

end NeighborRecovery
