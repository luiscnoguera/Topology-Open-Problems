import Mathlib

namespace TwoEdgeRecovery

def bitA (m : Fin 3) : Bool := m == 2
def bitB (m : Fin 3) : Bool := m == 1

def lower (m : Fin 3) (i : Fin 2) : Bool :=
  if i == 0 then !(bitA m) else !(bitB m)

def upper (m : Fin 3) (i : Fin 2) : Bool :=
  if i == 0 then !(bitA m) else bitA m || bitB m

theorem lower_reconstruction : ∀ m : Fin 3, ∀ i : Fin 2,
    lower m i = ((m == 0) || ((m == 1) && (i == 0)) || ((m == 2) && (i == 1))) := by decide

theorem upper_reconstruction : ∀ m : Fin 3, ∀ i : Fin 2,
    upper m i = (((m == 0) && (i == 0)) || (m == 1) || ((m == 2) && (i == 1))) := by decide

theorem code_injective : Function.Injective (fun m : Fin 3 => (bitA m, bitB m)) := by decide

theorem chain_coverage : ∀ i j : Fin 2, ∃ m : Fin 3,
    lower m i = true ∧ upper m j = true := by decide

theorem no_one_bit_code : ¬ ∃ f : Fin 3 → Bool, Function.Injective f := by decide

def ChainLift {X Y : Type*} (f : X → Y) (E : X → X → Prop) (F : Y → Y → Prop) :=
  ∀ y₀ y₁ y₂, F y₀ y₁ → F y₁ y₂ →
    ∃ x₀ x₁ x₂, f x₀ = y₀ ∧ f x₁ = y₁ ∧ f x₂ = y₂ ∧ E x₀ x₁ ∧ E x₁ x₂

theorem chain_implies_pair {X Y : Type*} (f : X → Y) (E : X → X → Prop)
    (F : Y → Y → Prop) (hF : ∀ y, F y y) (h : ChainLift f E F) :
    ∀ y z, F y z → ∃ x w, f x = y ∧ f w = z ∧ E x w := by
  intro y z hyz
  obtain ⟨x, w, _, hx, hw, _, he, _⟩ := h y z z hyz (hF z)
  exact ⟨x, w, hx, hw, he⟩

def PB {X Y Z : Type*} (f : X → Y) (g : Z → Y) := {p : X × Z // f p.1 = g p.2}

theorem recover_square {X Y Z : Type*} (f : X → Y) (g : Z → Y)
    (E : X → X → Prop) (F : Y → Y → Prop) (D : Z → Z → Prop)
    (W : PB f g → PB f g → Prop) (B : Z → Z → Prop)
    (hl : ChainLift f E F)
    (hlocal : ∀ p q : PB f g, E p.1.1 q.1.1 → D p.1.2 q.1.2 → W p q)
    (hsq : ∀ p q r : PB f g, W p q → W q r → B p.1.2 r.1.2) :
    ∀ a b c, D a b → D b c → F (g a) (g b) → F (g b) (g c) → B a c := by
  intro a b c hab hbc hf₁ hf₂
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := hl (g a) (g b) (g c) hf₁ hf₂
  let p : PB f g := ⟨(x, a), hx⟩
  let q : PB f g := ⟨(y, b), hy⟩
  let r : PB f g := ⟨(z, c), hz⟩
  exact hsq p q r (hlocal p q hxy hab) (hlocal q r hyz hbc)

def edge (i j : Fin 3) : Prop :=
  i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

theorem gap_cases : ∀ i j k : Fin 3, edge i j → edge j k → ¬ edge i k →
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  unfold edge
  decide

theorem forbidden_chain_square {X Y : Type*} (f : X → Y) (g : Fin 3 → Y)
    (E R S : X → X → Prop)
    (hsym : ∀ x y, E x y → E y x)
    (hRE : ∀ x y, R x y → E x y)
    (hRS : ∀ x y z, R x y → R y z → S x z)
    (hbad : ¬ ∃ x y z, f x = g 0 ∧ f y = g 1 ∧ f z = g 2 ∧ E x y ∧ E y z) :
    ∀ p q r : PB f g, R p.1.1 q.1.1 → R q.1.1 r.1.1 →
    edge p.1.2 q.1.2 → edge q.1.2 r.1.2 →
    S p.1.1 r.1.1 ∧ edge p.1.2 r.1.2 := by
  intro p q r hpq hqr hpqe hqre
  refine ⟨hRS _ _ _ hpq hqr, ?_⟩
  by_contra hgap
  rcases gap_cases _ _ _ hpqe hqre hgap with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · apply hbad
    exact ⟨p.1.1, q.1.1, r.1.1, p.2.trans (congrArg g hi),
      q.2.trans (congrArg g hj), r.2.trans (congrArg g hk),
      hRE _ _ hpq, hRE _ _ hqr⟩
  · apply hbad
    exact ⟨r.1.1, q.1.1, p.1.1, r.2.trans (congrArg g hk),
      q.2.trans (congrArg g hj), p.2.trans (congrArg g hi),
      hsym _ _ (hRE _ _ hqr), hsym _ _ (hRE _ _ hpq)⟩

#print axioms lower_reconstruction
#print axioms upper_reconstruction
#print axioms code_injective
#print axioms chain_coverage
#print axioms no_one_bit_code
#print axioms chain_implies_pair
#print axioms recover_square
#print axioms gap_cases
#print axioms forbidden_chain_square

end TwoEdgeRecovery
