import Mathlib

open Set

namespace ComplementObstructions

/-- Pull back a preorder on a finite colour quotient. -/
theorem lift_preorder {X I : Type*} (c : X → I) (L : I → I → Prop)
    (hr : ∀ i, L i i) (ht : ∀ i j k, L i j → L j k → L i k) :
    (∀ x, L (c x) (c x)) ∧
    (∀ x y z, L (c x) (c y) → L (c y) (c z) → L (c x) (c z)) :=
  ⟨fun x => hr (c x), fun x y z => ht (c x) (c y) (c z)⟩

/-- A separated fibre and an omitted colour edge separate the lifted relations. -/
theorem lift_separation {X I : Type*} (c : X → I)
    (R : X → X → Prop) (Q L : I → I → Prop)
    (hR : ∀ x y, R x y → Q (c x) (c y))
    (hsep : ∀ i j, Q i j → L i j → i = j)
    (hfibre : ∀ x y, R x y → c x = c y → x = y)
    {x y : X} (hxy : R x y) (hl : L (c x) (c y)) : x = y :=
  hfibre x y hxy (hsep _ _ (hR x y hxy) hl)

/-- A quotient edge lifts to at most three steps using whole fibres. -/
theorem lift_three_steps {X I : Type*} (c : X → I)
    (R P : X → X → Prop)
    (hP : ∀ x y, c x = c y → P x y)
    {x y u v : X} (hx : c x = c u) (hy : c v = c y) (hR : R u v) :
    ∃ a b, P x a ∧ R a b ∧ P b y :=
  ⟨u,v,hP _ _ hx,hR,hP _ _ hy⟩

/-- If one cut is respected, its forbidden rectangle is absent. -/
theorem cut_omit {X : Type*} (C : Set X) (R : X → X → Prop)
    (h : ∀ x y, R x y → x ∈ C → y ∈ C)
    {x y : X} (hx : x ∈ C) (hy : y ∉ C) : ¬ R x y :=
  fun hr => hy (h x y hr hx)

/-- Fixed kernel stars connect any pair in three steps. -/
theorem kernel_star_path {X : Type*} (T P : X → X → Prop) (a b : X)
    (hab : T a b)
    (hin : ∀ x, T x a ∨ P x a)
    (hout : ∀ y, T b y ∨ P b y) :
    ∀ x y, ∃ u v, (T x u ∨ P x u) ∧ (T u v ∨ P u v) ∧
      (T v y ∨ P v y) :=
  fun x y => ⟨a,b,hin x,Or.inl hab,hout y⟩

/-- Convex nested equivalences recover the label of a composite edge. -/
theorem convex_agreement {X : Type*} [LinearOrder X]
    (E : X → X → Prop)
    (ht : ∀ x y z, E x y → E y z → E x z)
    (hc : ∀ x y z, x ≤ y → y ≤ z → E x z → E x y ∧ E y z)
    {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) :
    E x z ↔ E x y ∧ E y z := by
  constructor
  · exact hc x y z hxy hyz
  · intro h
    exact ht x y z h.1 h.2

theorem max_label {X : Type*} [LinearOrder X]
    (E : ℕ → X → X → Prop) (x y z : X)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : ∀ n a b c, E n a b → E n b c → E n a c)
    (hc : ∀ n a b c, a ≤ b → b ≤ c → E n a c → E n a b ∧ E n b c)
    (i j : ℕ)
    (h1 : ∀ n, E n x y ↔ i ≤ n)
    (h2 : ∀ n, E n y z ↔ j ≤ n) :
    ∀ n, E n x z ↔ max i j ≤ n := by
  intro n
  rw [convex_agreement (E n) (ht n) (hc n) hxy hyz, h1 n, h2 n]
  exact max_le_iff.symm

/-- Strict fibre refinement yields a witness of the next level. -/
theorem strict_kernel_witness {X A B : Type*} (f : X → A) (g : X → B)
    (S : Set X) (h : ¬ ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) :
    ∃ x ∈ S, ∃ y ∈ S, f x = f y ∧ g x ≠ g y := by
  classical
  push_neg at h
  exact h

/-- No bad triple implies transitivity after adjoining the diagonal. -/
theorem diagonal_transitive {X : Type*} (B : X → X → Prop)
    (h : ∀ x y z, B x y → B y z → x = z ∨ B x z) :
    ∀ x y z, (x=y ∨ B x y) → (y=z ∨ B y z) → (x=z ∨ B x z) := by
  intro x y z h1 h2
  rcases h1 with h1 | h1
  · subst y
    exact h2
  rcases h2 with h2 | h2
  · subst z
    exact Or.inr h1
  · exact h x y z h1 h2

theorem finite_degree_squeeze (k n : ℕ)
    (hl : 2 + 2*k ≤ n) (hu : n ≤ 2*(k+1)) : n = 2*(k+1) := by omega

#print axioms lift_preorder
#print axioms lift_separation
#print axioms lift_three_steps
#print axioms cut_omit
#print axioms kernel_star_path
#print axioms convex_agreement
#print axioms max_label
#print axioms strict_kernel_witness
#print axioms diagonal_transitive
#print axioms finite_degree_squeeze

end ComplementObstructions
