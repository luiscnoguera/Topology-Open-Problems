import Mathlib

/-! Compactness of finite ambient certificates for bounded extension operators.
The domain A is fixed. When A is finite, this is a finite-pair reduction
for each of the two extension constants, not a proof of their equality. -/
namespace ExtensionCompactness
set_option autoImplicit false
set_option warningAsError true
universe u v

/-- Compactness for a family of nested finite-obligation certificates. -/
theorem patch_finite {I : Type u} {Y : Type v} [TopologicalSpace Y]
    (K : Set Y) (hK : IsCompact K) (P : Finset I → Set Y)
    (hclosed : ∀ b, IsClosed (P b))
    (hanti : ∀ a b, a ⊆ b → P b ⊆ P a)
    (hlocal : ∀ b, (K ∩ P b).Nonempty) :
    (K ∩ ⋂ b, P b).Nonempty := by
  classical
  apply hK.inter_iInter_nonempty P hclosed
  intro bs
  obtain ⟨x,hxK,hxP⟩ := hlocal (bs.biUnion id)
  refine ⟨x,hxK,?_⟩
  apply Set.mem_iInter.mpr
  intro b
  apply Set.mem_iInter.mpr
  intro hb
  exact hanti b _ (fun i hi => Finset.mem_biUnion.mpr ⟨b,hb,hi⟩) hxP

section Kernel
variable {X : Type u} [MetricSpace X] (A : Set X)

def Pseudo (p : A → A → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x = 0) ∧
  (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)

def Bound (p : A → A → ℝ) (L : ℝ) : Prop :=
  ∀ x y, p x y ≤ L * dist x y

def Admissible (p : A → A → ℝ) : Prop :=
  Pseudo A p ∧ ∃ L : ℝ, 0 ≤ L ∧ Bound A p L

theorem admissible_add {p q : A → A → ℝ}
    (hp : Admissible A p) (hq : Admissible A q) :
    Admissible A (p+q) := by
  obtain ⟨⟨hp1,hp2,hp3,hp4⟩,L,hL,hp5⟩ := hp
  obtain ⟨⟨hq1,hq2,hq3,hq4⟩,M,hM,hq5⟩ := hq
  refine ⟨⟨?_,?_,?_,?_⟩,L+M,add_nonneg hL hM,?_⟩
  · intro x y
    exact add_nonneg (hp1 x y) (hq1 x y)
  · intro x
    simp [Pi.add_apply,hp2,hq2]
  · intro x y
    simp only [Pi.add_apply,hp3 x y,hq3 x y]
  · intro x y z
    simp only [Pi.add_apply]
    linarith [hp4 x y z,hq4 x y z]
  · intro x y
    simp only [Pi.add_apply,add_mul]
    exact add_le_add (hp5 x y) (hq5 x y)

theorem admissible_smul {p : A → A → ℝ} (hp : Admissible A p)
    (c : ℝ) (hc : 0 ≤ c) : Admissible A (c • p) := by
  obtain ⟨⟨hp1,hp2,hp3,hp4⟩,L,hL,hp5⟩ := hp
  refine ⟨⟨?_,?_,?_,?_⟩,c*L,mul_nonneg hc hL,?_⟩
  · intro x y
    exact mul_nonneg hc (hp1 x y)
  · intro x
    simp [Pi.smul_apply,hp2]
  · intro x y
    simp only [Pi.smul_apply,hp3 x y]
  · intro x y z
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left (hp4 x y z) hc
  · intro x y
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp5 x y) hc

abbrev KernelOp := (A → A → ℝ) → X → X → ℝ

/-- All operator axioms on a specified finite collection of ambient points.
No restriction is imposed outside that collection. -/
def KernelOn (B : Finset X) (C : ℝ) (T : KernelOp A) : Prop :=
  (∀ p, Admissible A p → ∀ x ∈ B, ∀ y ∈ B, 0 ≤ T p x y) ∧
  (∀ p, Admissible A p → ∀ x ∈ B, T p x x = 0) ∧
  (∀ p, Admissible A p → ∀ x ∈ B, ∀ y ∈ B, T p x y = T p y x) ∧
  (∀ p, Admissible A p → ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
    T p x z ≤ T p x y + T p y z) ∧
  (∀ p q, Admissible A p → Admissible A q → ∀ x ∈ B, ∀ y ∈ B,
    T (p+q) x y = T p x y + T q x y) ∧
  (∀ (c : ℝ) p, 0 ≤ c → Admissible A p → ∀ x ∈ B, ∀ y ∈ B,
    T (c • p) x y = c*T p x y) ∧
  (∀ p, Admissible A p → ∀ x y : A, x.val ∈ B → y.val ∈ B →
    T p x.val y.val = p x y) ∧
  (∀ p L, Admissible A p → 0 ≤ L → Bound A p L → ∀ x ∈ B, ∀ y ∈ B,
    T p x y ≤ C*L*dist x y)

theorem kernelOn_closed (B : Finset X) (C : ℝ) :
    IsClosed {T : KernelOp A | KernelOn A B C T} := by
  simp only [KernelOn, Set.setOf_and, Set.setOf_forall]
  repeat' first
    | apply IsClosed.inter
    | (apply isClosed_iInter; intro)
  all_goals first
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

theorem kernelOn_mono {B D : Finset X} (hBD : B ⊆ D) {C : ℝ} {T : KernelOp A}
    (h : KernelOn A D C T) : KernelOn A B C T := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨fun p hp x hx y hy => h1 p hp x (hBD hx) y (hBD hy),
    fun p hp x hx => h2 p hp x (hBD hx),
    fun p hp x hx y hy => h3 p hp x (hBD hx) y (hBD hy),
    fun p hp x hx y hy z hz => h4 p hp x (hBD hx) y (hBD hy) z (hBD hz),
    fun p q hp hq x hx y hy => h5 p q hp hq x (hBD hx) y (hBD hy),
    fun c p hc hp x hx y hy => h6 c p hc hp x (hBD hx) y (hBD hy),
    fun p hp x y hx hy => h7 p hp x y (hBD hx) (hBD hy),
    fun p L hp hL hb x hx y hy => h8 p L hp hL hb x (hBD hx) y (hBD hy)⟩

/-- The exact global operator condition, with the original Lipschitz cone. -/
def GlobalKernel (C : ℝ) : Prop :=
  ∃ T : KernelOp A, ∀ B : Finset X, KernelOn A B C T

/-- If all finite ambient tests have an operator of norm at most C,
one common operator works for all ambient points. -/
theorem kernel_finite_ambient_iff (C : ℝ) (hC : 0 ≤ C) :
    GlobalKernel A C ↔ ∀ B : Finset X, ∃ T : KernelOp A, KernelOn A B C T := by
  classical
  constructor
  · rintro ⟨T,hT⟩ B
    exact ⟨T,hT B⟩
  · intro h
    let cap : (A → A → ℝ) → ℝ := fun p =>
      if hp : Admissible A p then Classical.choose hp.2 else 0
    have hcap (p : A → A → ℝ) (hp : Admissible A p) :
        0 ≤ cap p ∧ Bound A p (cap p) := by
      simpa only [cap,dif_pos hp] using Classical.choose_spec hp.2
    have hnon (p : A → A → ℝ) : 0 ≤ cap p := by
      by_cases hp : Admissible A p
      · exact (hcap p hp).1
      · simp [cap,hp]
    let K : Set (KernelOp A) := {T | ∀ p x y,
      T p x y ∈ Set.Icc 0 (C*cap p*dist x y)}
    have hK : IsCompact K := by
      exact isCompact_pi_infinite (s := fun p => {u : X → X → ℝ | ∀ x y, u x y ∈ Set.Icc 0 (C*cap p*dist x y)}) (fun p =>
        isCompact_pi_infinite (s := fun x => {u : X → ℝ | ∀ y, u y ∈ Set.Icc 0 (C*cap p*dist x y)}) (fun x =>
          isCompact_pi_infinite (s := fun y => Set.Icc 0 (C*cap p*dist x y)) (fun _ => isCompact_Icc)))
    let P : Finset X → Set (KernelOp A) := fun B => {T | KernelOn A B C T}
    have hlocal (B : Finset X) : (K ∩ P B).Nonempty := by
      obtain ⟨T,hT⟩ := h B
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hT
      let U : KernelOp A := fun p x y =>
        if Admissible A p ∧ x ∈ B ∧ y ∈ B then T p x y else 0
      have he (p : A → A → ℝ) (hp : Admissible A p)
          (x y : X) (hx : x ∈ B) (hy : y ∈ B) : U p x y = T p x y := by
        simp [U,hp,hx,hy]
      refine ⟨U,?_,?_⟩
      · intro p x y
        by_cases hh : Admissible A p ∧ x ∈ B ∧ y ∈ B
        · simp only [U,if_pos hh,Set.mem_Icc]
          exact ⟨h1 p hh.1 x hh.2.1 y hh.2.2,
            h8 p _ hh.1 (hcap p hh.1).1 (hcap p hh.1).2 x hh.2.1 y hh.2.2⟩
        · simp only [U,if_neg hh,Set.mem_Icc]
          exact ⟨le_rfl,mul_nonneg (mul_nonneg hC (hnon p)) dist_nonneg⟩
      · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro p hp x hx y hy
          rw [he p hp x y hx hy]
          exact h1 p hp x hx y hy
        · intro p hp x hx
          rw [he p hp x x hx hx]
          exact h2 p hp x hx
        · intro p hp x hx y hy
          rw [he p hp x y hx hy,he p hp y x hy hx]
          exact h3 p hp x hx y hy
        · intro p hp x hx y hy z hz
          rw [he p hp x z hx hz,he p hp x y hx hy,he p hp y z hy hz]
          exact h4 p hp x hx y hy z hz
        · intro p q hp hq x hx y hy
          rw [he _ (admissible_add A hp hq) x y hx hy,he p hp x y hx hy,he q hq x y hx hy]
          exact h5 p q hp hq x hx y hy
        · intro c p hc hp x hx y hy
          rw [he _ (admissible_smul A hp c hc) x y hx hy,he p hp x y hx hy]
          exact h6 c p hc hp x hx y hy
        · intro p hp x y hx hy
          rw [he p hp x.val y.val hx hy]
          exact h7 p hp x y hx hy
        · intro p L hp hL hb x hx y hy
          rw [he p hp x y hx hy]
          exact h8 p L hp hL hb x hx y hy
    obtain ⟨T,_,hT⟩ := patch_finite K hK P
      (fun B => kernelOn_closed A B C)
      (fun _ _ hBD _ hT => kernelOn_mono A hBD hT) hlocal
    exact ⟨T,fun B => Set.mem_iInter.mp hT B⟩

/-- When A is finite, it suffices to test finite ambient sets containing A. -/
theorem kernel_finite_pairs (C : ℝ) (hC : 0 ≤ C) (hA : A.Finite)
    (h : ∀ B : Finset X, (∀ a : A, a.val ∈ B) →
      ∃ T : KernelOp A, KernelOn A B C T) : GlobalKernel A C := by
  classical
  apply (kernel_finite_ambient_iff A C hC).mpr
  intro B
  obtain ⟨T,hT⟩ := h (B ∪ hA.toFinset) (fun a =>
    Finset.mem_union_right _ (hA.mem_toFinset.mpr a.property))
  exact ⟨T,kernelOn_mono A (Finset.subset_union_left) hT⟩

end Kernel
#print axioms patch_finite
#print axioms kernel_finite_ambient_iff
#print axioms kernel_finite_pairs
end ExtensionCompactness
