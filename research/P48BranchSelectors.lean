import Mathlib

namespace BranchSelectors
open Set
universe u
variable {X : Type u} (b : X → ℕ → Bool)

def Same (x y : X) (n : ℕ) : Prop := ∀ k < n, b x k = b y k
theorem same_refl (x : X) (n : ℕ) : Same b x x n := fun _ _ => rfl
theorem same_mono {x y : X} {n m : ℕ} (h : Same b x y n) (hm : m ≤ n) :
    Same b x y m := fun k hk => h k (lt_of_lt_of_le hk hm)
theorem same_iff {x y z : X} {n : ℕ} (h : Same b x y n) :
    Same b x z n ↔ Same b y z n := by
  constructor <;> intro hz k hk
  · exact (h k hk).symm.trans (hz k hk)
  · exact (h k hk).trans (hz k hk)

def Invariant (S : X → ℕ → Prop) : Prop :=
  ∀ x y n, Same b x y n → (S x n ↔ S y n)
def CylClosed (F : Set X) : Prop :=
  ∀ x ∉ F, ∃ n : ℕ, ∀ y ∈ F, ¬ Same b x y n

def RankDelta : Prop :=
  ∀ g : X → ℕ, ∃ F : ℕ → Set X, Monotone F ∧ (∀ n, CylClosed b (F n)) ∧
    (∀ x, ∃ n, x ∈ F n) ∧ ∀ n x, x ∈ F n → g x ≤ n

def PropertyA : Prop :=
  ∀ g : X → ℕ, ∃ S : X → ℕ → Prop, Invariant b S ∧
    (∀ x, ∃ N, ∀ k ≥ N, ¬ S x k) ∧ ∀ x, ∃ k ≥ g x, S x k

def CountablePara : Prop :=
  ∀ g : X → ℕ, ∃ E : ℕ → X → ℕ → Prop,
    (∀ n, Invariant b (E n)) ∧
    (∀ n m, n ≤ m → ∀ x k, E m x k → E n x k) ∧
    (∀ x, ∃ N, ∀ k ≥ N, E (g x) x k) ∧
    ∀ x, ∃ n N, ∀ k ≥ N, ¬ E n x k

theorem selector_to_delta (h : PropertyA b) : RankDelta b := by
  classical
  intro g
  obtain ⟨S,hS,hfin,hhit⟩ := h g
  let F (n : ℕ) : Set X := {x | ∀ k ≥ n, ¬ S x k}
  refine ⟨F,?_,?_,hfin,?_⟩
  · intro n m hnm x hx k hk
    exact hx k (hnm.trans hk)
  · intro n x hx
    have hf : ¬ ∀ k ≥ n, ¬ S x k := hx
    push_neg at hf
    obtain ⟨k,hkn,hkx⟩ := hf
    exact ⟨k,fun y hy hxy => hy k hkn ((hS x y k hxy).mp hkx)⟩
  · intro n x hx
    obtain ⟨k,hk,hsk⟩ := hhit x
    by_contra hn
    exact hx k (by omega) hsk

theorem para_to_delta (h : CountablePara b) : RankDelta b := by
  classical
  intro g
  obtain ⟨E,hE,hm,hg,hf⟩ := h g
  let F (n : ℕ) : Set X := {x | ∀ k ≥ n, ¬ E n x k}
  refine ⟨F,?_,?_,?_,?_⟩
  · intro n m hnm x hx k hk he
    exact hx k (hnm.trans hk) (hm n m hnm x k he)
  · intro n x hx
    have hh : ¬ ∀ k ≥ n, ¬ E n x k := hx
    push_neg at hh
    obtain ⟨k,hkn,hkx⟩ := hh
    exact ⟨k,fun y hy hxy => hy k hkn ((hE n x y k hxy).mp hkx)⟩
  · intro x
    obtain ⟨n,N,hN⟩ := hf x
    exact ⟨max n N,fun k hk he => hN k (le_trans (le_max_right _ _) hk)
      (hm n (max n N) (le_max_left _ _) x k he)⟩
  · intro n x hx
    by_contra hn
    obtain ⟨N,hN⟩ := hg x
    exact hx (max n N) (le_max_left _ _) (hm n (g x) (by omega) x _
      (hN _ (le_max_right _ _)))

def Earlier (F : ℕ → Set X) (n : ℕ) : Set X := {x | ∃ m < n, x ∈ F m}
def Good (F : ℕ → Set X) (n : ℕ) (x : X) (k : ℕ) : Prop :=
  n ≤ k ∧ ∀ y ∈ Earlier F n, ¬ Same b x y k

theorem good_invariant (F : ℕ → Set X) (n : ℕ) {x y : X} {k : ℕ}
    (h : Same b x y k) : Good b F n x k ↔ Good b F n y k := by
  constructor
  · rintro ⟨hn,hx⟩
    exact ⟨hn,fun z hz hy => hx z hz ((same_iff b h).mpr hy)⟩
  · rintro ⟨hn,hy⟩
    exact ⟨hn,fun z hz hx => hy z hz ((same_iff b h).mp hx)⟩

theorem earlier_closed (F : ℕ → Set X) (hm : Monotone F)
    (hc : ∀ n, CylClosed b (F n)) (n : ℕ) : CylClosed b (Earlier F n) := by
  cases n with
  | zero =>
    intro x _
    exact ⟨0,by intro y hy; obtain ⟨m,hm,_⟩ := hy; omega⟩
  | succ n =>
    have he : Earlier F (n+1) = F n := by
      ext x
      constructor
      · rintro ⟨m,hm',hx⟩
        exact hm (by omega : m ≤ n) hx
      · intro hx
        exact ⟨n,by omega,hx⟩
    rw [he]
    exact hc n

theorem good_exists (F : ℕ → Set X) (hm : Monotone F)
    (hc : ∀ n, CylClosed b (F n)) (n : ℕ) (x : X)
    (hx : x ∉ Earlier F n) : ∃ k, Good b F n x k := by
  obtain ⟨k,hk⟩ := earlier_closed b F hm hc n x hx
  exact ⟨max n k,le_max_left _ _,fun y hy hs => hk y hy (same_mono b hs (le_max_right _ _))⟩

/-- One minimal prefix for each stage, no infinite incidence along a branch. -/
theorem delta_to_selector (h : RankDelta b) : PropertyA b := by
  classical
  intro g
  obtain ⟨F,hm,hc,hcover,hg⟩ := h g
  let S (x : X) (k : ℕ) := ∃ n, Good b F n x k ∧ ∀ j < k, ¬ Good b F n x j
  refine ⟨S,?_,?_,?_⟩
  · intro x y k hxy
    constructor
    · rintro ⟨n,hgood,hmin⟩
      exact ⟨n,(good_invariant b F n hxy).mp hgood,
        fun j hj h => hmin j hj ((good_invariant b F n (same_mono b hxy hj.le)).mpr h)⟩
    · rintro ⟨n,hgood,hmin⟩
      exact ⟨n,(good_invariant b F n hxy).mpr hgood,
        fun j hj h => hmin j hj ((good_invariant b F n (same_mono b hxy hj.le)).mp h)⟩
  · intro x
    obtain ⟨m,hmx⟩ := hcover x
    let bound (n : ℕ) := if h : ∃ k, Good b F n x k then Nat.find h + 1 else 0
    refine ⟨(Finset.range (m+1)).sup bound,?_⟩
    intro k hk ⟨n,hgood,hmin⟩
    have hn : n ≤ m := by
      by_contra h
      exact hgood.2 x ⟨m,by omega,hmx⟩ (same_refl b x k)
    have he : ∃ j, Good b F n x j := ⟨k,hgood⟩
    have heq : Nat.find he = k := by
      apply le_antisymm (Nat.find_min' he hgood)
      by_contra hh
      exact hmin _ (by omega) (Nat.find_spec he)
    have hb : bound n = k+1 := by simp [bound,he,heq]
    have hle := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega : n < m+1))
    omega
  · intro x
    let n := Nat.find (hcover x)
    have hn : x ∈ F n := Nat.find_spec (hcover x)
    have hnot : x ∉ Earlier F n := by
      rintro ⟨m,hm',hx⟩
      exact (Nat.find_min (hcover x) hm') hx
    let ex := good_exists b F hm hc n x hnot
    let k := Nat.find ex
    have hk : Good b F n x k := Nat.find_spec ex
    exact ⟨k,(hg n x hn).trans hk.1,n,hk,fun j hj => Nat.find_min ex hj⟩

theorem delta_to_para (h : RankDelta b) : CountablePara b := by
  classical
  intro g
  obtain ⟨F,hm,hc,hcover,hg⟩ := h g
  let E (n : ℕ) (x : X) (k : ℕ) := ∀ y ∈ Earlier F n, ¬ Same b x y k
  refine ⟨E,?_,?_,?_,?_⟩
  · intro n x y k hxy
    constructor
    · intro h z hz hs
      exact h z hz ((same_iff b hxy).mpr hs)
    · intro h z hz hs
      exact h z hz ((same_iff b hxy).mp hs)
  · intro n m hnm x k h y hy
    obtain ⟨j,hj,hy⟩ := hy
    exact h y ⟨j,lt_of_lt_of_le hj hnm,hy⟩
  · intro x
    have hnot : x ∉ Earlier F (g x) := by
      rintro ⟨m,hm',hx⟩
      exact (not_le_of_gt hm') (hg m x hx)
    obtain ⟨k,hk⟩ := earlier_closed b F hm hc (g x) x hnot
    exact ⟨k,fun j hj y hy hs => hk y hy (same_mono b hs hj)⟩
  · intro x
    obtain ⟨m,hmx⟩ := hcover x
    exact ⟨m+1,0,fun k _ he => he x ⟨m,by omega,hmx⟩ (same_refl b x k)⟩

theorem branch_equivalence : PropertyA b ↔ CountablePara b :=
  ⟨fun h => delta_to_para b (selector_to_delta b h),
   fun h => delta_to_selector b (para_to_delta b h)⟩

#print axioms selector_to_delta
#print axioms para_to_delta
#print axioms delta_to_selector
#print axioms delta_to_para
#print axioms branch_equivalence
end BranchSelectors
