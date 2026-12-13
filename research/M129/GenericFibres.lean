import Mathlib

open Set Topology

namespace M129
set_option autoImplicit false
set_option warningAsError true

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A generic label in any prescribed nonempty open region avoids the
frontiers of a countable family of closed projected tests. -/
omit [TopologicalSpace X] in
theorem generic_label [BaireSpace Y] (F : ℕ → Set Y)
    (hF : ∀ n, IsClosed (F n)) (W : Set Y)
    (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ y ∈ W, ∀ n, y ∈ F n → y ∈ interior (F n) := by
  have hd : Dense (⋂ n, (frontier (F n))ᶜ) := by
    refine dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) ?_
    intro n y
    rw [closure_compl, interior_frontier (hF n)]
    exact mem_univ _
  obtain ⟨w,hw⟩ := hne
  obtain ⟨y,hy,hg⟩ := mem_closure_iff.mp (hd w) W hW hw
  refine ⟨y,hy,?_⟩
  intro n hyn
  rw [← self_diff_frontier (F n)]
  exact ⟨hyn, mem_iInter.mp hg n⟩

/-- Every point of a protected fibre is approached by labels whose
entire fibres fit inside the prescribed neighbourhood of that point. -/
def Directional (q : X → Y) (y : Y) : Prop :=
  ∀ x : X, q x = y → ∀ U : Set X, IsOpen U → x ∈ U →
    y ∈ closure {z : Y | q ⁻¹' {z} ⊆ U}

/-- A closed test whose image contains a neighbourhood of the label
must contain the entire protected fibre. No openness of q is needed. -/
theorem forced_fibre (q : X → Y) (y : Y) (ha : Directional q y)
    (C : Set X) (hC : IsClosed C) (hy : y ∈ interior (q '' C)) :
    q ⁻¹' {y} ⊆ C := by
  intro x hx
  rw [← hC.closure_eq]
  apply mem_closure_iff.mpr
  intro U hU hxU
  have hxq : q x = y := mem_singleton_iff.mp hx
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp (ha x hxq U hU hxU)
    (interior (q '' C)) isOpen_interior hy
  obtain ⟨w,hw,hqw⟩ := interior_subset hz
  have hsub : q ⁻¹' {z} ⊆ U := hs
  exact ⟨w,hsub (mem_singleton_iff.mpr hqw),hw⟩

/-- Outer approximation recovers the carrier, so a generic fibre
cannot be split among several smaller carrier presentations. -/
theorem fibre_in_carrier [T1Space X] (q : X → Y) (y : Y)
    (ha : Directional q y) (N : ℕ → Set X)
    (hN : ∀ n, IsClosed (N n))
    (hg : ∀ n, y ∈ q '' N n → y ∈ interior (q '' N n))
    (K : Set X) (x : X) (hx : x ∈ K) (hqx : q x = y)
    (hout : ∀ U : Set X, IsOpen U → K ⊆ U →
      ∃ n, K ⊆ N n ∧ N n ⊆ U) :
    q ⁻¹' {y} ⊆ K := by
  classical
  intro z hz
  by_contra hn
  have hU : K ⊆ ({z} : Set X)ᶜ := by
    intro w hw hmem
    exact hn ((mem_singleton_iff.mp hmem) ▸ hw)
  obtain ⟨n,hnK,hnU⟩ := hout _ isClosed_singleton.isOpen_compl hU
  have hyN : y ∈ q '' N n := ⟨x,hnK hx,hqx⟩
  exact hnU (forced_fibre q y ha (N n) (hN n) (hg n hyN) hz) (mem_singleton z)

/-- The closed-carrier theorem has a literal finite-cardinality lower
bound, not merely an obstruction to an arbitrary chosen presentation. -/
omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem finite_lower_bound (q : X → Y) (y : Y) (K : Set X)
    (hK : K.Finite) (hsub : q ⁻¹' {y} ⊆ K)
    (k : ℕ) (e : Fin k → X) (he : Function.Injective e)
    (hq : ∀ i, q (e i) = y) :
    k ≤ K.ncard := by
  have hs : e '' (univ : Set (Fin k)) ⊆ K := by
    rintro z ⟨i,_,rfl⟩
    exact hsub (mem_singleton_iff.mpr (hq i))
  have h := Set.ncard_le_ncard hs hK
  rw [Set.ncard_image_of_injective _ he, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- Generic labels force a large carrier for any closed outer network
on a compact source. The geometric directional property is verified
for the split interval in the accompanying written proof. -/
theorem generic_large_carrier [CompactSpace X] [T1Space X]
    [T2Space Y] [BaireSpace Y] (q : X → Y) (hq : Continuous q)
    (W : Set Y) (hW : IsOpen W) (hne : W.Nonempty)
    (ha : ∀ y ∈ W, Directional q y)
    (k : ℕ) (e : Y → Fin k → X)
    (he : ∀ y ∈ W, Function.Injective (e y))
    (hf : ∀ y ∈ W, ∀ i, q (e y i) = y)
    (N : ℕ → Set X) (hN : ∀ n, IsClosed (N n)) :
    ∃ y ∈ W, ∀ K : Set X, K.Finite →
      (∃ x ∈ K, q x = y) →
      (∀ U : Set X, IsOpen U → K ⊆ U → ∃ n, K ⊆ N n ∧ N n ⊆ U) →
      k ≤ K.ncard := by
  obtain ⟨y,hy,hgen⟩ := generic_label (fun n => q '' N n)
    (fun n => ((hN n).isCompact.image hq).isClosed) W hW hne
  refine ⟨y,hy,?_⟩
  intro K hK hx hout
  obtain ⟨x,hx,hqx⟩ := hx
  exact finite_lower_bound q y K hK
    (fibre_in_carrier q y (ha y hy) N hN hgen K x hx hqx hout)
    k (e y) (he y hy) (hf y hy)

#print axioms generic_label
#print axioms forced_fibre
#print axioms fibre_in_carrier
#print axioms finite_lower_bound
#print axioms generic_large_carrier
end M129
