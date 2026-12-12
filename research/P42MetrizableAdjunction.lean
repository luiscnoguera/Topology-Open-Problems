import Mathlib

namespace P42MetrizableAdjunction

open Set Filter Topology
universe u v w

def Star {X : Type*} (U : Set (Set X)) (A : Set X) : Set X :=
  {x | ∃ W ∈ U, x ∈ W ∧ (W ∩ A).Nonempty}

def Iter {X : Type*} (U : Set (Set X)) : ℕ → Set X → Set X
  | 0, A => A
  | n+1, A => Star U (Iter U n A)

section Fence
variable {X : Type u} {Y : Type v}
variable (U : Set (Set X)) (V : Set (Set Y)) (s : X → Y) (G : ℕ → Set X)

def Good (W : Set X) : Prop :=
  ∃ C ∈ V, W ⊆ s ⁻¹' C

/-- Every step that starts inside a fence layer is sound and exits into the next layer. -/
def SafeThrough (m : ℕ) : Prop :=
  ∀ j < m, ∀ W ∈ U, (W ∩ G j).Nonempty → W ⊆ G (j+1) ∧ Good V s W

theorem fenced_iter {m : ℕ} (safe : SafeThrough U V s G m) :
    ∀ n j, j+n ≤ m → ∀ {x A}, x ∈ G j → x ∈ Iter U n A →
      ∃ z ∈ A, z ∈ G (j+n) ∧ s x ∈ Iter V n {s z} := by
  intro n
  induction n with
  | zero =>
    intro j _ x A hx hp
    exact ⟨x,hp,by simpa using hx,mem_singleton _⟩
  | succ n ih =>
    intro j hj x A hx hp
    rcases hp with ⟨W,hW,hxW,t,htW,ht⟩
    have hsmall : j < m := by omega
    obtain ⟨hf, C, hC, hsub⟩ := safe j hsmall W hW ⟨x,hxW,hx⟩
    obtain ⟨z,hz,hzG,hst⟩ := ih (j+1) (by omega) (hf htW) ht
    have heq : j+1+n = j+(n+1) := by omega
    exact ⟨z,hz,heq ▸ hzG,⟨C,hC,hsub hxW,s t,hsub htW,hst⟩⟩

theorem iter_mono {T : Type*} (L : Set (Set T)) (n : ℕ)
    {A B : Set T} (h : A ⊆ B) : Iter L n A ⊆ Iter L n B := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro x ⟨W,hW,hx,t,ht,ha⟩
    exact ⟨W,hW,hx,t,ht,ih ha⟩

/-- Point stars are recovered without increasing the number of iterations. -/
theorem fenced_point {m : ℕ} (safe : SafeThrough U V s G m) (x a : X)
    (hx : x ∈ G 0) (h : x ∈ Iter U m {a}) :
    s x ∈ Iter V m {s a} := by
  obtain ⟨z,hza,_,hz⟩ := fenced_iter U V s G safe m 0 (by simp) hx h
  rw [mem_singleton_iff.mp hza] at hz
  exact hz

/-- A member-centred star needs one extra good contact, not an extra star. -/
theorem fenced_member {m : ℕ} (safe : SafeThrough U V s G m)
    (last : ∀ W ∈ U, (W ∩ G m).Nonempty → Good V s W)
    {W : Set X} (hW : W ∈ U) :
    (Iter U m W ∩ G 0).Nonempty →
    ∃ C ∈ V, Iter U m W ∩ G 0 ⊆ s ⁻¹' Iter V m C := by
  rintro ⟨x,hx,hxG⟩
  obtain ⟨z,hz,hzG,_⟩ := fenced_iter U V s G safe m 0 (by simp) hxG hx
  obtain ⟨C,hC,hsub⟩ := last W hW ⟨z,hz,by simpa using hzG⟩
  refine ⟨C,hC,?_⟩
  rintro t ⟨ht,htG⟩
  obtain ⟨a,ha,_,has⟩ := fenced_iter U V s G safe m 0 (by simp) htG ht
  exact iter_mono V m (singleton_subset_iff.mpr (hsub ha)) has

end Fence

section Shrink
variable {X : Type u} [TopologicalSpace X]
variable {ι : Type v} (A : ι → Set X)

/-- If a locally finite family of attachment pieces has no closure contact
with the seam, one open neighborhood of the *whole* seam avoids them all. -/
theorem avoid_all_closed_contacts (hlf : LocallyFinite A) {B : Set X}
    (hsep : ∀ i, Disjoint B (closure (A i))) :
    ∃ O : Set X, IsOpen O ∧ B ⊆ O ∧ ∀ i, Disjoint O (A i) := by
  let K := ⋃ i, closure (A i)
  have hK : IsClosed K := hlf.closure.isClosed_iUnion (fun _ => isClosed_closure)
  refine ⟨Kᶜ,hK.isOpen_compl,?_,?_⟩
  · intro x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hsep i) hx hi
  · intro i
    exact Set.disjoint_left.mpr fun x hx hi => hx (mem_iUnion.mpr ⟨i,subset_closure hi⟩)

end Shrink

#print axioms fenced_iter
#print axioms iter_mono
#print axioms fenced_point
#print axioms fenced_member
#print axioms avoid_all_closed_contacts
end P42MetrizableAdjunction
