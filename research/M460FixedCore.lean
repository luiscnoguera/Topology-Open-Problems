import Mathlib
set_option warningAsError true
open Set
namespace M460FixedCore

def hit {X H : Type*} (K : X → Set H) (W : Set H) : Set X :=
  {q | (K q ∩ W).Nonempty}

/-- Countable closures are retained inside the point hull. -/
def OmegaClosed {H : Type*} [TopologicalSpace H] (P : Set H) : Prop :=
  ∀ T : Set H, T.Countable → T ⊆ P → closure T ⊆ P

theorem omegaClosed_iInter {H I : Type*} [TopologicalSpace H]
    (P : I → Set H) (hp : ∀ i, OmegaClosed (P i)) :
    OmegaClosed (⋂ i, P i) := by
  intro T hT hsub x hx
  exact mem_iInter.mpr fun i =>
    hp i T hT (fun y hy => mem_iInter.mp (hsub hy) i) hx

theorem omegaClosed_inter_closed {H : Type*} [TopologicalSpace H]
    (P W : Set H) (hp : OmegaClosed P) (hW : IsClosed W) :
    OmegaClosed (P ∩ W) := by
  intro T hT hsub x hx
  exact ⟨hp T hT (fun _ h => (hsub h).1) hx,
    closure_minimal (fun _ h => (hsub h).2) hW hx⟩

/-- The original label topology supplies countable tightness. The
    ambient compactness is used only to recover a hit of the witness
    closure; no reverse lift is assumed. -/
theorem omegaClosed_hit_closed {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H]
    (K : X → Set H) (P : Set H) (hp : OmegaClosed P)
    (hct : ∀ (A : Set X) (q : X), q ∈ closure A →
      ∃ B : Set X, B.Countable ∧ B ⊆ A ∧ q ∈ closure B)
    (hclosed : ∀ W : Set H, IsClosed W → IsClosed (hit K W)) :
    IsClosed (hit K P) := by
  classical
  apply isClosed_iff_closure_subset.mpr
  intro q hq
  obtain ⟨B, hB, hsub, hcl⟩ := hct (hit K P) q hq
  have hw : ∀ b : B, ∃ x, x ∈ K b.val ∧ x ∈ P := by
    intro b
    obtain ⟨x, hx⟩ := hsub b.property
    exact ⟨x, hx.1, hx.2⟩
  choose x hx using hw
  let T : Set H := range x
  letI : Countable B := hB.to_subtype
  have hT : T.Countable := Set.countable_range x
  have hTP : T ⊆ P := by
    rintro y ⟨b, rfl⟩
    exact (hx b).2
  have hBhit : B ⊆ hit K (closure T) := by
    intro b hb
    exact ⟨x ⟨b,hb⟩, (hx ⟨b,hb⟩).1, subset_closure ⟨⟨b,hb⟩,rfl⟩⟩
  obtain ⟨y, hy⟩ := closure_minimal hBhit (hclosed _ isClosed_closure) hcl
  exact ⟨y, hy.1, hp T hT hTP hy.2⟩

/-- Countable nested hits are exact even for a noncompact omega-closed
    support, since countably many chosen points have compact closure. -/
theorem omegaClosed_nested_hits {H : Type*} [TopologicalSpace H] [CompactSpace H]
    (K P : Set H) (hK : IsClosed K) (hp : OmegaClosed P)
    (W : ℕ → Set H) (hW : ∀ n, IsClosed (W n)) (ha : Antitone W)
    (hh : ∀ n, (K ∩ P ∩ W n).Nonempty) :
    (K ∩ P ∩ ⋂ n, W n).Nonempty := by
  classical
  choose x hx using hh
  let T : Set H := range x
  have hTP : T ⊆ P := by
    rintro y ⟨n,rfl⟩
    exact (hx n).1.2
  have hTK : T ⊆ K := by
    rintro y ⟨n,rfl⟩
    exact (hx n).1.1
  have hPcl := hp T (Set.countable_range x) hTP
  have hKcl := closure_minimal hTK hK
  have hn : ∀ n, (closure T ∩ W n).Nonempty := fun n =>
    ⟨x n, subset_closure ⟨n,rfl⟩, (hx n).2⟩
  by_contra hno
  have hempty : closure T ∩ (⋂ n, W n) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    exact hno ⟨z, ⟨hKcl hz.1, hPcl hz.1⟩, hz.2⟩
  obtain ⟨n, he⟩ := IsCompact.elim_directed_family_closed
    isClosed_closure.isCompact W hW hempty (Antitone.directed_ge ha)
  exact (Set.not_nonempty_iff_eq_empty.mpr he) (hn n)

theorem hit_truncate {X H : Type*} (K : X → Set H) (P W : Set H) :
    hit (fun q => K q ∩ P) W = hit K (P ∩ W) := by
  ext q
  change ((K q ∩ P) ∩ W).Nonempty ↔ (K q ∩ (P ∩ W)).Nonempty
  rw [inter_assoc]

/-- Containment, rather than mere contact, is recovered on the
    retained label set by selecting the same countable code. -/
theorem whole_code_avoids {X H : Type*} (K : X → Set H) (W : ℕ → Set H)
    (A : Set X) (D : ℕ → Set H)
    (hcontain : ∀ q ∈ A, ∀ n, K q ⊆ W n)
    (havoid : ∀ n, Disjoint (W n) (D n)) :
    (⋃ q ∈ A, K q) ⊆ (⋂ n, W n) ∧
      Disjoint (⋂ n, W n) (⋃ n, D n) := by
  constructor
  · intro z hz
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    obtain ⟨hqa,hzk⟩ := mem_iUnion.mp hq
    exact mem_iInter.mpr fun n => hcontain q hqa n hzk
  · apply Set.disjoint_left.mpr
    intro z hz hd
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    exact Set.disjoint_left.mp (havoid n) (mem_iInter.mp hz n) hn

theorem closure_finer_subset {X : Type*} (t s : TopologicalSpace X)
    (h : t ≤ s) (A : Set X) :
    @closure X t A ⊆ @closure X s A :=
  closure.mono h

end M460FixedCore
#print axioms M460FixedCore.omegaClosed_iInter
#print axioms M460FixedCore.omegaClosed_inter_closed
#print axioms M460FixedCore.omegaClosed_hit_closed
#print axioms M460FixedCore.omegaClosed_nested_hits
#print axioms M460FixedCore.hit_truncate
#print axioms M460FixedCore.whole_code_avoids
#print axioms M460FixedCore.closure_finer_subset
