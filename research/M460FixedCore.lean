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
  apply isClosed_of_closure_subset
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

/-- A proper free countably complete filter on a countably separated
    set cannot decide all binary coordinate partitions. No topological
    closedness of the split cells is asserted. -/
theorem binary_split {X : Type*} (C : ℕ → Set X) (F : Set (Set X))
    (hcount : ∀ S : ℕ → Set X, (∀ n, S n ∈ F) → (⋂ n, S n) ∈ F)
    (hfree : ∀ S ∈ F, ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    (hsep : ∀ x y : X, (∀ n, x ∈ C n ↔ y ∈ C n) → x = y) :
    ∃ n, C n ∉ F ∧ (C n)ᶜ ∉ F := by
  classical
  by_contra hn
  have hdec : ∀ n, C n ∈ F ∨ (C n)ᶜ ∈ F := by
    intro n
    by_cases h : C n ∈ F
    · exact Or.inl h
    · right
      by_contra h'
      exact hn ⟨n,h,h'⟩
  let S : ℕ → Set X := fun n => if C n ∈ F then C n else (C n)ᶜ
  have hs : ∀ n, S n ∈ F := by
    intro n
    dsimp [S]
    split_ifs with h
    · exact h
    · exact (hdec n).resolve_left h
  obtain ⟨x,hx,y,hy,hne⟩ := hfree (⋂ n, S n) (hcount S hs)
  apply hne
  apply hsep
  intro n
  have hx' := mem_iInter.mp hx n
  have hy' := mem_iInter.mp hy n
  by_cases h : C n ∈ F
  · have hxC : x ∈ C n := by simpa [S,h] using hx'
    have hyC : y ∈ C n := by simpa [S,h] using hy'
    exact ⟨fun _ => hyC, fun _ => hxC⟩
  · have hxC : x ∉ C n := by simpa [S,h] using hx'
    have hyC : y ∉ C n := by simpa [S,h] using hy'
    exact ⟨fun hh => False.elim (hxC hh), fun hh => False.elim (hyC hh)⟩

/-- Exact replay of the projection-map obligation recovered by the
    detector, without invoking proof search. -/
theorem compact_projection_map {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H] :
    IsClosedMap (Prod.fst : X × H → X) :=
  isClosedMap_fst_of_compactSpace

end M460FixedCore
#print axioms M460FixedCore.omegaClosed_iInter
#print axioms M460FixedCore.omegaClosed_inter_closed
#print axioms M460FixedCore.omegaClosed_hit_closed
#print axioms M460FixedCore.omegaClosed_nested_hits
#print axioms M460FixedCore.hit_truncate
#print axioms M460FixedCore.whole_code_avoids
#print axioms M460FixedCore.closure_finer_subset

#print axioms M460FixedCore.binary_split
#print axioms M460FixedCore.compact_projection_map
