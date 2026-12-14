import Mathlib

open Set Filter Topology

namespace M1542

def OpenSeq {X : Type*} [TopologicalSpace X] (U : ℕ → Set X) : Prop :=
  ∀ n, IsOpen (U n) ∧ (U n).Nonempty

def Acc {X : Type*} [TopologicalSpace X] (U : ℕ → Set X) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, ∀ N : ℕ, ∃ n ≥ N, (V ∩ U n).Nonempty

def FeeblyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, OpenSeq U → ∃ x, Acc U x

def SequentialOpen (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, OpenSeq U →
    ∃ (x : X) (s : ℕ → ℕ), StrictMono s ∧
      ∀ V ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, (V ∩ U (s n)).Nonempty

theorem index_le {s : ℕ → ℕ} (hs : StrictMono s) (n : ℕ) : n ≤ s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hs (Nat.lt_succ_self n)))

theorem rectangular_accumulation {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {U : ℕ → Set X} {V : ℕ → Set Y} {x : X} {y : Y}
    {s : ℕ → ℕ} (hs : StrictMono s)
    (hx : ∀ A ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, (A ∩ U (s n)).Nonempty)
    (hy : Acc (V ∘ s) y) :
    Acc (fun n => U n ×ˢ V n) (x,y) := by
  intro W hW N
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨M, hM⟩ := hx A hA
  obtain ⟨n, hn, b, hbB, hbV⟩ := hy B hB (max M N)
  have hnM : M ≤ n := (le_max_left M N).trans hn
  obtain ⟨a, haA, haU⟩ := hM n hnM
  have hN : N ≤ s n := ((le_max_right M N).trans hn).trans (index_le hs n)
  exact ⟨s n, hN, (a,b), hsub ⟨haA,hbB⟩, ⟨haU,hbV⟩⟩

theorem product_feebly_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hx : SequentialOpen X) (hy : FeeblyCompact Y) :
    FeeblyCompact (X × Y) := by
  classical
  intro W hW
  have hrect : ∀ n, ∃ (U : Set X) (V : Set Y),
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ U ×ˢ V ⊆ W n := by
    intro n
    obtain ⟨p,hp⟩ := (hW n).2
    obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp ((hW n).1.mem_nhds hp)
    obtain ⟨U,hUA,hU,hpU⟩ := mem_nhds_iff.mp hA
    obtain ⟨V,hVB,hV,hpV⟩ := mem_nhds_iff.mp hB
    exact ⟨U,V,hU,⟨p.1,hpU⟩,hV,⟨p.2,hpV⟩,
      fun z hz => hsub ⟨hUA hz.1,hVB hz.2⟩⟩
  choose U V hU hnU hV hnV hsub using hrect
  obtain ⟨x,s,hs,hsx⟩ := hx U (fun n => ⟨hU n,hnU n⟩)
  obtain ⟨y,hsy⟩ := hy (V ∘ s) (fun n => ⟨hV (s n),hnV (s n)⟩)
  refine ⟨(x,y), ?_⟩
  intro A hA N
  obtain ⟨n,hn,z,hzA,hzR⟩ := rectangular_accumulation hs hsx hsy A hA N
  exact ⟨n,hn,z,hzA,hsub n hzR⟩

/-- The book's dimension inequality follows from the three explicit classical
Stone-Cech dimension/product inputs, once the rectangle lemma supplies
the pseudocompact product. Dimension is allowed to take infinite values. -/
theorem dimension_transfer {D : Type*} [Add D] [Preorder D]
    (dG dX dGX dBG dBX dBprod : D)
    (hG : dBG = dG) (hX : dBX = dX)
    (hGX : dBprod = dGX) (hcompact : dBprod ≤ dBG + dBX) :
    dGX ≤ dG + dX := by
  simpa only [hG,hX,hGX] using hcompact

end M1542

#print axioms M1542.rectangular_accumulation
#print axioms M1542.product_feebly_compact
#print axioms M1542.dimension_transfer
