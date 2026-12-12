import Mathlib

namespace NetworkCompression
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

def KNetwork (P : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ F : Finset (Set X), (∀ A ∈ F, A ∈ P ∧ A ⊆ U) ∧ K ⊆ ⋃ A ∈ F, A

def CSStar (P : Set (Set X)) : Prop :=
  ∀ (g : ℕ → X) (x : X), Tendsto g atTop (𝓝 x) →
    ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ A ∈ P, x ∈ A ∧ A ⊆ U ∧ ∀ N : ℕ, ∃ n ≥ N, g n ∈ A

theorem finite_often {I : Type*} (F : Finset I) (Q : I → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ i ∈ F, Q i n) :
    ∃ i ∈ F, ∀ N : ℕ, ∃ n ≥ N, Q i n := by
  classical
  by_contra hn
  push_neg at hn
  have hb : ∀ i : {i // i ∈ F}, ∃ N : ℕ, ∀ n ≥ N, ¬ Q i.1 n :=
    fun i => hn i.1 i.2
  choose B hB using hb
  let N := F.attach.sup B
  obtain ⟨n,hnN,i,hi,hq⟩ := h N
  have hle : B ⟨i,hi⟩ ≤ N := Finset.le_sup (f := B) (by simp)
  exact hB ⟨i,hi⟩ n (hle.trans hnN) hq

/-- Closing a k-network in a regular space does not lose its k-network property.
The shrinking hypothesis is the ordinary pointwise regularity property. -/
theorem closure_network (P : Set (Set X)) (hP : KNetwork P)
    (shrink : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
       ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U) :
    KNetwork (closure '' P) := by
  classical
  intro K hK U hU hKU
  have hV : ∀ x : K, ∃ V : Set X, IsOpen V ∧ x.1 ∈ V ∧ closure V ⊆ U :=
    fun x => shrink x.1 U hU (hKU x.2)
  choose V hVo hVm hVc using hV
  have hcov : K ⊆ ⋃ x : K, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hVm ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V hVo hcov
  let W := ⋃ i ∈ F, V i
  have hWo : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ F => hVo i
  have hWc : closure W ⊆ U := by
    let C := ⋃ i ∈ F, closure (V i)
    have hC : IsClosed C := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hWC : W ⊆ C := by
      intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i,hi,subset_closure hxi⟩
    exact (closure_minimal hWC hC).trans (by
      intro x hx
      obtain ⟨i,_,hxi⟩ := mem_iUnion₂.mp hx
      exact hVc i hxi)
  obtain ⟨G,hG,hGc⟩ := hP K hK W hWo hF
  refine ⟨G.image closure,?_,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨⟨B,(hG B hB).1,rfl⟩,(closure_mono (hG B hB).2).trans hWc⟩
  · intro x hx
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp (hGc hx)
    exact mem_iUnion₂.mpr ⟨closure A,Finset.mem_image.mpr ⟨A,hA,rfl⟩,subset_closure hxA⟩

/-- A closed k-network is a cs*-network: compactify the tail and compress the
finite cover to a frequently visited member. -/
theorem closed_network_csStar (P : Set (Set X)) (hP : KNetwork P)
    (hclosed : ∀ A ∈ P, IsClosed A) : CSStar P := by
  classical
  intro g x hg U hU hx
  have hev : ∀ᶠ n in atTop, g n ∈ U := hg.eventually (hU.mem_nhds hx)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let h := fun n : ℕ => g (n+N)
  have hconv : Tendsto h atTop (𝓝 x) := hg.comp (tendsto_add_atTop_nat N)
  let K : Set X := insert x (range h)
  have hK : IsCompact K := hconv.isCompact_insert_range
  have hKU : K ⊆ U := by
    intro y hy
    rcases hy with rfl | ⟨n,rfl⟩
    · exact hx
    · exact hN _ (by omega)
  obtain ⟨F,hF,hcov⟩ := hP K hK U hU hKU
  have ho : ∀ M : ℕ, ∃ n ≥ M, ∃ A ∈ F, h n ∈ A := by
    intro M
    obtain ⟨A,hA,hh⟩ := mem_iUnion₂.mp (hcov (Or.inr ⟨M,rfl⟩))
    exact ⟨M,le_rfl,A,hA,hh⟩
  obtain ⟨A,hA,hfreq⟩ := finite_often F (fun A n => h n ∈ A) ho
  have hxA : x ∈ A := by
    by_contra hn
    have he : ∀ᶠ n in atTop, h n ∈ Aᶜ :=
      hconv.eventually ((hclosed A (hF A hA).1).isOpen_compl.mem_nhds hn)
    obtain ⟨M,hM⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,hna⟩ := hfreq M
    exact hM n hn hna
  refine ⟨A,(hF A hA).1,hxA,(hF A hA).2,?_⟩
  intro M
  obtain ⟨n,hn,hna⟩ := hfreq M
  exact ⟨n+N,by omega,hna⟩

theorem closure_compression (P : Set (Set X)) (hP : KNetwork P)
    (shrink : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U)
    (hc : ∀ x : X, {A ∈ closure '' P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable :=
  ⟨closure '' P,closed_network_csStar _ (closure_network P hP shrink)
    (by rintro A ⟨B,_,rfl⟩; exact isClosed_closure),hc⟩

/-- P82: finite closed labels give a compact space of simultaneous codes. -/
theorem compact_label_codes {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, DiscreteTopology (L n)]
    (C : ∀ n, L n → Set K)
    (hclosed : ∀ n j, IsClosed (C n j))
    (hcover : ∀ n x, ∃ j, x ∈ C n j) :
    ∃ E : Set (K × ((n : ℕ) → L n)),
      IsCompact E ∧ IsCompact (Prod.snd '' E) ∧
      (∀ x : K, ∃ s, (x,s) ∈ E) ∧
      ∀ x s, (x,s) ∈ E ↔ ∀ n, x ∈ C n (s n) := by
  classical
  let E : Set (K × ((n : ℕ) → L n)) :=
    ⋂ n : ℕ, ⋃ j : L n, C n j ×ˢ {s | s n = j}
  have hE : IsClosed E := by
    apply isClosed_iInter
    intro n
    apply isClosed_iUnion_of_finite
    intro j
    exact (hclosed n j).prod (isClosed_singleton.preimage (continuous_apply n))
  have heq : ∀ (x : K) (s : (n : ℕ) → L n), (x,s) ∈ E ↔ ∀ n, x ∈ C n (s n) := by
    intro x s
    constructor
    · intro hx n
      obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
      change s n = j at hj'
      exact hj' ▸ hj
    · intro hx
      exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨s n,hx n,rfl⟩
  refine ⟨E,hE.isCompact,hE.isCompact.image continuous_snd,?_,heq⟩
  intro x
  choose s hs using fun n => hcover n x
  exact ⟨s,(heq x s).mpr hs⟩

/-- A code with a common point and local shrinking labels determines a unique
point in a Hausdorff space. -/
theorem code_unique [T2Space X] {P : Type*} (label : P → Set X)
    (s : ℕ → P) (x y : X) (_hx : ∀ n, x ∈ label (s n))
    (hy : ∀ n, y ∈ label (s n))
    (hs : ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, label (s n) ⊆ U) :
    x = y := by
  by_contra h
  obtain ⟨U,V,hU,hV,hxU,hyV,hd⟩ := t2_separation h
  obtain ⟨n,hn⟩ := hs U hU hxU
  exact Set.disjoint_left.mp hd (hn (hy n)) hyV

#print axioms finite_often
#print axioms closure_network
#print axioms closed_network_csStar
#print axioms closure_compression
#print axioms compact_label_codes
#print axioms code_unique
end NetworkCompression
