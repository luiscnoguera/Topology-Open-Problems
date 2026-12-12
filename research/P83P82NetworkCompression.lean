import Mathlib

namespace NetworkCompression
open Set Filter Topology
universe u
variable {X : Type u} [TopologicalSpace X]

def KNetwork (P : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ F : Finset (Set X), (∀ V ∈ F, V ∈ P) ∧
      (∀ V ∈ F, V ⊆ U) ∧ K ⊆ ⋃ V ∈ F, V

def CsStar (P : Set (Set X)) : Prop :=
  ∀ (g : ℕ → X) (x : X), Tendsto g atTop (𝓝 x) →
    ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V ∈ P, x ∈ V ∧ V ⊆ U ∧ ∃ᶠ n in atTop, g n ∈ V

def CFP (P : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ F : Finset (Set X), (∀ V ∈ F, V ∈ P ∧ V ⊆ U) ∧
      ∃ C : Set X → Set X, (∀ V ∈ F, IsClosed (C V) ∧ C V ⊆ K ∩ V) ∧
        K ⊆ ⋃ V ∈ F, C V

/-- Closure of a convergent sequence's tail is retained in some finite cover
member. This is the precise bridge from a closed k-network to a cs*-network. -/
theorem closed_kNetwork_csStar (P : Set (Set X)) (hP : KNetwork P)
    (hc : ∀ V ∈ P, IsClosed V) : CsStar P := by
  classical
  intro g x hg U ho hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg U ho hx)
  let a : ℕ → X := fun n => g (N+n)
  have ha : Tendsto a atTop (𝓝 x) := by
    apply tendsto_nhds.mpr
    intro W hw hxw
    obtain ⟨m,hm⟩ := eventually_atTop.mp (tendsto_nhds.mp hg W hw hxw)
    exact eventually_atTop.mpr ⟨m,fun n hn => hm _ (by omega)⟩
  have hk : IsCompact (insert x (range a)) := ha.isCompact_insert_range
  have hku : insert x (range a) ⊆ U := by
    rintro z (rfl | ⟨n,rfl⟩)
    · exact hx
    · exact hN _ (by omega)
  obtain ⟨F,hF,hFU,hcover⟩ := hP _ hk U ho hku
  have hfreq : ∃ V ∈ F, ∃ᶠ n in atTop, a n ∈ V := by
    by_contra h
    push_neg at h
    have hev : ∀ V ∈ F, ∀ᶠ n in atTop, a n ∉ V := by
      intro V hV
      exact not_frequently.mp (h V hV)
    have hAll : ∀ᶠ n in atTop, ∀ V ∈ F, a n ∉ V :=
      (Filter.eventually_all_finset F).mpr hev
    obtain ⟨m,hm⟩ := eventually_atTop.mp hAll
    obtain ⟨V,hV⟩ := mem_iUnion.mp (hcover (Or.inr ⟨m,rfl⟩))
    obtain ⟨hVF,hmV⟩ := mem_iUnion.mp hV
    exact hm m le_rfl V hVF hmV
  obtain ⟨V,hVF,hfreq⟩ := hfreq
  have hxV : x ∈ V := by
    by_contra hxV
    have hev : ∀ᶠ n in atTop, a n ∉ V := tendsto_nhds.mp ha Vᶜ (hc V (hF V hVF)).isOpen_compl hxV
    exact hfreq hev
  refine ⟨V,hF V hVF,hxV,hFU V hVF,?_⟩
  apply Classical.byContradiction
  intro hf
  obtain ⟨m,hm⟩ := eventually_atTop.mp (not_frequently.mp hf)
  exact hfreq (eventually_atTop.mpr ⟨m,fun n hn => hm _ (by omega)⟩)

/-- The same finite cover becomes a closed labelled refinement on compact K. -/
theorem closed_kNetwork_cfp [T2Space X] (P : Set (Set X)) (hP : KNetwork P)
    (hc : ∀ V ∈ P, IsClosed V) : CFP P := by
  classical
  intro K hk U hu hku
  obtain ⟨F,hF,hFU,hcover⟩ := hP K hk U hu hku
  refine ⟨F,fun V hV => ⟨hF V hV,hFU V hV⟩,fun V => K ∩ V,?_ ,?_⟩
  · intro V hV
    exact ⟨hk.isClosed.inter (hc V (hF V hV)),Subset.rfl⟩
  · intro x hx
    obtain ⟨V,hV⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hVF,hxV⟩ := mem_iUnion.mp hV
    exact mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨hVF,hx,hxV⟩⟩

def PointCountable (P : Set (Set X)) : Prop :=
  ∀ x : X, {V | V ∈ P ∧ x ∈ V}.Countable

def ClosureFamily (P : Set (Set X)) : Set (Set X) := closure '' P

/-- Regular shrinking before taking closures keeps a k-network. The
point-countability condition must be checked on the enlarged family. -/
theorem closure_kNetwork (P : Set (Set X)) (hP : KNetwork P)
    (shrink : ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
      ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U) :
    KNetwork (ClosureFamily P) := by
  classical
  intro K hk U hu hku
  obtain ⟨W,hw,hkw,hwU⟩ := shrink K hk U hu hku
  obtain ⟨F,hF,hFW,hcover⟩ := hP K hk W hw hkw
  refine ⟨F.image closure,?_,?_,?_⟩
  · intro V hV
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hV
    exact ⟨Q,hF Q hQ,rfl⟩
  · intro V hV
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hV
    exact (closure_mono (hFW Q hQ)).trans hwU
  · intro x hx
    obtain ⟨V,hV⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hVF,hxV⟩ := mem_iUnion.mp hV
    exact mem_iUnion.mpr ⟨closure V,mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨V,hVF,rfl⟩,subset_closure hxV⟩⟩

theorem closure_network_transfer [T2Space X] (P : Set (Set X))
    (hP : KNetwork P) (hcount : PointCountable (ClosureFamily P))
    (shrink : ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
      ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U) :
    PointCountable (ClosureFamily P) ∧ CsStar (ClosureFamily P) ∧ CFP (ClosureFamily P) := by
  have hk := closure_kNetwork P hP shrink
  have hc : ∀ V ∈ ClosureFamily P, IsClosed V := by
    rintro V ⟨Q,_,rfl⟩
    exact isClosed_closure
  exact ⟨hcount,closed_kNetwork_csStar _ hk hc,closed_kNetwork_cfp _ hk hc⟩

#print axioms closed_kNetwork_csStar
#print axioms closed_kNetwork_cfp
#print axioms closure_kNetwork
#print axioms closure_network_transfer

/-- Compact-finiteness really gives hereditary closure preservation in a
Frechet space. The sequence property is written out, not an HCP assumption. -/
def CompactFinite (P : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → {V ∈ P | (V ∩ K).Nonempty}.Finite

theorem compactFinite_hcp (P : Set (Set X)) (hP : CompactFinite P)
    (frechet : ∀ (S : Set X) (x : X), x ∈ closure S →
      ∃ g : ℕ → X, (∀ n, g n ∈ S) ∧ Tendsto g atTop (𝓝 x))
    (Q : Set (Set X)) (hQP : Q ⊆ P) (S : Set X → Set X)
    (hS : ∀ V ∈ Q, S V ⊆ V) :
    closure (⋃ V ∈ Q, S V) = ⋃ V ∈ Q, closure (S V) := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨g,hg,ht⟩ := frechet _ x hx
    let K := insert x (range g)
    have hK : IsCompact K := ht.isCompact_insert_range
    let F := (hP K hK).toFinset
    have hfreq : ∃ V ∈ F, V ∈ Q ∧ ∃ᶠ n in atTop, g n ∈ S V := by
      by_contra h
      push_neg at h
      have hev : ∀ V ∈ F, ∀ᶠ n in atTop, ¬ (V ∈ Q ∧ g n ∈ S V) := by
        intro V hV
        by_cases hVQ : V ∈ Q
        · exact (not_frequently.mp (h V hV hVQ)).mono (fun _ hn hboth => hn hboth.2)
        · exact Filter.Eventually.of_forall (fun _ hh => hVQ hh.1)
      have hAll := (Filter.eventually_all_finset F).mpr hev
      obtain ⟨m,hm⟩ := eventually_atTop.mp hAll
      obtain ⟨V,hV⟩ := mem_iUnion.mp (hg m)
      obtain ⟨hVQ,hmS⟩ := mem_iUnion.mp hV
      have hVF : V ∈ F := by
        change V ∈ (hP K hK).toFinset
        rw [Set.Finite.mem_toFinset]
        exact ⟨hQP hVQ,⟨g m,hS V hVQ hmS,Or.inr ⟨m,rfl⟩⟩⟩
      exact hm m le_rfl V hVF ⟨hVQ,hmS⟩
    obtain ⟨V,_,hVQ,hfreq⟩ := hfreq
    have hc : x ∈ closure (S V) := by
      by_contra hn
      have hev : ∀ᶠ n in atTop, g n ∈ (closure (S V))ᶜ :=
        tendsto_nhds.mp ht _ isClosed_closure.isOpen_compl hn
      exact hfreq (hev.mono fun _ hmem hs => hmem (subset_closure hs))
    exact mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨hVQ,hc⟩⟩
  · intro x hx
    obtain ⟨V,hV⟩ := mem_iUnion.mp hx
    obtain ⟨hVQ,hxV⟩ := mem_iUnion.mp hV
    exact closure_mono (fun z hz => mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨hVQ,hz⟩⟩) hxV

/-- Closed maps obstruct closed sets of arbitrary lifts of a nonclosed set.
The sequential-source condition then produces a convergent lift witness
outside the originally selected points. This is not a uniform lifting theorem. -/
theorem closedMap_sequence_obstruction {Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (hf : IsClosedMap f) (A : Set X)
    (hA : ¬ IsClosed (f '' A))
    (sequential : ∀ S : Set X, ¬ IsClosed S →
      ∃ x ∉ S, ∃ g : ℕ → X, (∀ n, g n ∈ S) ∧ Tendsto g atTop (𝓝 x)) :
    ∃ x ∉ A, ∃ g : ℕ → X, (∀ n, g n ∈ A) ∧ Tendsto g atTop (𝓝 x) :=
  sequential A (fun hc => hA (hf A hc))

#print axioms compactFinite_hcp
#print axioms closedMap_sequence_obstruction

end NetworkCompression
