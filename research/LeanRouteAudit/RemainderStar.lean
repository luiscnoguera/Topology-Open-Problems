import Mathlib

open Set Topology
namespace RemainderStar

universe u v w
variable {I : Type u} [LinearOrder I] [Nonempty I]
variable {X : Type v} {K : Type w}

/-- A finite set of witnesses can be pushed past a common cutoff. -/
theorem finite_common_cutoff (V : I → Set K) (hV : Antitone V) (E : Finset (X × K))
    (h : ∀ p ∈ E, ∃ i, p.2 ∉ V i) : ∃ i, ∀ p ∈ E, p.2 ∉ V i := by
  classical
  induction E using Finset.induction with
  | empty =>
      exact ⟨Classical.choice (inferInstance : Nonempty I), by simp⟩
  | @insert p E hp ih =>
      obtain ⟨i, hi⟩ := h p (Finset.mem_insert_self p E)
      obtain ⟨j, hj⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
      refine ⟨max i j, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fun hm => hi (hV (le_max_left i j) hm)
      · exact fun hm => hj q hq (hV (le_max_right i j) hm)

/-- Star of a family at a set, with no topological assumptions folded into the definition. -/
def star (cover : Set (Set (X × K))) (D : Set (X × K)) : Set (X × K) :=
  {p | ∃ U ∈ cover, p ∈ U ∧ (U ∩ D).Nonempty}

/-- Exact finite-star obstruction for the rectangles. The separate topological
steps give the cover and dense set in the chosen compactification. -/
theorem rectangle_star_miss (U : I → Set X) (V : I → Set K)
    (hU : Monotone U) (hV : Antitone V) (point : K) (E : Finset (X × K))
    (hE : ∀ p ∈ E, ∃ i, p.2 ∉ V i) (hProper : ∀ i, ∃ x, x ∉ U i) :
    ∃ x, (x, point) ∉ star
      (insert (univ ×ˢ ({point} : Set K)ᶜ) (range fun i => U i ×ˢ V i))
      (E : Set (X × K)) := by
  obtain ⟨j, hj⟩ := finite_common_cutoff V hV E hE
  obtain ⟨x, hx⟩ := hProper j
  refine ⟨x, ?_⟩
  rintro ⟨W, hW, hp, y, hyW, hyE⟩
  rcases mem_insert_iff.mp hW with rfl | ⟨i, rfl⟩
  · exact hp.2 rfl
  · by_cases hji : j ≤ i
    · exact hj y hyE (hV hji hyW.2)
    · exact hx (hU (le_of_not_ge hji) hp.1)

/-- The finite-star property for every open cover and every dense set. -/
def AbsoluteCountableCompact (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ C : Set (Set T), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
    ∀ D : Set T, Dense D → ∃ E : Finset T, (E : Set T) ⊆ D ∧
      {p | ∃ U ∈ C, p ∈ U ∧ (U ∩ (E : Set T)).Nonempty} = univ

/-- A decreasing open neighborhood chain avoiding the embedded copy has
an actual open-cover / dense-set obstruction, not just a finite model. -/
theorem not_absoluteCountableCompact_of_chain [TopologicalSpace X] [TopologicalSpace K]
    [T1Space K] (e : X → K) (he : Continuous e) (hd : DenseRange e)
    (point : K) (V : I → Set K) (hV : Antitone V) (ho : ∀ i, IsOpen (V i))
    (hp : ∀ i, point ∈ V i) (havoid : ∀ x, ∃ i, e x ∉ closure (V i)) :
    ¬ AbsoluteCountableCompact (X × K) := by
  intro h
  let U : I → Set X := fun i => e ⁻¹' (closure (V i))ᶜ
  let C : Set (Set (X × K)) :=
    insert (univ ×ˢ ({point} : Set K)ᶜ) (range fun i => U i ×ˢ V i)
  let D : Set (X × K) := univ ×ˢ range e
  have hU : Monotone U := fun _ _ hij _ hx => fun hm =>
    hx (closure_mono (hV hij) hm)
  have hO : ∀ W ∈ C, IsOpen W := by
    intro W hW
    rcases mem_insert_iff.mp hW with rfl | ⟨i, rfl⟩
    · exact isOpen_univ.prod isClosed_singleton.isOpen_compl
    · exact (he.isOpen_preimage _ isClosed_closure.isOpen_compl).prod (ho i)
  have hcover : ⋃₀ C = univ := by
    apply eq_univ_of_forall
    rintro ⟨x,y⟩
    by_cases hy : y = point
    · subst y
      obtain ⟨i, hi⟩ := havoid x
      exact mem_sUnion.mpr ⟨U i ×ˢ V i, mem_insert_of_mem _ ⟨i,rfl⟩, hi, hp i⟩
    · exact mem_sUnion.mpr ⟨_, mem_insert _ _, mem_univ _, fun hEq => hy hEq⟩
  have hD : Dense D := dense_univ.prod hd
  obtain ⟨E, hED, hall⟩ := h C hO hcover D hD
  have hE : ∀ p ∈ E, ∃ i, p.2 ∉ V i := by
    intro p hmem
    obtain ⟨x, hx⟩ := (hED hmem).2
    obtain ⟨i, hi⟩ := havoid x
    exact ⟨i, fun hi' => hi (subset_closure (hx.symm ▸ hi'))⟩
  have hProper : ∀ i, ∃ x, x ∉ U i := by
    intro i
    obtain ⟨k, hkV, x, hxe⟩ := hd.inter_open_nonempty (V i) (ho i) ⟨point, hp i⟩
    exact ⟨x, fun hn => hn (subset_closure (hxe.symm ▸ hkV))⟩
  obtain ⟨x, hmiss⟩ := rectangle_star_miss U V hU hV point E hE hProper
  apply hmiss
  change (x, point) ∈ {p | ∃ W ∈ C, p ∈ W ∧ (W ∩ (E : Set (X × K))).Nonempty}
  rw [hall]
  trivial

/-- Closed-set form of countable compactness via descending sequences. -/
def CountableClosedIntersection (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ F : ℕ → Set T, Antitone F → (∀ n, IsClosed (F n)) → (∀ n, (F n).Nonempty) →
    (⋂ n, F n).Nonempty

theorem countableClosedIntersection_prod [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] (hX : CountableClosedIntersection X) :
    CountableClosedIntersection (X × K) := by
  intro F hF hClosed hNE
  let P : ℕ → Set X := fun n => Prod.fst '' F n
  have hP : Antitone P := fun _ _ hij => image_mono (hF hij)
  have hPC : ∀ n, IsClosed (P n) := fun n => isClosedMap_fst_of_compactSpace _ (hClosed n)
  have hPN : ∀ n, (P n).Nonempty := fun n => (hNE n).image _
  obtain ⟨x, hx⟩ := hX P hP hPC hPN
  let G : ℕ → Set K := fun n => (fun y => (x,y)) ⁻¹' F n
  have hG : Antitone G := fun _ _ hij => preimage_mono (hF hij)
  have hGC : ∀ n, IsClosed (G n) := fun n => (hClosed n).preimage
    (continuous_const.prodMk continuous_id)
  have hGN : ∀ n, (G n).Nonempty := by
    intro n
    obtain ⟨⟨a,b⟩, hab, hax⟩ := mem_iInter.mp hx n
    change a = x at hax
    subst a
    exact ⟨b,hab⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    G (fun n => hG (Nat.le_succ n)) hGN (hGC 0).isCompact hGC
  exact ⟨(x,y),mem_iInter.mpr (fun n => mem_iInter.mp hy n)⟩

/-- Every subset of a closed discrete subset is closed. The hereditary
closedness formulation below is equivalent and avoids a discrete subtype API. -/
theorem finite_of_hereditarily_closed {T : Type*} [TopologicalSpace T]
    (hT : CountableClosedIntersection T) (E : Set T)
    (hE : ∀ A : Set T, A ⊆ E → IsClosed A) : E.Finite := by
  classical
  by_contra hi
  let e : ℕ ↪ E := Set.Infinite.natEmbedding E hi
  let g : ℕ → T := fun n => (e n).val
  have hinj : Function.Injective g := fun _ _ eq => e.injective (Subtype.ext eq)
  let F : ℕ → Set T := fun n => g '' Ici n
  have hF : Antitone F := by
    intro n m hnm
    exact image_mono (Ici_subset_Ici.mpr hnm)
  have hc : ∀ n, IsClosed (F n) := by
    intro n
    apply hE
    rintro _ ⟨i,_,rfl⟩
    exact (e i).property
  have hne : ∀ n, (F n).Nonempty := fun n => ⟨g n,n,mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨x,hx⟩ := hT F hF hc hne
  obtain ⟨n,_,hn⟩ := mem_iInter.mp hx 0
  obtain ⟨m,hm,hmg⟩ := mem_iInter.mp hx (n+1)
  have eq := hinj (hmg.trans hn.symm)
  change n+1 ≤ m at hm
  omega

/-- Property (a), with closed discreteness expressed by hereditary closedness. -/
def PropertyA (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ C : Set (Set T), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
    ∀ D : Set T, Dense D → ∃ E : Set T, E ⊆ D ∧
      (∀ A : Set T, A ⊆ E → IsClosed A) ∧
      {p | ∃ U ∈ C, p ∈ U ∧ (U ∩ E).Nonempty} = univ

theorem absoluteCountableCompact_of_propertyA {T : Type*} [TopologicalSpace T]
    (hT : CountableClosedIntersection T) (h : PropertyA T) : AbsoluteCountableCompact T := by
  classical
  intro C hOpen hCover D hd
  obtain ⟨E, hED, hclosed, hstar⟩ := h C hOpen hCover D hd
  let F := (finite_of_hereditarily_closed hT E hclosed).toFinset
  have hF : (F : Set T) = E := Set.Finite.coe_toFinset _
  exact ⟨F, by simpa only [hF] using hED, by simpa only [hF] using hstar⟩

/-- The P50 obstruction on exactly the countably compact subcase used by
the written bridge; beta X can be substituted for K when the chain exists. -/
theorem not_propertyA_of_chain [TopologicalSpace X] [TopologicalSpace K]
    [T1Space K] [CompactSpace K] (hX : CountableClosedIntersection X)
    (e : X → K) (he : Continuous e) (hd : DenseRange e)
    (point : K) (V : I → Set K) (hV : Antitone V) (ho : ∀ i, IsOpen (V i))
    (hp : ∀ i, point ∈ V i) (havoid : ∀ x, ∃ i, e x ∉ closure (V i)) :
    ¬ PropertyA (X × K) := by
  intro hA
  exact not_absoluteCountableCompact_of_chain e he hd point V hV ho hp havoid
    (absoluteCountableCompact_of_propertyA (countableClosedIntersection_prod hX) hA)

#print axioms countableClosedIntersection_prod
#print axioms finite_of_hereditarily_closed
#print axioms absoluteCountableCompact_of_propertyA
#print axioms not_propertyA_of_chain
#print axioms not_absoluteCountableCompact_of_chain
#print axioms finite_common_cutoff
#print axioms rectangle_star_miss
end RemainderStar
