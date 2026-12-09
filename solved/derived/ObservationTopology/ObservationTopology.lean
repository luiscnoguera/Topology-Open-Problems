import Mathlib

/-! Topological observation systems. This is a formal reconstruction of
the classical basis/closure representation of topology. It separates
the test algebra from the realization as a topological space. -/
namespace ObservationTopology
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v}

def ObsClosure (T : Set (Set X)) (A : Set X) : Set X :=
  {x | ∀ U ∈ T, x ∈ U → ∃ y ∈ U, y ∈ A}

def Covers (T : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U ∈ T, x ∈ U

def LocalMeet (T : Set (Set X)) : Prop :=
  ∀ U ∈ T, ∀ V ∈ T, ∀ x ∈ U ∩ V,
    ∃ W ∈ T, x ∈ W ∧ W ⊆ U ∩ V

theorem extensive (T : Set (Set X)) (A : Set X) : A ⊆ ObsClosure T A := by
  intro x hx U _ hxU
  exact ⟨x,hxU,hx⟩

theorem monotone_cl (T : Set (Set X)) : Monotone (ObsClosure T) := by
  intro A B h x hx U hU hxU
  obtain ⟨y,hyU,hyA⟩ := hx U hU hxU
  exact ⟨y,hyU,h hyA⟩

theorem idempotent (T : Set (Set X)) (A : Set X) :
    ObsClosure T (ObsClosure T A) = ObsClosure T A := by
  apply Subset.antisymm _ (extensive T _)
  intro x hx U hU hxU
  obtain ⟨y,hyU,hy⟩ := hx U hU hxU
  exact hy U hU hyU

theorem empty_iff_cover (T : Set (Set X)) :
    ObsClosure T ∅ = ∅ ↔ Covers T := by
  classical
  constructor
  · intro h x
    by_contra hn
    have hx : x ∈ ObsClosure T ∅ := by
      intro U hU hxU
      exact False.elim (hn ⟨U,hU,hxU⟩)
    rw [h] at hx
    exact hx
  · intro h
    apply Subset.antisymm _ (empty_subset _)
    intro x hx
    obtain ⟨U,hU,hxU⟩ := h x
    obtain ⟨y,_,hy⟩ := hx U hU hxU
    exact False.elim hy

theorem union_iff_localMeet (T : Set (Set X)) :
    (∀ A B : Set X, ObsClosure T (A ∪ B) = ObsClosure T A ∪ ObsClosure T B) ↔
    LocalMeet T := by
  classical
  constructor
  · intro hu U hU V hV x hx
    have h1 : x ∉ ObsClosure T Uᶜ := by
      intro h
      obtain ⟨y,hy,hny⟩ := h U hU hx.1
      exact hny hy
    have h2 : x ∉ ObsClosure T Vᶜ := by
      intro h
      obtain ⟨y,hy,hny⟩ := h V hV hx.2
      exact hny hy
    have hn : x ∉ ObsClosure T (Uᶜ ∪ Vᶜ) := by
      rw [hu]
      exact fun h => h.elim h1 h2
    by_contra hb
    apply hn
    intro W hW hxW
    by_contra hh
    apply hb
    refine ⟨W,hW,hxW,?_⟩
    intro y hyW
    refine ⟨?_,?_⟩
    · by_contra hy
      exact hh ⟨y,hyW,Or.inl hy⟩
    · by_contra hy
      exact hh ⟨y,hyW,Or.inr hy⟩
  · intro hm A B
    apply Subset.antisymm
    · intro x hx
      by_cases ha : x ∈ ObsClosure T A
      · exact Or.inl ha
      · right
        intro V hV hxV
        have hw : ∃ U ∈ T, x ∈ U ∧ ∀ y ∈ U, y ∉ A := by
          change ¬ (∀ U ∈ T, x ∈ U → ∃ y ∈ U, y ∈ A) at ha
          push_neg at ha
          exact ha
        obtain ⟨U,hU,hxU,hUA⟩ := hw
        obtain ⟨W,hW,hxW,hsub⟩ := hm U hU V hV x ⟨hxU,hxV⟩
        obtain ⟨y,hyW,hy⟩ := hx W hW hxW
        exact ⟨y,(hsub hyW).2,hy.resolve_left (hUA y (hsub hyW).1)⟩
    · exact union_subset (monotone_cl T subset_union_left)
        (monotone_cl T subset_union_right)

/-- The topology reconstructed directly from covering and local-meet
conditions, without assuming a pre-existing topology on X. -/
def realize (T : Set (Set X)) (hc : Covers T) (hm : LocalMeet T) :
    TopologicalSpace X where
  IsOpen O := ∀ x ∈ O, ∃ U ∈ T, x ∈ U ∧ U ⊆ O
  isOpen_univ := by
    intro x _
    obtain ⟨U,hU,hx⟩ := hc x
    exact ⟨U,hU,hx,subset_univ _⟩
  isOpen_inter := by
    intro A B ha hb x hx
    obtain ⟨U,hU,hxU,hUA⟩ := ha x hx.1
    obtain ⟨V,hV,hxV,hVB⟩ := hb x hx.2
    obtain ⟨W,hW,hxW,hWV⟩ := hm U hU V hV x ⟨hxU,hxV⟩
    exact ⟨W,hW,hxW,fun y hy => ⟨hUA (hWV hy).1,hVB (hWV hy).2⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
    obtain ⟨U,hU,hxU,hUO⟩ := hS O hO x hxO
    exact ⟨U,hU,hxU,hUO.trans (subset_sUnion_of_mem hO)⟩

theorem tests_open (T : Set (Set X)) (hc : Covers T) (hm : LocalMeet T)
    (U : Set X) (hU : U ∈ T) : @IsOpen X (realize T hc hm) U := by
  intro x hx
  exact ⟨U,hU,hx,Subset.rfl⟩

theorem closure_realize (T : Set (Set X)) (hc : Covers T) (hm : LocalMeet T)
    (A : Set X) : @closure X (realize T hc hm) A = ObsClosure T A := by
  letI : TopologicalSpace X := realize T hc hm
  ext x
  constructor
  · intro hx U hU hxU
    exact mem_closure_iff.mp hx U (tests_open T hc hm U hU) hxU
  · intro hx
    apply mem_closure_iff.mpr
    intro O hO hxO
    have hb : ∀ z ∈ O, ∃ U ∈ T, z ∈ U ∧ U ⊆ O := hO
    obtain ⟨U,hU,hxU,hUO⟩ := hb x hxO
    obtain ⟨y,hyU,hyA⟩ := hx U hU hxU
    exact ⟨y,hUO hyU,hyA⟩

section Existing
variable [TopologicalSpace X]

def AllTests (X : Type u) [TopologicalSpace X] : Set (Set X) := {U | IsOpen U}

theorem allTests_cover : Covers (AllTests X) := by
  intro x
  exact ⟨univ,isOpen_univ,mem_univ _⟩

theorem allTests_meet : LocalMeet (AllTests X) := by
  intro U hU V hV x hx
  exact ⟨U∩V,(show IsOpen U from hU).inter hV,hx,Subset.rfl⟩

theorem exact_reconstruction (A : Set X) : ObsClosure (AllTests X) A = closure A := by
  ext x
  exact mem_closure_iff.symm

theorem topology_reconstruction :
    realize (AllTests X) allTests_cover allTests_meet = (inferInstance : TopologicalSpace X) := by
  apply TopologicalSpace.ext
  funext O
  apply propext
  constructor
  · intro h
    have h' : ∀ x ∈ O, ∃ U ∈ AllTests X, x ∈ U ∧ U ⊆ O := h
    have he : O = ⋃₀ {U : Set X | IsOpen U ∧ U ⊆ O} := by
      ext x
      constructor
      · intro hx
        obtain ⟨U,hU,hxU,hUO⟩ := h' x hx
        exact mem_sUnion.mpr ⟨U,⟨hU,hUO⟩,hxU⟩
      · intro hx
        obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
        exact hU.2 hxU
    rw [he]
    exact isOpen_sUnion (fun U hU => hU.1)
  · intro h x hx
    exact ⟨O,h,hx,Subset.rfl⟩

end Existing


/-- Continuity is exactly local lifting of target observations. -/
theorem continuous_iff_test_lift
    (T : Set (Set X)) (hc : Covers T) (hm : LocalMeet T)
    (S : Set (Set Y)) (hd : Covers S) (hn : LocalMeet S) (f : X → Y) :
    @Continuous X Y (realize T hc hm) (realize S hd hn) f ↔
      ∀ x : X, ∀ V ∈ S, f x ∈ V →
        ∃ U ∈ T, x ∈ U ∧ ∀ y ∈ U, f y ∈ V := by
  letI : TopologicalSpace X := realize T hc hm
  letI : TopologicalSpace Y := realize S hd hn
  constructor
  · intro h x V hV hx
    have ho := (tests_open S hd hn V hV).preimage h
    have hh : ∀ z ∈ f ⁻¹' V, ∃ U ∈ T, z ∈ U ∧ U ⊆ f ⁻¹' V := ho
    exact hh x hx
  · intro h
    apply continuous_def.mpr
    intro V hV
    have hv : ∀ z ∈ V, ∃ W ∈ S, z ∈ W ∧ W ⊆ V := hV
    intro x hx
    obtain ⟨W,hW,hxW,hWV⟩ := hv (f x) hx
    obtain ⟨U,hU,hxU,hUW⟩ := h x W hW hxW
    exact ⟨U,hU,hxU,fun y hy => hWV (hUW y hy)⟩

/-- Compactness means that any assignment of a local observation to each
point of K has a finite set of witnesses covering K. -/
def FiniteLocalTests (T : Set (Set X)) (K : Set X) : Prop :=
  ∀ V : K → Set X, (∀ x : K, V x ∈ T) → (∀ x : K, x.val ∈ V x) →
    ∃ F : Finset K, K ⊆ ⋃ x ∈ F, V x

theorem compact_iff_local_tests (T : Set (Set X)) (hc : Covers T)
    (hm : LocalMeet T) (K : Set X) :
    @IsCompact X (realize T hc hm) K ↔ FiniteLocalTests T K := by
  classical
  letI : TopologicalSpace X := realize T hc hm
  constructor
  · intro h V hV hx
    apply h.elim_finite_subcover V (fun x => tests_open T hc hm _ (hV x))
    intro x hxK
    exact mem_iUnion.mpr ⟨⟨x,hxK⟩,hx ⟨x,hxK⟩⟩
  · intro h
    apply isCompact_iff_finite_subcover.mpr
    intro I U ho hcov
    have hw (x : K) : ∃ i : I, ∃ V ∈ T, x.val ∈ V ∧ V ⊆ U i := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov x.property)
      have hh : ∀ y ∈ U i, ∃ W ∈ T, y ∈ W ∧ W ⊆ U i := ho i
      obtain ⟨V,hV,hx,hVU⟩ := hh x.val hi
      exact ⟨i,V,hV,hx,hVU⟩
    choose i V hVT hxV hsub using hw
    obtain ⟨F,hF⟩ := h V hVT hxV
    refine ⟨F.image i,?_⟩
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨haF,hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨i a,mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨a,haF,rfl⟩,hsub a hxa⟩⟩

#print axioms continuous_iff_test_lift
#print axioms compact_iff_local_tests


section Limitation
variable [TopologicalSpace X] [T1Space X]

/-- A single existential relation cannot represent ordinary closure
on a nondiscrete T1 space. The universal neighborhood quantifier is
essential; otherwise closure would preserve arbitrary unions. -/
theorem single_witness_closure_forces_all_closed
    (R : X → X → Prop)
    (h : ∀ A : Set X, closure A = {x | ∃ y ∈ A, R x y}) :
    ∀ A : Set X, IsClosed A := by
  intro A
  apply closure_subset_iff_isClosed.mp
  intro x hx
  rw [h A] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  have hs : x ∈ closure ({y} : Set X) := by
    rw [h]
    exact ⟨y,mem_singleton y,hxy⟩
  rw [isClosed_singleton.closure_eq] at hs
  have he : x = y := hs
  rwa [he]

end Limitation
#print axioms single_witness_closure_forces_all_closed

#print axioms empty_iff_cover
#print axioms union_iff_localMeet
#print axioms idempotent
#print axioms closure_realize
#print axioms exact_reconstruction
#print axioms topology_reconstruction
end ObservationTopology
