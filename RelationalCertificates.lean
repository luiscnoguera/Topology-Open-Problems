import Mathlib

/-! Relational certificate calculus: saturation, composition, finite
obstructions, and transfer from a dense countably compact source.
Application to star-covering questions P34/P35, chapter 2. -/
namespace RelationalCertificates
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

def Sat (R : A → B → Prop) (S : Set B) : Set A :=
  {x | ∃ y ∈ S, R x y}

def Comp (R : A → B → Prop) (T : B → C → Prop) : A → C → Prop :=
  fun x z => ∃ y, R x y ∧ T y z

theorem sat_mono (R : A → B → Prop) {S T : Set B} (h : S ⊆ T) :
    Sat R S ⊆ Sat R T := by
  rintro x ⟨y,hy,hr⟩
  exact ⟨y,h hy,hr⟩

theorem sat_comp (R : A → B → Prop) (T : B → C → Prop) (S : Set C) :
    Sat R (Sat T S) = Sat (Comp R T) S := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,ht⟩,hr⟩
    exact ⟨z,hz,y,hr,ht⟩
  · rintro ⟨z,hz,y,hr,ht⟩
    exact ⟨y,⟨z,hz,ht⟩,hr⟩

def FiniteDom (R : A → A → Prop) : Prop :=
  ∃ F : Finset A, ∀ x : A, ∃ y ∈ F, R x y

theorem dom_transfer (R : A → A → Prop) (T : B → B → Prop)
    (f : A → B) (hf : Function.Surjective f)
    (hsim : ∀ x y, R x y → T (f x) (f y)) :
    FiniteDom R → FiniteDom T := by
  classical
  rintro ⟨F,hF⟩
  refine ⟨F.image f,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,hb,hr⟩ := hF a
  exact ⟨f b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,hsim a b hr⟩

theorem dom_product (R : A → A → Prop) (T : B → B → Prop)
    (hR : FiniteDom R) (hT : FiniteDom T) :
    FiniteDom (fun x y : A × B => R x.1 y.1 ∧ T x.2 y.2) := by
  obtain ⟨F,hF⟩ := hR
  obtain ⟨G,hG⟩ := hT
  refine ⟨F ×ˢ G,?_⟩
  intro x
  obtain ⟨a,ha,hra⟩ := hF x.1
  obtain ⟨b,hb,hrb⟩ := hG x.2
  exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,hra,hrb⟩

/-- Failure of finite domination produces an ordered infinite obstruction.
The converse need not hold for general nontransitive relations. -/
theorem infinite_obstruction (R : A → A → Prop) (h : ¬ FiniteDom R) :
    ∃ s : ℕ → A, ∀ i j : ℕ, i < j → ¬ R (s j) (s i) := by
  classical
  unfold FiniteDom at h
  push_neg at h
  choose pick hp using h
  let F : ℕ → Finset A := Nat.rec ∅ (fun _ f => insert (pick f) f)
  let s : ℕ → A := fun n => pick (F n)
  have hs (n : ℕ) : F (n+1) = insert (s n) (F n) := rfl
  have hmem (i j : ℕ) (hij : i < j) : s i ∈ F j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hs]
      by_cases he : i = j
      · subst i
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (by omega))
  exact ⟨s,fun i j hij => hp (F j) (s i) (hmem i j hij)⟩

section Topological
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def OpenCover (U : Set (Set X)) : Prop :=
  (∀ V ∈ U, IsOpen V) ∧ (∀ x : X, ∃ V ∈ U, x ∈ V)

def CoverRel (U : Set (Set X)) (x y : X) : Prop :=
  ∃ V ∈ U, x ∈ V ∧ y ∈ V

def CountCompact (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ U : ℕ → Set Y, (∀ n, IsOpen (U n)) →
    (∀ y : Y, ∃ n, y ∈ U n) →
    ∃ F : Finset ℕ, ∀ y : Y, ∃ n ∈ F, y ∈ U n

def TailCluster (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ s : ℕ → Y, ∃ y : Y, ∀ U : Set Y, IsOpen U → y ∈ U →
    ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ s k ∈ U

theorem countCompact_tailCluster (hc : CountCompact Y) : TailCluster Y := by
  classical
  intro s
  let C : ℕ → Set Y := fun n => closure {y | ∃ k : ℕ, n ≤ k ∧ s k = y}
  have hcommon : ∃ y : Y, ∀ n, y ∈ C n := by
    by_contra h
    push_neg at h
    obtain ⟨F,hF⟩ := hc (fun n => (C n)ᶜ)
      (fun _ => isClosed_closure.isOpen_compl) h
    let N := F.sup id
    obtain ⟨n,hn,hnc⟩ := hF (s N)
    have hle : n ≤ N := Finset.le_sup (f := id) hn
    exact hnc (subset_closure ⟨N,hle,rfl⟩)
  obtain ⟨y,hy⟩ := hcommon
  refine ⟨y,?_⟩
  intro U hU hyU n
  obtain ⟨z,hzU,hz⟩ := mem_closure_iff.mp (hy n) U hU hyU
  obtain ⟨k,hk,rfl⟩ := hz
  exact ⟨k,hk,hzU⟩

theorem cluster_star_dom (f : Y → X) (hf : Continuous f)
    (hc : TailCluster Y) (U : Set (Set X)) (hU : OpenCover U) :
    FiniteDom (fun a b : Y => CoverRel U (f a) (f b)) := by
  classical
  by_contra h
  obtain ⟨s,hs⟩ := infinite_obstruction _ h
  obtain ⟨y,hy⟩ := hc s
  obtain ⟨V,hVU,hyV⟩ := hU.2 (f y)
  have hO : IsOpen (f ⁻¹' V) := (hU.1 V hVU).preimage hf
  obtain ⟨i,_,hi⟩ := hy (f ⁻¹' V) hO hyV 0
  obtain ⟨j,hj,hjV⟩ := hy (f ⁻¹' V) hO hyV (i+1)
  exact hs i j (by omega) ⟨V,hVU,hjV,hi⟩

/-- Density adds one saturation step to finite domination of the source. -/
theorem dense_countCompact_two_star (f : Y → X) (hf : Continuous f)
    (hd : DenseRange f) (hc : CountCompact Y)
    (U : Set (Set X)) (hU : OpenCover U) :
    FiniteDom (Comp (CoverRel U) (CoverRel U)) := by
  classical
  obtain ⟨E,hE⟩ := cluster_star_dom f hf (countCompact_tailCluster hc) U hU
  refine ⟨E.image f,?_⟩
  intro x
  obtain ⟨V,hV,hxV⟩ := hU.2 x
  obtain ⟨z,hzV,hzR⟩ := mem_closure_iff.mp (hd x) V (hU.1 V hV) hxV
  obtain ⟨y,rfl⟩ := hzR
  obtain ⟨e,he,hye⟩ := hE y
  exact ⟨f e,Finset.mem_image.mpr ⟨e,he,rfl⟩,f y,⟨V,hV,hxV,hzV⟩,hye⟩

/-- A concrete obstruction to two-star compactness: pairwise disjoint
nonempty open first stars. This does NOT imply local finiteness. -/
theorem star_packing (U : Set (Set X)) (hU : OpenCover U)
    (h : ¬ FiniteDom (Comp (CoverRel U) (CoverRel U))) :
    ∃ s : ℕ → X,
      (∀ n, IsOpen {x | CoverRel U x (s n)}) ∧
      (∀ n, s n ∈ {x | CoverRel U x (s n)}) ∧
      ∀ i j, i < j → Disjoint {x | CoverRel U x (s i)} {x | CoverRel U x (s j)} := by
  obtain ⟨s,hs⟩ := infinite_obstruction _ h
  refine ⟨s,?_,?_,?_⟩
  · intro n
    have he : {x | CoverRel U x (s n)} =
        ⋃ V : {V : Set X // V ∈ U ∧ s n ∈ V}, V.val := by
      ext x
      constructor
      · rintro ⟨V,hV,hx,hn⟩
        exact mem_iUnion.mpr ⟨⟨V,hV,hn⟩,hx⟩
      · intro hx
        obtain ⟨V,hxV⟩ := mem_iUnion.mp hx
        exact ⟨V.val,V.property.1,hxV,V.property.2⟩
    rw [he]
    exact isOpen_iUnion (fun V => hU.1 V.val V.property.1)
  · intro n
    obtain ⟨V,hV,hx⟩ := hU.2 (s n)
    exact ⟨V,hV,hx,hx⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨V,hV,hxV,hjV⟩ := hxj
    exact hs i j hij ⟨x,⟨V,hV,hjV,hxV⟩,hxi⟩

end Topological
#print axioms sat_comp
#print axioms dom_transfer
#print axioms dom_product
#print axioms infinite_obstruction
#print axioms countCompact_tailCluster
#print axioms dense_countCompact_two_star
#print axioms star_packing
end RelationalCertificates
