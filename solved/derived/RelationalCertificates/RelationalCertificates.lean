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


namespace MinimalRectangles
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]

def Anti (M : Set (A × B)) : Prop :=
  ∀ p∈M, ∀ q∈M, p.1 ≤ q.1 → p.2 ≤ q.2 → p=q

def Compat (p q : A × B) : Prop :=
  (p.1≤q.1 ∨ q.1≤p.1) ∧ (p.2≤q.2 ∨ q.2≤p.2)

/-- For an antichain of pairs, each coordinate slice is an antichain
in the remaining coordinate. -/
theorem slice_countable (M : Set (A × B)) (hM : Anti M)
    (hB : ∀ T : Set B, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (a : A) : {p ∈ M | p.1=a}.Countable := by
  let T : Set B := {b | (a,b)∈M}
  have ht : T.Countable := hB T (by
    intro x hx y hy hxy
    exact congrArg Prod.snd (hM (a,x) hx (a,y) hy le_rfl hxy))
  have he : {p ∈ M | p.1=a} = (fun b => (a,b)) '' T := by
    ext p
    constructor
    · rintro ⟨hp,he⟩
      refine ⟨p.2,?_,Prod.ext he.symm rfl⟩
      change (a,p.2)∈M
      rw [← he]
      exact hp
    · rintro ⟨b,hb,rfl⟩
      exact ⟨hb,rfl⟩
  rw [he]
  exact ht.image _

theorem slice_countable_snd (M : Set (A × B)) (hM : Anti M)
    (hA : ∀ T : Set A, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (b : B) : {p ∈ M | p.2=b}.Countable := by
  let T : Set A := {a | (a,b)∈M}
  have ht : T.Countable := hA T (by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hM (x,b) hx (y,b) hy hxy le_rfl))
  have he : {p ∈ M | p.2=b} = (fun a => (a,b)) '' T := by
    ext p
    constructor
    · rintro ⟨hp,he⟩
      refine ⟨p.1,?_,Prod.ext rfl he.symm⟩
      change (p.1,b)∈M
      rw [← he]
      exact hp
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha,rfl⟩
  rw [he]
  exact ht.image _

/-- Gruenhage's two-coordinate argument, expressed without trees:
countable lower cones and countable antichains force every
compatibility star of an antichain of pairs to be countable. -/
theorem compatible_neighbors_countable (M : Set (A × B)) (hM : Anti M)
    (hA : ∀ T : Set A, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (hB : ∀ T : Set B, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (hloA : ∀ a : A, (Iic a).Countable)
    (hloB : ∀ b : B, (Iic b).Countable)
    (p : A × B) (hp : p∈M) :
    {q ∈ M | Compat p q}.Countable := by
  letI : Countable (Iic p.1) := (hloA p.1).to_subtype
  letI : Countable (Iic p.2) := (hloB p.2).to_subtype
  let L : Set (A × B) := ⋃ a : Iic p.1, {q ∈ M | q.1=a.val}
  let R : Set (A × B) := ⋃ b : Iic p.2, {q ∈ M | q.2=b.val}
  have hL : L.Countable := Set.countable_iUnion (fun a => slice_countable M hM hB a.val)
  have hR : R.Countable := Set.countable_iUnion (fun b => slice_countable_snd M hM hA b.val)
  apply (hL.union hR).mono
  rintro q ⟨hq,hc⟩
  by_cases ha : q.1≤p.1
  · exact Or.inl (mem_iUnion.mpr ⟨⟨q.1,ha⟩,hq,rfl⟩)
  · have hb : q.2≤p.2 := by
      rcases hc.2 with hb | hb
      · have he := hM p hp q hq (hc.1.resolve_right ha) hb
        exact False.elim (ha (he ▸ le_rfl))
      · exact hb
    exact Or.inr (mem_iUnion.mpr ⟨⟨q.2,hb⟩,hq,rfl⟩)

def Minimal (P : A × B → Prop) : Set (A × B) :=
  {p | P p ∧ ∀ q, P q → q.1≤p.1 → q.2≤p.2 → q=p}

theorem minimal_anti (P : A × B → Prop) : Anti (Minimal P) := by
  intro p hp q hq ha hb
  exact hq.2 p hp.1 ha hb

theorem minimal_below (P : A × B → Prop)
    (hw : WellFounded (fun q p : A × B => q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p))
    (p : A × B) (hp : P p) :
    ∃ q∈Minimal P, q.1≤p.1 ∧ q.2≤p.2 := by
  induction p using hw.induction with
  | h p ih =>
    by_cases h : p∈Minimal P
    · exact ⟨p,h,le_rfl,le_rfl⟩
    · have hn : ∃ q, P q ∧ q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p := by
        by_contra hn
        apply h
        refine ⟨hp,?_⟩
        intro q hq ha hb
        by_contra hne
        exact hn ⟨q,hq,ha,hb,hne⟩
      obtain ⟨q,hq,ha,hb,hne⟩ := hn
      obtain ⟨z,hz,hza,hzb⟩ := ih q ⟨ha,hb,hne⟩ hq
      exact ⟨z,hz,hza.trans ha,hzb.trans hb⟩

section Topology
universe w z
variable {X : Type w} {Y : Type z} [TopologicalSpace X] [TopologicalSpace Y]

/-- Minimal admissible rectangles cover an open region and their
intersection stars are countable. The basis properties are explicit. -/
theorem star_countable_rectangle_refinement
    (U : A → Set X) (V : B → Set Y)
    (hU : ∀ a, IsOpen (U a)) (hV : ∀ b, IsOpen (V b))
    (hmU : ∀ a b, a≤b → U b⊆U a)
    (hmV : ∀ a b, a≤b → V b⊆V a)
    (hcU : ∀ a b, (U a∩U b).Nonempty → a≤b ∨ b≤a)
    (hcV : ∀ a b, (V a∩V b).Nonempty → a≤b ∨ b≤a)
    (hA : ∀ T : Set A, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (hB : ∀ T : Set B, (∀ x∈T, ∀ y∈T, x≤y → x=y) → T.Countable)
    (hloA : ∀ a : A, (Iic a).Countable)
    (hloB : ∀ b : B, (Iic b).Countable)
    (hw : WellFounded (fun q p : A × B => q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p))
    (W : Set (Set (X × Y)))
    (hb : ∀ x ∈ ⋃₀ W, ∃ p : A × B, x∈U p.1 ×ˢ V p.2 ∧
      ∃ O∈W, U p.1 ×ˢ V p.2 ⊆ O) :
    ∃ M : Set (A × B),
      (∀ p∈M, IsOpen (U p.1 ×ˢ V p.2) ∧ ∃ O∈W, U p.1 ×ˢ V p.2⊆O) ∧
      (∀ x ∈ ⋃₀ W, ∃ p∈M, x∈U p.1 ×ˢ V p.2) ∧
      ∀ p∈M, {q∈M | ((U p.1 ×ˢ V p.2) ∩ (U q.1 ×ˢ V q.2)).Nonempty}.Countable := by
  let P (p : A × B) : Prop := ∃ O∈W, U p.1 ×ˢ V p.2⊆O
  let M := Minimal P
  refine ⟨M,?_,?_,?_⟩
  · intro p hp
    exact ⟨(hU p.1).prod (hV p.2),hp.1⟩
  · intro x hx
    obtain ⟨p,hxp,hp⟩ := hb x hx
    obtain ⟨q,hq,ha,hb⟩ := minimal_below P hw p hp
    exact ⟨q,hq,hmU _ _ ha hxp.1,hmV _ _ hb hxp.2⟩
  · intro p hp
    apply (compatible_neighbors_countable M (minimal_anti P) hA hB hloA hloB p hp).mono
    rintro q ⟨hq,x,hx⟩
    exact ⟨hq,hcU _ _ ⟨x.1,hx.1.1,hx.2.1⟩,hcV _ _ ⟨x.2,hx.1.2,hx.2.2⟩⟩

end Topology
#print axioms slice_countable
#print axioms slice_countable_snd
#print axioms compatible_neighbors_countable
#print axioms minimal_below
#print axioms star_countable_rectangle_refinement
end MinimalRectangles


namespace RelationalCertificates
open Set Topology
section FeebleTransfer
universe w
variable {X : Type w} [TopologicalSpace X]

def Feeble (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
    (∀ x : X, ∃ n, x∈U n) →
    ∃ F : Finset ℕ, Dense (⋃ n∈F, U n)

def OpenTailCluster (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ V : ℕ → Set X, (∀ n, IsOpen (V n)) →
    (∀ n, (V n).Nonempty) →
    ∃ x : X, ∀ O : Set X, IsOpen O → x∈O →
      ∀ N : ℕ, ∃ n ≥ N, (O∩V n).Nonempty

theorem feeble_of_openTailCluster (h : OpenTailCluster X) : Feeble X := by
  classical
  intro U hU hcov
  by_contra hn
  have hW (n : ℕ) : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      Disjoint V (⋃ i∈Finset.range (n+1), U i) := by
    have hnd : ¬ Dense (⋃ i∈Finset.range (n+1), U i) :=
      fun hd => hn ⟨Finset.range (n+1),hd⟩
    have hex : ∃ x : X, x∉closure (⋃ i∈Finset.range (n+1), U i) := by
      by_contra hh
      apply hnd
      intro x
      by_contra hx
      exact hh ⟨x,hx⟩
    obtain ⟨x,hx⟩ := hex
    refine ⟨(closure (⋃ i∈Finset.range (n+1), U i))ᶜ,
      isClosed_closure.isOpen_compl,⟨x,hx⟩,?_⟩
    exact Set.disjoint_left.mpr (fun _ hv hu => hv (subset_closure hu))
  choose V hV hnV hdV using hW
  obtain ⟨x,hx⟩ := h V hV hnV
  obtain ⟨i,hi⟩ := hcov x
  obtain ⟨n,hn,⟨z,hzu,hzv⟩⟩ := hx (U i) (hU i) hi i
  exact Set.disjoint_left.mp (hdV n) hzv
    (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hzu⟩⟩)

theorem openTailCluster_of_feeble (h : Feeble X) : OpenTailCluster X := by
  classical
  intro V hV hne
  by_contra hn
  let T : ℕ → Set X := fun n => ⋃ i : ℕ, ⋃ (_h : n ≤ i), V i
  let U : ℕ → Set X := fun n => (closure (T n))ᶜ
  have hcov : ∀ x : X, ∃ n, x∈U n := by
    intro x
    by_contra hh
    apply hn
    refine ⟨x,?_⟩
    intro O hO hx N
    have hc : x∈closure (T N) := by
      by_contra hnot
      exact hh ⟨N,hnot⟩
    obtain ⟨z,hzO,hzT⟩ := mem_closure_iff.mp hc O hO hx
    obtain ⟨n,hnz⟩ := mem_iUnion.mp hzT
    obtain ⟨hle,hzV⟩ := mem_iUnion.mp hnz
    exact ⟨n,hle,z,hzO,hzV⟩
  obtain ⟨F,hF⟩ := h U (fun _ => isClosed_closure.isOpen_compl) hcov
  let N := F.sup id
  obtain ⟨x,hx⟩ := hne N
  obtain ⟨z,hzV,hzU⟩ := mem_closure_iff.mp (hF x) (V N) (hV N) hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzU
  obtain ⟨hiF,hzi⟩ := mem_iUnion.mp hi
  have hle : i≤N := Finset.le_sup (f:=id) hiF
  exact hzi (subset_closure (mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨hle,hzV⟩⟩))

theorem feeble_iff_openTailCluster : Feeble X ↔ OpenTailCluster X :=
  ⟨openTailCluster_of_feeble,feeble_of_openTailCluster⟩

theorem coverRel_open (U : Set (Set X)) (hU : OpenCover U) (y : X) :
    IsOpen {x | CoverRel U x y} := by
  have he : {x | CoverRel U x y} =
      ⋃ V : {V : Set X // V∈U ∧ y∈V}, V.val := by
    ext x
    constructor
    · rintro ⟨V,hV,hx,hy⟩
      exact mem_iUnion.mpr ⟨⟨V,hV,hy⟩,hx⟩
    · intro hx
      obtain ⟨V,hxV⟩ := mem_iUnion.mp hx
      exact ⟨V.val,V.property.1,hxV,V.property.2⟩
  rw [he]
  exact isOpen_iUnion (fun V => hU.1 V.val V.property.1)

theorem feeble_countable_stars_two_star (h : Feeble X)
    (U : Set (Set X)) (hU : OpenCover U) (d : ℕ → X)
    (hd : ∀ x : X, ∃ n, CoverRel U x (d n)) :
    FiniteDom (Comp (CoverRel U) (CoverRel U)) := by
  classical
  let V : ℕ → Set X := fun n => {x | CoverRel U x (d n)}
  obtain ⟨F,hF⟩ := h V (fun n => coverRel_open U hU (d n)) hd
  refine ⟨F.image d,?_⟩
  intro x
  obtain ⟨O,hO,hx⟩ := hU.2 x
  obtain ⟨z,hz,hzF⟩ := mem_closure_iff.mp (hF x) O (hU.1 O hO) hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hzF
  obtain ⟨hnF,hnz⟩ := mem_iUnion.mp hn
  exact ⟨d n,Finset.mem_image.mpr ⟨n,hnF,rfl⟩,
    z,⟨O,hO,hx,hz⟩,hnz⟩

theorem feeble_dense_sequence_two_star (h : Feeble X)
    (d : ℕ → X) (hd : DenseRange d)
    (U : Set (Set X)) (hU : OpenCover U) :
    FiniteDom (Comp (CoverRel U) (CoverRel U)) := by
  apply feeble_countable_stars_two_star h U hU d
  intro x
  obtain ⟨O,hO,hx⟩ := hU.2 x
  obtain ⟨z,hz,hzr⟩ := mem_closure_iff.mp (hd x) O (hU.1 O hO) hx
  obtain ⟨n,rfl⟩ := hzr
  exact ⟨n,O,hO,hx,hz⟩

end FeebleTransfer
#print axioms feeble_of_openTailCluster
#print axioms openTailCluster_of_feeble
#print axioms feeble_iff_openTailCluster
#print axioms feeble_countable_stars_two_star
#print axioms feeble_dense_sequence_two_star
end RelationalCertificates


namespace StarComponents
open Set
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {I : Type u} {X : Type v}

def Ball (R : I → I → Prop) (i : I) : ℕ → Set I
  | 0 => {i}
  | n+1 => Ball R i n ∪ {j | ∃ k∈Ball R i n, R k j}

def Component (R : I → I → Prop) (i : I) : Set I :=
  ⋃ n, Ball R i n

theorem ball_countable (R : I → I → Prop)
    (h : ∀ i, ({j | R i j} : Set I).Countable) (i : I) (n : ℕ) :
    (Ball R i n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton i
  | succ n ih =>
    letI : Countable (Ball R i n) := ih.to_subtype
    have he : {j | ∃ k∈Ball R i n, R k j} =
        ⋃ k : Ball R i n, {j | R k.val j} := by
      ext j
      constructor
      · rintro ⟨k,hk,hkj⟩
        exact mem_iUnion.mpr ⟨⟨k,hk⟩,hkj⟩
      · intro hj
        obtain ⟨k,hkj⟩ := mem_iUnion.mp hj
        exact ⟨k.val,k.property,hkj⟩
    change (Ball R i n ∪ {j | ∃ k∈Ball R i n, R k j}).Countable
    rw [he]
    exact ih.union (Set.countable_iUnion (fun k => h k.val))

theorem component_countable (R : I → I → Prop)
    (h : ∀ i, ({j | R i j} : Set I).Countable) (i : I) :
    (Component R i).Countable :=
  Set.countable_iUnion (ball_countable R h i)

theorem component_self (R : I → I → Prop) (i : I) :
    i∈Component R i :=
  mem_iUnion.mpr ⟨0,by simp [Ball]⟩

theorem component_step (R : I → I → Prop) {i j k : I}
    (hj : j∈Component R i) (hjk : R j k) : k∈Component R i := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨n+1,Or.inr ⟨j,hn,hjk⟩⟩

theorem component_trans (R : I → I → Prop) {i j k : I}
    (hj : j∈Component R i) (hk : k∈Component R j) :
    k∈Component R i := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hk
  have h : ∀ m, Ball R j m ⊆ Component R i := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have he : a=j := ha
      simpa [he] using hj
    | succ m ih =>
      intro a ha
      rcases ha with ha | ⟨b,hb,hba⟩
      · exact ih ha
      · exact component_step R (ih hb) hba
  exact h n hn

theorem component_symm (R : I → I → Prop) (hs : Symmetric R)
    {i j : I} (hj : j∈Component R i) : i∈Component R j := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hj
  have h : ∀ m, ∀ a∈Ball R i m, i∈Component R a := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have he : a=i := ha
      rw [he]
      exact component_self R i
    | succ m ih =>
      intro a ha
      rcases ha with ha | ⟨b,hb,hba⟩
      · exact ih a ha
      · exact component_trans R (component_step R (component_self R a) (hs hba)) (ih b hb)
  exact h n j hn

section Topological
variable [TopologicalSpace X]
def MeetRel (U : I → Set X) (i j : I) : Prop := (U i ∩ U j).Nonempty
def Block (U : I → Set X) (i : I) : Set X :=
  ⋃ j : Component (MeetRel U) i, U j.val

theorem block_open (U : I → Set X) (hU : ∀ i, IsOpen (U i)) (i : I) :
    IsOpen (Block U i) :=
  isOpen_iUnion (fun j => hU j.val)

omit [TopologicalSpace X] in
theorem block_contains (U : I → Set X) (i : I) :
    U i ⊆ Block U i := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨i,component_self _ i⟩,hx⟩

omit [TopologicalSpace X] in
theorem block_eq_of_meet (U : I → Set X) {i j : I}
    (h : (Block U i ∩ Block U j).Nonempty) :
    Block U i = Block U j := by
  obtain ⟨x,hxi,hxj⟩ := h
  obtain ⟨a,ha⟩ := mem_iUnion.mp hxi
  obtain ⟨b,hb⟩ := mem_iUnion.mp hxj
  have hs : Symmetric (MeetRel U) := by
    intro a b h
    obtain ⟨x,hxa,hxb⟩ := h
    exact ⟨x,hxb,hxa⟩
  have hj : j∈Component (MeetRel U) i :=
    component_trans _ (component_step _ a.property ⟨x,ha,hb⟩)
      (component_symm _ hs b.property)
  have hi := component_symm _ hs hj
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨k.val,component_trans _ hi k.property⟩,hk⟩
  · intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨k.val,component_trans _ hj k.property⟩,hk⟩

theorem block_closed (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x∈U i) (i : I) :
    IsClosed (Block U i) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨j,hj⟩ := hc x
  apply Filter.mem_of_superset ((hU j).mem_nhds hj)
  intro y hy hyi
  have h := block_eq_of_meet U ⟨y,hyi,block_contains U j hy⟩
  exact hx (h ▸ block_contains U j hj)

omit [TopologicalSpace X] in
theorem block_countable_cover (U : I → Set X)
    (h : ∀ i, ({j | (U i ∩ U j).Nonempty} : Set I).Countable) (i : I) :
    (Component (MeetRel U) i).Countable :=
  component_countable _ h i

end Topological
#print axioms component_countable
#print axioms component_trans
#print axioms component_symm
#print axioms block_eq_of_meet
#print axioms block_closed
#print axioms block_countable_cover
end StarComponents


/-! A relation-independent compactness principle: finite certificates
for impossible collections of constraints, dual to finite covers. -/
namespace ConstraintCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {X : Type u} {I : Type v} {J : Type w}

def FiniteRealizable (K : Set X) (C : I → Set X) : Prop :=
  ∀ F : Finset I, ∃ x ∈ K, ∀ i ∈ F, x ∈ C i

def Realizable (K : Set X) (C : I → Set X) : Prop :=
  ∃ x ∈ K, ∀ i, x ∈ C i

def Compressed (K : Set X) (C : I → Set X) : Prop :=
  FiniteRealizable K C → Realizable K C

theorem compressed_iff_finite_obstruction (K : Set X) (C : I → Set X) :
    Compressed K C ↔ (¬ Realizable K C → ¬ FiniteRealizable K C) := by
  exact ⟨fun h hn hf => hn (h hf), fun h hf => by
    by_contra hn
    exact h hn hf⟩

theorem finiteRealizable_reindex (K : Set X) (C : I → Set X)
    (f : J → I) (h : FiniteRealizable K C) : FiniteRealizable K (C ∘ f) := by
  classical
  intro F
  obtain ⟨x,hx,hC⟩ := h (F.image f)
  exact ⟨x,hx,fun j hj => hC (f j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)⟩

section Topological
variable [TopologicalSpace X]

theorem compact_compressed (K : Set X) (hK : IsCompact K)
    (C : I → Set X) (hC : ∀ i, IsClosed (C i)) : Compressed K C := by
  classical
  intro hf
  by_contra hn
  have hcov : K ⊆ ⋃ i, (C i)ᶜ := by
    intro x hx
    by_contra h
    apply hn
    refine ⟨x,hx,?_⟩
    intro i
    by_contra hi
    exact h (mem_iUnion.mpr ⟨i,hi⟩)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun i => (C i)ᶜ)
    (fun i => (hC i).isOpen_compl) hcov
  obtain ⟨x,hx,hxC⟩ := hf F
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hiF,hxi⟩ := mem_iUnion.mp hi
  exact hxi (hxC i hiF)

/-- Compactness is exactly the ability to realize every finitely
realizable family of closed constraints. -/
theorem compact_iff_compressed (K : Set X) :
    IsCompact K ↔ ∀ C : Set (Set X), (∀ A∈C, IsClosed A) →
      Compressed K (fun A : C => A.val) := by
  constructor
  · intro h C hC
    exact compact_compressed K h _ (fun A => hC A.val A.property)
  · intro h
    classical
    apply isCompact_iff_finite_subcover.mpr
    intro L U hU hcov
    by_contra hn
    let C : Set (Set X) := range (fun i : L => (U i)ᶜ)
    have hc : ∀ A∈C, IsClosed A := by
      rintro A ⟨i,rfl⟩
      exact (hU i).isClosed_compl
    have hf : FiniteRealizable K (fun A : C => A.val) := by
      intro F
      have hw (A : C) : ∃ i : L, (U i)ᶜ=A.val := A.property
      choose pick hp using hw
      have hnot : ¬ K ⊆ ⋃ i∈F.image pick, U i := fun hsub => hn ⟨F.image pick,hsub⟩
      by_contra hbad
      apply hnot
      intro x hx
      by_contra hmiss
      apply hbad
      refine ⟨x,hx,?_⟩
      intro A hAF
      change x ∈ A.val
      rw [← hp A]
      intro hxU
      exact hmiss (mem_iUnion.mpr ⟨pick A,mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨A,hAF,rfl⟩,hxU⟩⟩)
    obtain ⟨x,hx,hall⟩ := h C hc hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact hall ⟨(U i)ᶜ,⟨i,rfl⟩⟩ hi

/-- Compactness of each fiber permits independent constraints on a
fiber to be glued; the index family can be arbitrarily large. -/
theorem compact_fiber_realize {Y : Type v} (p : X → Y)
    (hf : ∀ y, IsCompact (p ⁻¹' {y})) (C : J → Set X)
    (hC : ∀ j, IsClosed (C j)) (y : Y)
    (h : FiniteRealizable (p ⁻¹' {y}) C) :
    ∃ x, p x=y ∧ ∀ j, x∈C j :=
  compact_compressed _ (hf y) C hC h

omit [TopologicalSpace X] in
/-- The compactness principle fails on a punctured decreasing
closed family exactly when it has no common point. -/
theorem decreasing_finiteRealizable (K : Set X) (C : ℕ → Set X)
    (hmono : ∀ n m : ℕ, n ≤ m → C m ⊆ C n)
    (hne : ∀ n, (K∩C n).Nonempty) :
    FiniteRealizable K C := by
  intro F
  obtain ⟨x,hx,hC⟩ := hne (F.sup id)
  exact ⟨x,hx,fun i hi => hmono i _ (Finset.le_sup (f:=id) hi) hC⟩

end Topological

#print axioms compressed_iff_finite_obstruction
#print axioms finiteRealizable_reindex
#print axioms compact_compressed
#print axioms compact_iff_compressed
#print axioms compact_fiber_realize
#print axioms decreasing_finiteRealizable
end ConstraintCompression


namespace StarComponents
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {I : Type u} {X : Type v} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- Equal nonempty blocks have their indices in one graph component. -/
theorem index_of_equal_block (U : I → Set X) (hne : ∀ i, (U i).Nonempty)
    {i j : I} (he : Block U j = Block U i) :
    j ∈ Component (MeetRel U) i := by
  obtain ⟨x,hx⟩ := hne j
  have hxi : x∈Block U i := he ▸ block_contains U j hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hxi
  exact component_step _ k.property ⟨x,hk,hx⟩

omit [TopologicalSpace X] in
/-- A common integer code is injective on each clopen block. -/
theorem block_codes (U : I → Set X) (hne : ∀ i, (U i).Nonempty)
    (hcount : ∀ i, ({j | (U i ∩ U j).Nonempty} : Set I).Countable) :
    ∃ c : I → ℕ, ∀ i j, Block U i = Block U j → c i = c j → i=j := by
  classical
  let B : Set (Set X) := range (Block U)
  have hc (b : B) : ({i | Block U i=b.val} : Set I).Countable := by
    obtain ⟨i,hi⟩ := b.property
    apply (component_countable (MeetRel U) hcount i).mono
    intro j hj
    exact index_of_equal_block U hne (hj.trans hi.symm)
  have hw (b : B) : ∃ g : I → ℕ, ∀ i j : I,
      Block U i=b.val → Block U j=b.val → g i=g j → i=j := by
    letI : Countable {i // Block U i=b.val} := (hc b).to_subtype
    letI : Encodable {i // Block U i=b.val} := Encodable.ofCountable _
    let g (i : I) := if h : Block U i=b.val then Encodable.encode (⟨i,h⟩ : {i // Block U i=b.val}) else 0
    refine ⟨g,?_⟩
    intro i j hi hj he
    have henc : Encodable.encode (⟨i,hi⟩ : {i // Block U i=b.val}) =
        Encodable.encode (⟨j,hj⟩ : {i // Block U i=b.val}) := by
      simpa [g,hi,hj] using he
    exact congrArg Subtype.val (Encodable.encode_injective henc)
  choose g hg using hw
  let f (i : I) : B := ⟨Block U i,⟨i,rfl⟩⟩
  let c (i : I) := g (f i) i
  refine ⟨c,?_⟩
  intro i j he hc'
  have hB : f i = f j := Subtype.ext he
  change g (f i) i = g (f j) j at hc'
  rw [← hB] at hc'
  exact hg (f i) i j rfl he.symm hc'

/-- Shrunk star-countable covers admit a locally finite open
refinement, by first removing the earlier closed witnesses in each
clopen component. The integer coding is only local to each block. -/
theorem locally_finite_of_shrunk_star_countable
    (V U : I → Set X) (hV : ∀ i, IsOpen (V i))
    (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (V i).Nonempty)
    (hcover : ∀ x : X, ∃ i, x∈V i)
    (hshrink : ∀ i, closure (V i) ⊆ U i)
    (hcount : ∀ i, ({j | (V i ∩ V j).Nonempty} : Set I).Countable) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i) ∧ W i⊆U i) ∧
      (∀ x : X, ∃ i, x∈W i) ∧ LocallyFinite W := by
  classical
  obtain ⟨c,hc⟩ := block_codes V hne hcount
  let E (i : I) : Set I := {j | Block V j=Block V i ∧ c j<c i}
  have hE (i : I) : Finite (E i) := by
    apply Finite.of_injective (fun j : E i => (⟨c j.val,j.property.2⟩ : Fin (c i)))
    intro j k h
    apply Subtype.ext
    exact hc _ _ (j.property.1.trans k.property.1.symm) (congrArg Fin.val h)
  let F (i : I) : Set X := ⋃ j : E i, closure (V j.val)
  have hF (i : I) : IsClosed (F i) := by
    letI : Finite (E i) := hE i
    exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  let W (i : I) := (Block V i ∩ U i) \ F i
  refine ⟨W,?_,?_,?_⟩
  · intro i
    exact ⟨((block_open V hV i).inter (hU i)).sdiff (hF i),fun _ h => h.1.2⟩
  · intro x
    obtain ⟨j,hj⟩ := hcover x
    let P (n : ℕ) : Prop := ∃ i : I, c i=n ∧
      Block V i=Block V j ∧ x∈closure (V i)
    have hP : ∃ n, P n := ⟨c j,j,rfl,rfl,subset_closure hj⟩
    obtain ⟨i,hi,hij,hxi⟩ := Nat.find_spec hP
    refine ⟨i,⟨?_,hshrink i hxi⟩,?_⟩
    · rw [hij]
      exact block_contains V j hj
    · intro hxF
      obtain ⟨k,hk⟩ := mem_iUnion.mp hxF
      have hlt : c k.val < Nat.find hP := hi ▸ k.property.2
      exact (Nat.not_lt_of_ge (Nat.find_min' hP
        (show P (c k.val) from ⟨k.val,rfl,k.property.1.trans hij,hk⟩))) hlt
  · intro x
    obtain ⟨j,hj⟩ := hcover x
    refine ⟨V j,(hV j).mem_nhds hj,?_⟩
    let T : Set I := {i | (W i ∩ V j).Nonempty}
    have hT (i : T) : Block V i=Block V j ∧ c i.val≤c j := by
      obtain ⟨y,hyW,hyV⟩ := i.property
      have he := block_eq_of_meet V ⟨y,hyW.1.1,block_contains V j hyV⟩
      refine ⟨he,?_⟩
      by_contra hn
      have hlt : c j<c i.val := by omega
      exact hyW.2 (mem_iUnion.mpr ⟨⟨j,he.symm,hlt⟩,subset_closure hyV⟩)
    letI : Finite T := Finite.of_injective
      (fun i : T => (⟨c i.val,Nat.lt_succ_of_le (hT i).2⟩ : Fin (c j+1)))
      (fun i k h => Subtype.ext (hc _ _ ((hT i).1.trans (hT k).1.symm) (congrArg Fin.val h)))
    exact Set.toFinite T

#print axioms block_codes
#print axioms locally_finite_of_shrunk_star_countable
end StarComponents


/-! P31: prune a tree to the nodes with a nonempty interior cone
in its lexicographic linear order. The rank model makes the height
and countability of levels and chains explicit. -/
namespace ConePruning
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {T : Type u} {L : Type v} {X : Type w}
variable [PartialOrder T] [LinearOrder L] [NoMaxOrder L]
variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

def Cone (f : T → X) (t : T) : Set X := f '' Ici t

def Rich (f : T → X) : Set T := {t | (interior (Cone f t)).Nonempty}

omit [LinearOrder X] [OrderTopology X] in
theorem rich_downward (f : T → X) {a b : T} (hab : a ≤ b) (hb : b∈Rich f) :
    a∈Rich f := by
  exact hb.mono (interior_mono (image_mono (fun _ h => hab.trans h)))

/-- Three distinct points in a convex cone give a nonempty open
interval, independently of the density or completeness of the order. -/
theorem rich_of_three (f : T → X) (hconv : ∀ t, Set.OrdConnected (Cone f t))
    (t : T) (a b c : X) (ha : a∈Cone f t) (_hb : b∈Cone f t) (hc : c∈Cone f t)
    (hab : a < b) (hbc : b < c) : t∈Rich f := by
  have hsub : Ioo a c ⊆ Cone f t := fun x hx =>
    (hconv t).out ha hc ⟨hx.1.le,hx.2.le⟩
  exact ⟨b,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (isOpen_Ioo.mem_nhds ⟨hab,hbc⟩) hsub)⟩

/-- Each level survives pruning: choose a node two levels higher,
and its two predecessors. Order along a branch is preserved by f. -/
theorem rich_every_rank (f : T → X) (r : T → L)
    (hr : Function.Surjective r)
    (hpred : ∀ t : T, ∀ a : L, a ≤ r t → ∃ s ≤ t, r s=a)
    (hmono : ∀ a b : T, a ≤ b → f a ≤ f b)
    (hinj : Function.Injective f)
    (hconv : ∀ t, Set.OrdConnected (Cone f t))
    (hchain : ∀ a b c : T, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hrmono : ∀ a b : T, a ≤ b → r a ≤ r b)
    (l : L) : ∃ t∈Rich f, r t=l := by
  obtain ⟨m,hlm⟩ := exists_gt l
  obtain ⟨n,hmn⟩ := exists_gt m
  obtain ⟨c,hc⟩ := hr n
  obtain ⟨a,hac,ha⟩ := hpred c l (hc.symm ▸ (hlm.trans hmn).le)
  obtain ⟨b,hbc,hb⟩ := hpred c m (hc.symm ▸ hmn.le)
  have hab : a≤b := by
    rcases hchain a b c hac hbc with h | h
    · exact h
    · have hle := hrmono b a h
      rw [ha,hb] at hle
      exact False.elim ((not_le_of_gt hlm) hle)
  have habne : a≠b := by
    intro he
    exact hlm.ne (ha.symm.trans (he ▸ hb))
  have hbcne : b≠c := by
    intro he
    exact hmn.ne (hb.symm.trans (he ▸ hc))
  have hfab : f a < f b := lt_of_le_of_ne (hmono a b hab) (fun h => habne (hinj h))
  have hfbc : f b < f c := lt_of_le_of_ne (hmono b c hbc) (fun h => hbcne (hinj h))
  exact ⟨a,rich_of_three f hconv a (f a) (f b) (f c)
    ⟨a,le_rfl,rfl⟩ ⟨b,hab,rfl⟩ ⟨c,hac,rfl⟩ hfab hfbc,ha⟩

def CCC (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ A : Set (Set X), (∀ U∈A, IsOpen U ∧ U.Nonempty) →
    A.Pairwise Disjoint → A.Countable

omit [LinearOrder X] [OrderTopology X] in
theorem rich_antichains_countable (f : T → X) (hinj : Function.Injective f)
    (hchain : ∀ a b c : T, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hccc : CCC X)
    (A : Set T) (hA : A ⊆ Rich f)
    (hanti : ∀ a∈A, ∀ b∈A, a ≤ b → a=b) : A.Countable := by
  let C : T → Set X := fun t => interior (Cone f t)
  have hd : ∀ a∈A, ∀ b∈A, a≠b → Disjoint (C a) (C b) := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hau,hu⟩ := interior_subset hx
    obtain ⟨v,hbv,hv⟩ := interior_subset hy
    have he := hinj (hu.trans hv.symm)
    subst v
    rcases hchain a b u hau hbv with h | h
    · exact hne (hanti a ha b hb h)
    · exact hne (hanti b hb a ha h).symm
  have hC : (C '' A).Countable := by
    apply hccc
    · rintro U ⟨a,ha,rfl⟩
      exact ⟨isOpen_interior,hA ha⟩
    · rintro U ⟨a,ha,rfl⟩ V ⟨b,hb,rfl⟩ hn
      exact hd a ha b hb (fun h => hn (congrArg C h))
  let g : A → (C '' A) := fun a => ⟨C a.val,⟨a.val,a.property,rfl⟩⟩
  letI : Countable (C '' A) := hC.to_subtype
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    by_contra hne
    have he : C a.val=C b.val := congrArg Subtype.val h
    obtain ⟨x,hx⟩ := hA a.property
    exact Set.disjoint_left.mp (hd a.val a.property b.val b.property hne) hx (he ▸ hx)
  letI : Countable A := hg.countable
  exact Set.to_countable A

/-- Abstract exact P31 conclusion: a full-height downward closed
subtree with countable levels, chains and antichains. -/
theorem full_height_ccc_pruning (f : T → X) (r : T → L)
    (hr : Function.Surjective r)
    (hpred : ∀ t : T, ∀ a : L, a ≤ r t → ∃ s ≤ t, r s=a)
    (hmono : ∀ a b : T, a ≤ b → f a ≤ f b)
    (hinj : Function.Injective f)
    (hconv : ∀ t, Set.OrdConnected (Cone f t))
    (hchain : ∀ a b c : T, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hrmono : ∀ a b : T, a ≤ b → r a ≤ r b)
    (hlevel : ∀ l : L, ({t | r t=l} : Set T).Countable)
    (hbranches : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b ∨ b≤a) → A.Countable)
    (hccc : CCC X) :
    ∃ S : Set T,
      (∀ a b, a≤b → b∈S → a∈S) ∧
      (∀ l : L, ∃ t∈S, r t=l) ∧
      (∀ l : L, {t∈S | r t=l}.Countable) ∧
      (∀ A : Set T, A⊆S → (∀ a∈A, ∀ b∈A, a≤b ∨ b≤a) → A.Countable) ∧
      (∀ A : Set T, A⊆S → (∀ a∈A, ∀ b∈A, a≤b → a=b) → A.Countable) := by
  refine ⟨Rich f,fun a b h hb => rich_downward f h hb,?_ ,?_ ,?_ ,?_⟩
  · exact rich_every_rank f r hr hpred hmono hinj hconv hchain hrmono
  · intro l
    exact (hlevel l).mono (fun _ h => h.2)
  · intro A _ hA
    exact hbranches A hA
  · exact rich_antichains_countable f hinj hchain hccc

#print axioms rich_every_rank
#print axioms rich_antichains_countable
#print axioms full_height_ccc_pruning
end ConePruning


namespace ConstraintCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w} [TopologicalSpace X]

/-- Existential observation commutes with a total intersection
of closed tests after finite compatibility is imposed inside a compact
fiber. No topology on the base and no closed-map premise are needed. -/
theorem compact_fibers_image_intersection (p : X → Y)
    (hf : ∀ y, IsCompact (p ⁻¹' {y}))
    (C : I → Set X) (hC : ∀ i, IsClosed (C i)) :
    p '' (⋂ i, C i) = ⋂ F : Finset I, p '' (⋂ i∈F, C i) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply mem_iInter.mpr
    intro F
    refine ⟨x,?_,rfl⟩
    apply mem_iInter.mpr
    intro i
    exact mem_iInter.mpr (fun _ => mem_iInter.mp hx i)
  · intro hy
    have hfin : FiniteRealizable (p ⁻¹' {y}) C := by
      intro F
      obtain ⟨x,hx,hxy⟩ := mem_iInter.mp hy F
      exact ⟨x,hxy,fun i hi => mem_iInter.mp (mem_iInter.mp hx i) hi⟩
    obtain ⟨x,hxy,hx⟩ := compact_fiber_realize p hf C hC y hfin
    exact ⟨x,mem_iInter.mpr hx,hxy⟩

/-- Conversely, the existential observation law for all closed tests
characterizes compact fibers. -/
theorem compact_fibers_iff_image_intersection (p : X → Y) :
    (∀ y, IsCompact (p ⁻¹' {y})) ↔
    ∀ C : Set (Set X), (∀ A∈C, IsClosed A) →
      p '' (⋂ A : C, A.val) = ⋂ F : Finset C, p '' (⋂ A∈F, A.val) := by
  constructor
  · intro hf C hC
    exact compact_fibers_image_intersection p hf _ (fun A => hC A.val A.property)
  · intro h y
    apply (compact_iff_compressed (p ⁻¹' {y})).mpr
    intro C hC hfin
    have hy : y∈⋂ F : Finset C, p '' (⋂ A∈F, A.val) := by
      apply mem_iInter.mpr
      intro F
      obtain ⟨x,hxy,hx⟩ := hfin F
      exact ⟨x,mem_iInter.mpr (fun A => mem_iInter.mpr (hx A)),hxy⟩
    rw [← h C hC] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨x,hxy,mem_iInter.mp hx⟩

/-- Projection onto a compact base, followed by fiber realization,
gives compactness upstairs. This is the dual-constraint version of
the finite-cover transport used for P1012 and D-spaces. -/
theorem compact_preimage_by_constraints [TopologicalSpace Y]
    (p : X → Y) (hc : IsClosedMap p)
    (hf : ∀ y, IsCompact (p ⁻¹' {y}))
    (B : Set Y) (hB : IsCompact B) : IsCompact (p ⁻¹' B) := by
  classical
  apply (compact_iff_compressed (p ⁻¹' B)).mpr
  intro C hC hfin
  let D : Finset C → Set Y := fun F => p '' (⋂ A∈F, A.val)
  have hD (F : Finset C) : IsClosed (D F) := by
    apply hc
    have he : (⋂ A∈F, A.val) = ⋂ A : {a : C // a∈F}, A.val.val := by
      ext x
      constructor
      · intro hx
        exact mem_iInter.mpr (fun A => mem_iInter.mp (mem_iInter.mp hx A.val) A.property)
      · intro hx
        exact mem_iInter.mpr (fun A => mem_iInter.mpr (fun hA => mem_iInter.mp hx ⟨A,hA⟩))
    rw [he]
    exact isClosed_iInter (fun A => hC A.val.val A.val.property)
  have hfinD : FiniteRealizable B D := by
    intro G
    obtain ⟨x,hx,hall⟩ := hfin (G.biUnion id)
    refine ⟨p x,hx,?_⟩
    intro F hF
    refine ⟨x,?_,rfl⟩
    exact mem_iInter.mpr (fun A => mem_iInter.mpr (fun hA =>
      hall A (Finset.mem_biUnion.mpr ⟨F,hF,hA⟩)))
  obtain ⟨y,hy,hyD⟩ := compact_compressed B hB D hD hfinD
  have hyall : y∈p '' (⋂ A : C, A.val) := by
    rw [compact_fibers_image_intersection p hf (fun A : C => A.val) (fun A => hC A.val A.property)]
    exact mem_iInter.mpr hyD
  obtain ⟨x,hx,hxy⟩ := hyall
  refine ⟨x,?_,mem_iInter.mp hx⟩
  change p x ∈ B
  rw [hxy]
  exact hy

#print axioms compact_fibers_image_intersection
#print axioms compact_fibers_iff_image_intersection
#print axioms compact_preimage_by_constraints
end ConstraintCompression


namespace RelationalCertificates
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe w
variable {X : Type w} [TopologicalSpace X]

/-- The third incidence step eliminates the open packing obstruction:
any two first stars meeting one cover member are linked in three steps. -/
theorem feeble_three_star (h : Feeble X)
    (U : Set (Set X)) (hU : OpenCover U) :
    FiniteDom (Comp (CoverRel U) (Comp (CoverRel U) (CoverRel U))) := by
  classical
  by_contra hn
  obtain ⟨s,hs⟩ := infinite_obstruction _ hn
  let V : ℕ → Set X := fun n => {x | CoverRel U x (s n)}
  have hV : ∀ n, IsOpen (V n) := fun n => coverRel_open U hU (s n)
  have hne (n : ℕ) : (V n).Nonempty := by
    obtain ⟨O,hO,hnO⟩ := hU.2 (s n)
    exact ⟨s n,O,hO,hnO,hnO⟩
  obtain ⟨x,hx⟩ := (openTailCluster_of_feeble h) V hV hne
  obtain ⟨O,hO,hxO⟩ := hU.2 x
  obtain ⟨i,_,a,haO,hai⟩ := hx O (hU.1 O hO) hxO 0
  obtain ⟨j,hij,b,hbO,hbj⟩ := hx O (hU.1 O hO) hxO (i+1)
  obtain ⟨P,hP,hbP,hjP⟩ := hbj
  exact hs i j (by omega) ⟨b,⟨P,hP,hjP,hbP⟩,a,⟨O,hO,hbO,haO⟩,hai⟩

/-- Exact obstruction at depth two: there are disjoint first stars,
but an open cover element intersects infinitely many of them.
This is the remaining configuration in P34 and P35. -/
theorem feeble_two_star_obstruction (h : Feeble X)
    (U : Set (Set X)) (hU : OpenCover U)
    (hn : ¬ FiniteDom (Comp (CoverRel U) (CoverRel U))) :
    ∃ s : ℕ → X, ∃ O∈U,
      (∀ i j, i < j → Disjoint {x | CoverRel U x (s i)} {x | CoverRel U x (s j)}) ∧
      ∀ N : ℕ, ∃ n ≥ N, (O∩{x | CoverRel U x (s n)}).Nonempty := by
  obtain ⟨s,hopen,hself,hdis⟩ := star_packing U hU hn
  obtain ⟨x,hx⟩ := (openTailCluster_of_feeble h)
    (fun n => {x | CoverRel U x (s n)}) hopen (fun n => ⟨s n,hself n⟩)
  obtain ⟨O,hO,hxO⟩ := hU.2 x
  exact ⟨s,O,hO,hdis,hx O (hU.1 O hO) hxO⟩

/-- If each member of a cover intersects only finitely many stars of
every disjoint-star sequence, feeble compactness suffices at depth two. -/
theorem feeble_two_star_of_finite_crossings (h : Feeble X)
    (U : Set (Set X)) (hU : OpenCover U)
    (hc : ∀ s : ℕ → X,
      (∀ i j, i < j → Disjoint {x | CoverRel U x (s i)} {x | CoverRel U x (s j)}) →
      ∀ O∈U, ∃ N : ℕ, ∀ n ≥ N, Disjoint O {x | CoverRel U x (s n)}) :
    FiniteDom (Comp (CoverRel U) (CoverRel U)) := by
  by_contra hn
  obtain ⟨s,O,hO,hd,ht⟩ := feeble_two_star_obstruction h U hU hn
  obtain ⟨N,hN⟩ := hc s hd O hO
  obtain ⟨n,hn, x,hxO,hxn⟩ := ht N
  exact Set.disjoint_left.mp (hN n hn) hxO hxn

#print axioms feeble_three_star
#print axioms feeble_two_star_obstruction
#print axioms feeble_two_star_of_finite_crossings
end RelationalCertificates

namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def WeakPerfect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, IsClosed C → ∃ D : Set X, IsGδ D ∧ closure D=C

theorem gdelta_preimage (f : Y → X) (hf : Continuous f) {D : Set X}
    (hD : IsGδ D) : IsGδ (f ⁻¹' D) := by
  obtain ⟨T,hT,hcount,hEq⟩ := hD
  refine ⟨(fun s : Set X => f ⁻¹' s) '' T,?_,hcount.image _,?_⟩
  · rintro U ⟨V,hV,rfl⟩
    exact (hT V hV).preimage hf
  · rw [hEq]
    ext y
    constructor
    · intro hy
      apply mem_sInter.mpr
      rintro U ⟨V,hV,rfl⟩
      exact mem_sInter.mp hy V hV
    · intro hy
      change f y ∈ ⋂₀ T
      apply mem_sInter.mpr
      intro V hV
      exact mem_sInter.mp hy (f ⁻¹' V) ⟨V,hV,rfl⟩

/-- A dense G-delta witness can be pulled back if every nonempty
relative-open trace of its ambient closure meets that witness in the
subspace. No Baire axiom is needed in this exact trace formulation. -/
theorem weakPerfect_embedding (f : Y → X) (hf : IsEmbedding f)
    (hX : WeakPerfect X)
    (hmeet : ∀ C D : Set X, IsClosed C → IsGδ D → closure D=C →
      closure (C∩range f)=C → closure (D∩range f)=C) :
    WeakPerfect Y := by
  intro A hA
  let C := closure (f '' A)
  obtain ⟨D,hD,hcl⟩ := hX C isClosed_closure
  have hpre : f ⁻¹' C=A := by
    change f ⁻¹' closure (f '' A)=A
    rw [← hf.isInducing.closure_eq_preimage_closure_image, hA.closure_eq]
  have hCA : C∩range f=f '' A := by
    ext x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,by rw [← hpre]; exact hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨subset_closure ⟨y,hy,rfl⟩,⟨y,rfl⟩⟩
  have hcl' := hmeet C D isClosed_closure hD hcl (by rw [hCA])
  refine ⟨f ⁻¹' D,gdelta_preimage f hf.continuous hD,?_⟩
  rw [hf.isInducing.closure_eq_preimage_closure_image]
  have he : f '' (f ⁻¹' D)=D∩range f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y,rfl⟩
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,hx,rfl⟩
  rw [he,hcl',hpre]

omit [TopologicalSpace Y] in
/-- G-delta-density of a subspace in every closed trace is a sufficient
condition: each nonempty relatively open part of a dense G-delta
witness is again a nonempty ambient G-delta set. -/
theorem trace_meeting_of_gdelta (f : Y → X)
    (h : ∀ C D : Set X, IsClosed C → IsGδ D → D⊆C → D.Nonempty →
      closure (C∩range f)=C → (D∩range f).Nonempty)
    (C D : Set X) (hC : IsClosed C) (hD : IsGδ D)
    (hcl : closure D=C) (htrace : closure (C∩range f)=C) :
    closure (D∩range f)=C := by
  apply Set.Subset.antisymm
  · rw [← hcl]
    exact closure_mono inter_subset_left
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨z,hzU,hzD⟩ := mem_closure_iff.mp (hcl.symm ▸ hx) U hU hxU
    have hsub : D⊆C := hcl ▸ subset_closure
    obtain ⟨y,hy,hyR⟩ := h C (U∩D) hC (hU.isGδ.inter hD)
      (fun _ hy => hsub hy.2) ⟨z,hzU,hzD⟩ htrace
    exact ⟨y,hy.1,hy.2,hyR⟩

/-- The weakly perfect property is hereditary to open embeddings. -/
theorem weakPerfect_openEmbedding (f : Y → X) (hf : IsOpenEmbedding f)
    (hX : WeakPerfect X) : WeakPerfect Y := by
  intro A hA
  let C := closure (f '' A)
  obtain ⟨D,hD,hcl⟩ := hX C isClosed_closure
  refine ⟨f ⁻¹' D,gdelta_preimage f hf.continuous hD,?_⟩
  apply Set.Subset.antisymm
  · apply closure_minimal _ hA
    intro y hy
    have h : f y∈C := hcl ▸ subset_closure hy
    have he : f ⁻¹' C=A := by
      change f ⁻¹' closure (f '' A)=A
      rw [← hf.isEmbedding.isInducing.closure_eq_preimage_closure_image,hA.closure_eq]
    exact he ▸ h
  · intro y hy
    apply mem_closure_iff.mpr
    intro U hU hyU
    have hyC : f y∈closure D := hcl.symm ▸ subset_closure ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hzD⟩ := mem_closure_iff.mp hyC (f '' U) (hf.isOpenMap U hU) ⟨y,hyU,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,hw,hzD⟩

#print axioms weakPerfect_embedding
#print axioms trace_meeting_of_gdelta
#print axioms weakPerfect_openEmbedding
end CategoryWitness


namespace ChainCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

def SigmaChains (X : Type u) [LinearOrder X] : Prop :=
  ∃ A : ℕ → Set (X × X), (∀ n, ∀ p∈A n, ∀ q∈A n, p≤q ∨ q≤p) ∧
    ∀ p : X × X, ∃ n, p∈A n

def Fiber (A : Set (X × X)) (x : X) : Set X := {y | (x,y)∈A}

omit [TopologicalSpace X] [OrderTopology X] in
theorem uncountable_three (S : Set X) (hS : ¬ S.Countable) :
    ∃ a∈S, ∃ b∈S, ∃ c∈S, a<b ∧ b<c := by
  classical
  by_contra hn
  have hne : S.Nonempty := by
    by_contra h
    exact hS (Set.not_nonempty_iff_eq_empty.mp h ▸ Set.countable_empty)
  obtain ⟨a,ha⟩ := hne
  by_cases hb : ∃ b∈S, b≠a
  · obtain ⟨b,hb,hba⟩ := hb
    apply hS
    apply ((Set.countable_singleton a).union (Set.countable_singleton b)).mono
    intro c hc
    by_contra h
    have hca : c≠a := fun e => h (Or.inl e)
    have hcb : c≠b := fun e => h (Or.inr e)
    rcases lt_or_gt_of_ne hba with hab | hab
    · rcases lt_or_gt_of_ne hca with hca | hac
      · rcases lt_or_gt_of_ne hcb with hcb | hbc
        · exact hn ⟨c,hc,b,hb,a,ha,hcb,hab⟩
        · exact hn ⟨b,hb,c,hc,a,ha,hbc,hca⟩
      · exact hn ⟨b,hb,a,ha,c,hc,hab,hac⟩
    · rcases lt_or_gt_of_ne hca with hca | hac
      · exact hn ⟨c,hc,a,ha,b,hb,hca,hab⟩
      · rcases lt_or_gt_of_ne hcb with hcb | hbc
        · exact hn ⟨a,ha,c,hc,b,hb,hac,hcb⟩
        · exact hn ⟨a,ha,b,hb,c,hc,hab,hbc⟩
  · apply hS
    apply (Set.countable_singleton a).mono
    intro b hb'
    by_contra h
    exact hb ⟨b,hb',h⟩

/-- Large vertical sections of a product chain have disjoint
nonempty intervals. CCC therefore makes their exceptional indices
countable, without requiring order density. -/
theorem chain_large_fibers_countable (A : Set (X × X))
    (hA : ∀ p∈A, ∀ q∈A, p≤q ∨ q≤p)
    (hccc : ConePruning.CCC X) :
    {x | ¬ (Fiber A x).Countable}.Countable := by
  classical
  let B : Set X := {x | ¬ (Fiber A x).Countable}
  have hw (x : B) : ∃ a∈Fiber A x.val, ∃ b∈Fiber A x.val, ∃ c∈Fiber A x.val, a<b ∧ b<c :=
    uncountable_three _ x.property
  choose a ha b hb c hc hab hbc using hw
  let V (x : B) : Set X := Ioo (a x) (c x)
  have hn (x : B) : (V x).Nonempty := ⟨b x,hab x,hbc x⟩
  have hdis (x y : B) (hxy : x≠y) : Disjoint (V x) (V y) := by
    have hval : x.val≠y.val := fun h => hxy (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with h | h
    · have hle : c x≤a y := by
        rcases hA (x.val,c x) (hc x) (y.val,a y) (ha y) with h' | h'
        · exact h'.2
        · exact False.elim ((not_le_of_gt h) h'.1)
      exact Set.disjoint_left.mpr (fun z hz hz' =>
        (not_lt_of_ge (hle.trans hz'.1.le)) hz.2)
    · have hle : c y≤a x := by
        rcases hA (y.val,c y) (hc y) (x.val,a x) (ha x) with h' | h'
        · exact h'.2
        · exact False.elim ((not_le_of_gt h) h'.1)
      exact Set.disjoint_left.mpr (fun z hz hz' =>
        (not_lt_of_ge (hle.trans hz.1.le)) hz'.2)
  have hR : (range V).Countable := by
    apply hccc
    · rintro O ⟨x,rfl⟩
      exact ⟨isOpen_Ioo,hn x⟩
    · rintro O ⟨x,rfl⟩ P ⟨y,rfl⟩ hne
      exact hdis x y (fun h => hne (congrArg V h))
  letI : Countable (range V) := hR.to_subtype
  let g (x : B) : range V := ⟨V x,⟨x,rfl⟩⟩
  have hg : Function.Injective g := by
    intro x y h
    by_contra hne
    have he : V x=V y := congrArg Subtype.val h
    obtain ⟨z,hz⟩ := hn x
    exact Set.disjoint_left.mp (hdis x y hne) hz (he ▸ hz)
  letI : Countable B := hg.countable
  exact Set.to_countable B

/-- No uncountable CCC linear order has a countable chain cover of
its square. This excludes every Souslin suborder of a Countryman line. -/
theorem ccc_sigmaChains_countable (hc : ConePruning.CCC X)
    (hs : SigmaChains X) : Countable X := by
  classical
  obtain ⟨A,hA,hcov⟩ := hs
  let B : Set X := ⋃ n, {x | ¬ (Fiber (A n) x).Countable}
  have hB : B.Countable := Set.countable_iUnion
    (fun n => chain_large_fibers_countable (A n) (hA n) hc)
  by_contra hn
  have hex : ∃ x : X, x∉B := by
    by_contra h
    apply hn
    have he : B=univ := Set.eq_univ_of_forall (fun x => by
      by_contra hx
      exact h ⟨x,hx⟩)
    exact Set.countable_univ_iff.mp (he ▸ hB)
  obtain ⟨x,hx⟩ := hex
  have hF (n : ℕ) : (Fiber (A n) x).Countable := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨n,h⟩)
  apply hn
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hF).mono
  intro y _
  obtain ⟨n,hn⟩ := hcov (x,y)
  exact mem_iUnion.mpr ⟨n,hn⟩

omit [TopologicalSpace X] [OrderTopology X] in
theorem sigmaChains_suborder {Y : Type v} [LinearOrder Y]
    (f : Y ↪o X) (hs : SigmaChains X) : SigmaChains Y := by
  obtain ⟨A,hA,hcov⟩ := hs
  refine ⟨fun n => (fun p : Y × Y => (f p.1,f p.2)) ⁻¹' A n,?_,?_⟩
  · intro n p hp q hq
    rcases hA n _ hp _ hq with h | h
    · exact Or.inl ⟨f.le_iff_le.mp h.1,f.le_iff_le.mp h.2⟩
    · exact Or.inr ⟨f.le_iff_le.mp h.1,f.le_iff_le.mp h.2⟩
  · intro p
    exact hcov (f p.1,f p.2)

omit [TopologicalSpace X] [OrderTopology X] in
theorem no_uncountable_ccc_suborder {Y : Type v} [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] (f : Y ↪o X)
    (hs : SigmaChains X) (hc : ConePruning.CCC Y) : Countable Y :=
  ccc_sigmaChains_countable hc (sigmaChains_suborder f hs)

#print axioms chain_large_fibers_countable
#print axioms ccc_sigmaChains_countable
#print axioms sigmaChains_suborder
#print axioms no_uncountable_ccc_suborder
end ChainCompression


namespace ChainCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe w
variable {Z : Type w} [TopologicalSpace Z]

/-- The gamma property applied to finite unions of cover members
gives a countable subcover of the original cover. -/
def Gamma (Z : Type w) [TopologicalSpace Z] : Prop :=
  ∀ U : Set (Set Z), (∀ O∈U, IsOpen O) →
    (∀ F : Finset Z, ∃ O∈U, (↑F : Set Z)⊆O) →
    ∃ s : ℕ → Set Z, (∀ n, s n∈U) ∧
      ∀ x : Z, ∃ N : ℕ, ∀ n≥N, x∈s n

theorem gamma_lindelof (h : Gamma Z) (U : Set (Set Z))
    (hU : ∀ O∈U, IsOpen O) (hcov : ∀ x : Z, ∃ O∈U, x∈O) :
    ∃ V⊆U, V.Countable ∧ ∀ x : Z, ∃ O∈V, x∈O := by
  classical
  let W : Set (Set Z) := {O | ∃ F : Finset U, O=⋃ V∈F, V.val}
  have hW : ∀ O∈W, IsOpen O := by
    rintro O ⟨F,rfl⟩
    exact isOpen_iUnion (fun V => isOpen_iUnion (fun _ => hU V.val V.property))
  have hw : ∀ F : Finset Z, ∃ O∈W, (↑F : Set Z)⊆O := by
    intro F
    choose pick hp using hcov
    let g (x : Z) : U := ⟨pick x,(hp x).1⟩
    refine ⟨⋃ V∈F.image g, V.val,⟨F.image g,rfl⟩,?_⟩
    intro x hx
    exact mem_iUnion.mpr ⟨g x,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,(hp x).2⟩⟩
  obtain ⟨s,hs,hall⟩ := h W hW hw
  choose F hF using hs
  let V : Set (Set Z) := ⋃ n : ℕ, Subtype.val '' (↑(F n) : Set U)
  have hVc : V.Countable := Set.countable_iUnion (fun n =>
    ((F n).finite_toSet.image Subtype.val).countable)
  refine ⟨V,?_,hVc,?_⟩
  · intro O hO
    obtain ⟨n,hn⟩ := mem_iUnion.mp hO
    obtain ⟨A,_,rfl⟩ := hn
    exact A.property
  · intro x
    obtain ⟨N,hN⟩ := hall x
    have hx := hN N le_rfl
    rw [hF N] at hx
    obtain ⟨A,hA⟩ := mem_iUnion.mp hx
    obtain ⟨hAF,hxA⟩ := mem_iUnion.mp hA
    exact ⟨A.val,mem_iUnion.mpr ⟨N,A,hAF,rfl⟩,hxA⟩

#print axioms gamma_lindelof
end ChainCompression

namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed subspaces inherit weak perfection, even when the subspace
itself is not G-delta. Thus the general hereditary question reduces
to dense embeddings into closed ambient traces. -/
theorem weakPerfect_closedEmbedding (f : Y → X) (hf : IsClosedEmbedding f)
    (hX : WeakPerfect X) : WeakPerfect Y := by
  intro A hA
  have hC : IsClosed (f '' A) := hf.isClosedMap A hA
  obtain ⟨D,hD,hcl⟩ := hX _ hC
  have hsub : D⊆range f := fun x hx => by
    have hxC : x∈f '' A := hcl ▸ subset_closure hx
    obtain ⟨y,_,rfl⟩ := hxC
    exact ⟨y,rfl⟩
  refine ⟨f ⁻¹' D,gdelta_preimage f hf.continuous hD,?_⟩
  rw [hf.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  have he : f '' (f ⁻¹' D)=D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      obtain ⟨y,rfl⟩ := hsub hx
      exact ⟨y,hx,rfl⟩
  rw [he,hcl]
  ext y
  constructor
  · rintro ⟨z,hz,he⟩
    exact hf.injective he ▸ hz
  · intro hy
    exact ⟨y,hy,rfl⟩

#print axioms weakPerfect_closedEmbedding
end CategoryWitness


namespace HereditaryCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

def LindelofTrace (A : Set X) : Prop :=
  ∀ U : Set (Set X), (∀ V∈U, IsOpen V) →
    (∀ x∈A, ∃ V∈U, x∈V) →
    ∃ W⊆U, W.Countable ∧ ∀ x∈A, ∃ V∈W, x∈V

def Perfect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, IsClosed C → IsGδ C

theorem closed_trace (h : LindelofTrace (univ : Set X))
    (A : Set X) (hA : IsClosed A) : LindelofTrace A := by
  classical
  intro U hU hcov
  let V := insert Aᶜ U
  have hV : ∀ O∈V, IsOpen O := by
    intro O hO
    rcases mem_insert_iff.mp hO with he | hm
    · rw [he]
      exact hA.isOpen_compl
    · exact hU O hm
  have hcover : ∀ x∈(univ : Set X), ∃ O∈V, x∈O := by
    intro x _
    by_cases hx : x∈A
    · obtain ⟨O,hO,hxO⟩ := hcov x hx
      exact ⟨O,mem_insert_of_mem _ hO,hxO⟩
    · exact ⟨Aᶜ,mem_insert _ _,hx⟩
  obtain ⟨W,hW,hWc,hWcov⟩ := h V hV hcover
  refine ⟨W∩U,inter_subset_right,hWc.mono inter_subset_left,?_⟩
  intro x hx
  obtain ⟨O,hO,hxO⟩ := hWcov x (mem_univ x)
  rcases mem_insert_iff.mp (hW hO) with he | hm
  · have hbad : x∈Aᶜ := he ▸ hxO
    exact False.elim (hbad hx)
  · exact ⟨O,⟨hO,hm⟩,hxO⟩

theorem countable_union_trace {I : Type*} [Countable I] (A : I → Set X)
    (hA : ∀ i, LindelofTrace (A i)) : LindelofTrace (⋃ i, A i) := by
  classical
  intro U hU hcov
  have hw (i : I) : ∃ W⊆U, W.Countable ∧ ∀ x∈A i, ∃ V∈W, x∈V :=
    hA i U hU (fun x hx => hcov x (mem_iUnion.mpr ⟨i,hx⟩))
  choose W hsub hc hcover using hw
  refine ⟨⋃ i, W i,?_,Set.countable_iUnion hc,?_⟩
  · intro V hV
    obtain ⟨i,hi⟩ := mem_iUnion.mp hV
    exact hsub i hi
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨V,hV,hxV⟩ := hcover i x hi
    exact ⟨V,mem_iUnion.mpr ⟨i,hV⟩,hxV⟩

/-- The finite/countable cover compression of a perfect Lindelof
space extends to every open trace. -/
theorem perfect_open_trace (h : LindelofTrace (univ : Set X))
    (hp : Perfect X) (A : Set X) (hA : IsOpen A) : LindelofTrace A := by
  obtain ⟨T,hT,hTc,he⟩ := hp Aᶜ hA.isClosed_compl
  letI : Countable T := hTc.to_subtype
  have hEq : A=⋃ V : T, V.valᶜ := by
    ext x
    constructor
    · intro hx
      by_contra hn
      have h : x∈⋂₀ T := mem_sInter.mpr (fun V hV => by
        by_contra hv
        exact hn (mem_iUnion.mpr ⟨⟨V,hV⟩,hv⟩))
      rw [← he] at h
      exact h hx
    · intro hx
      obtain ⟨V,hV⟩ := mem_iUnion.mp hx
      by_contra hn
      have h : x∈⋂₀ T := by
        rw [← he]
        exact hn
      exact hV (mem_sInter.mp h V.val V.property)
  rw [hEq]
  exact countable_union_trace _ (fun V => closed_trace h _ (hT V.val V.property).isClosed_compl)

/-- Every subset of a perfect Lindelof space is Lindelof, by
compressing the union of the ambient open cover first. -/
theorem perfect_hereditary_trace (h : LindelofTrace (univ : Set X))
    (hp : Perfect X) (A : Set X) : LindelofTrace A := by
  intro U hU hcov
  have hO : IsOpen (⋃₀ U) := isOpen_sUnion hU
  obtain ⟨W,hW,hWc,hWcov⟩ := perfect_open_trace h hp _ hO U hU
    (fun x hx => mem_sUnion.mp hx)
  exact ⟨W,hW,hWc,fun x hx => hWcov x (mem_sUnion.mpr (hcov x hx))⟩


#print axioms closed_trace
#print axioms countable_union_trace
#print axioms perfect_open_trace
#print axioms perfect_hereditary_trace
end HereditaryCompression


namespace HereditaryCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {L : Type u} [LinearOrder L] [TopologicalSpace L]

/-- A GO space admits convex open refinements and has open strict rays. -/
def ConvexLocal (L : Type u) [LinearOrder L] [TopologicalSpace L] : Prop :=
  (∀ x : L, IsOpen (Ioi x) ∧ IsOpen (Iio x)) ∧
  ∀ x : L, ∀ U : Set L, IsOpen U → x∈U →
    ∃ V : Set L, IsOpen V ∧ x∈V ∧ V⊆U ∧ OrdConnected V

/-- A G-delta singleton has a countable open neighborhood base
in a GO space, including the one-sided isolated cases. -/
theorem gdelta_point_countable_base (hGO : ConvexLocal L)
    (x : L) (hG : IsGδ ({x} : Set L)) :
    ∃ B : Set (Set L), B.Countable ∧ (∀ V∈B, IsOpen V ∧ x∈V) ∧
      ∀ U : Set L, IsOpen U → x∈U → ∃ V∈B, V⊆U := by
  classical
  obtain ⟨T,hT,hTc,he⟩ := hG
  let J := insert (univ : Set L) T
  have hJ : J.Countable := hTc.insert _
  letI : Countable J := hJ.to_subtype
  have hJopen (V : J) : IsOpen V.val := by
    rcases mem_insert_iff.mp V.property with h | h
    · rw [h]
      exact isOpen_univ
    · exact hT _ h
  have hxJ (V : J) : x∈V.val := by
    rcases mem_insert_iff.mp V.property with h | h
    · rw [h]
      exact mem_univ _
    · have hx : x∈⋂₀ T := he ▸ mem_singleton x
      exact mem_sInter.mp hx _ h
  have hw (j : J) : ∃ V : Set L, IsOpen V ∧ x∈V ∧ V⊆j.val ∧ OrdConnected V :=
    hGO.2 x j.val (hJopen j) (hxJ j)
  choose W hWo hWx hWs hWc using hw
  have hsep (y : L) (hy : y≠x) : ∃ j : J, y∉W j := by
    by_contra hn
    have h : y∈⋂₀ T := by
      apply mem_sInter.mpr
      intro V hV
      let j : J := ⟨V,mem_insert_of_mem _ hV⟩
      have hmem : y∈W j := by
        by_contra hyW
        exact hn ⟨j,hyW⟩
      exact hWs j hmem
    rw [← he] at h
    exact hy h
  let A : Set L := if IsOpen (Ici x) then Ici x else univ
  let C : Set L := if IsOpen (Iic x) then Iic x else univ
  have hAo : IsOpen A := by
    unfold A
    split_ifs with h
    · exact h
    · exact isOpen_univ
  have hCo : IsOpen C := by
    unfold C
    split_ifs with h
    · exact h
    · exact isOpen_univ
  have hxA : x∈A := by simp [A]
  have hxC : x∈C := by simp [C]
  let B := range (fun ij : J × J => (W ij.1 ∩ W ij.2) ∩ (A∩C))
  refine ⟨B,Set.countable_range _,?_,?_⟩
  · rintro V ⟨⟨i,j⟩,rfl⟩
    exact ⟨((hWo i).inter (hWo j)).inter (hAo.inter hCo),⟨hWx i,hWx j⟩,hxA,hxC⟩
  · intro U hU hxU
    obtain ⟨V,hVo,hVx,hVU,hVc⟩ := hGO.2 x U hU hxU
    have hleft : ∃ i : J, ∀ y∈W i, y∈A → y≤x → y∈V := by
      by_cases h : ∃ a∈V, a<x
      · obtain ⟨a,ha,hax⟩ := h
        obtain ⟨i,hi⟩ := hsep a (ne_of_lt hax)
        refine ⟨i,?_⟩
        intro y hy _ hyx
        have hay : a<y := by
          by_contra hn
          exact hi ((hWc i).out hy (hWx i) ⟨le_of_not_gt hn,hax.le⟩)
        exact hVc.out ha hVx ⟨hay.le,hyx⟩
      · have hAeq : Ici x = V ∪ Ioi x := by
          ext y
          constructor
          · intro hy
            rcases lt_or_eq_of_le hy with hlt | he
            · exact Or.inr hlt
            · exact Or.inl (he ▸ hVx)
          · rintro (hy | hy)
            · by_contra hn
              exact h ⟨y,hy,lt_of_not_ge hn⟩
            · exact hy.le
        have ho : IsOpen (Ici x) := hAeq ▸ hVo.union (hGO.1 x).1
        refine ⟨⟨univ,mem_insert _ _⟩,?_⟩
        intro y _ hy hyx
        have hxy : x≤y := by simpa [A,ho] using hy
        exact (le_antisymm hyx hxy).symm ▸ hVx
    have hright : ∃ j : J, ∀ y∈W j, y∈C → x≤y → y∈V := by
      by_cases h : ∃ b∈V, x<b
      · obtain ⟨b,hb,hxb⟩ := h
        obtain ⟨j,hj⟩ := hsep b (ne_of_gt hxb)
        refine ⟨j,?_⟩
        intro y hy _ hxy
        have hyb : y<b := by
          by_contra hn
          exact hj ((hWc j).out (hWx j) hy ⟨hxb.le,le_of_not_gt hn⟩)
        exact hVc.out hVx hb ⟨hxy,hyb.le⟩
      · have hCeq : Iic x = V ∪ Iio x := by
          ext y
          constructor
          · intro hy
            rcases lt_or_eq_of_le hy with hlt | he
            · exact Or.inr hlt
            · exact Or.inl (he.symm ▸ hVx)
          · rintro (hy | hy)
            · by_contra hn
              exact h ⟨y,hy,lt_of_not_ge hn⟩
            · exact hy.le
        have ho : IsOpen (Iic x) := hCeq ▸ hVo.union (hGO.1 x).2
        refine ⟨⟨univ,mem_insert _ _⟩,?_⟩
        intro y _ hy hxy
        have hyx : y≤x := by simpa [C,ho] using hy
        exact (le_antisymm hyx hxy).symm ▸ hVx
    obtain ⟨i,hi⟩ := hleft
    obtain ⟨j,hj⟩ := hright
    refine ⟨(W i∩W j)∩(A∩C),⟨(i,j),rfl⟩,?_⟩
    intro y hy
    exact hVU ((le_total y x).elim (hi y hy.1.1 hy.2.1) (hj y hy.1.2 hy.2.2))

theorem perfect_go_countable_base [T1Space L] (hGO : ConvexLocal L)
    (hp : Perfect L) (x : L) :
    ∃ B : Set (Set L), B.Countable ∧ (∀ V∈B, IsOpen V ∧ x∈V) ∧
      ∀ U : Set L, IsOpen U → x∈U → ∃ V∈B, V⊆U :=
  gdelta_point_countable_base hGO x (hp {x} isClosed_singleton)

#print axioms gdelta_point_countable_base
#print axioms perfect_go_countable_base
end HereditaryCompression

namespace MonotoneCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} [TopologicalSpace X]

def Cover (U : Set (Set X)) : Prop :=
  (∀ O∈U, IsOpen O) ∧ ∀ x : X, ∃ O∈U, x∈O
def Refines (V U : Set (Set X)) : Prop :=
  ∀ O∈V, ∃ P∈U, O⊆P
def MonotoneLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ r : Set (Set X) → Set (Set X),
    (∀ U, Cover U → Cover (r U) ∧ (r U).Countable ∧ Refines (r U) U) ∧
    ∀ U V, Cover U → Cover V → Refines U V → Refines (r U) (r V)

theorem monotone_lindelof_trace (h : MonotoneLindelof X) :
    HereditaryCompression.LindelofTrace (univ : Set X) := by
  classical
  obtain ⟨r,hr,_⟩ := h
  intro U hU hcov
  obtain ⟨hR,hRc,hRU⟩ := hr U ⟨hU,fun x => hcov x (mem_univ x)⟩
  have hw (O : r U) : ∃ P∈U, O.val⊆P := hRU _ O.property
  choose pick hp hsub using hw
  letI : Countable (r U) := hRc.to_subtype
  refine ⟨range pick,?_ ,Set.countable_range _,?_⟩
  · rintro P ⟨O,rfl⟩
    exact hp O
  · intro x _
    obtain ⟨O,hO,hx⟩ := hR.2 x
    exact ⟨pick ⟨O,hO⟩,⟨⟨O,hO⟩,rfl⟩,hsub ⟨O,hO⟩ hx⟩

/-- The monotone refinement operator implies countable domination of
neighborhood-pair constraints (Gruenhage Theorem 2.1).
The conclusion holds for every subfamily of the given constraints. -/
theorem monotone_pair_compression (h : MonotoneLindelof X)
    {I : Type v} (x : I → X) (A B : I → Set X)
    (hx : ∀ i, x i∈A i) (hB : ∀ i, IsOpen (B i))
    (hAB : ∀ i, closure (A i)⊆B i) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i) ∧ x i∈W i ∧ W i⊆B i) ∧
      ∀ S : Set I, ∃ D⊆S, D.Countable ∧
        ∀ i∈S, ∃ j∈D, W i⊆B j ∨ Disjoint (W i) (A j) := by
  classical
  obtain ⟨r,hr,hm⟩ := h
  let U (i : I) : Set (Set X) := {B i, (closure (A i))ᶜ}
  have hU (i : I) : Cover (U i) := by
    constructor
    · intro V hV
      rcases mem_insert_iff.mp hV with he | he
      · rw [he]
        exact hB i
      · have he' : V=(closure (A i))ᶜ := he
        rw [he']
        exact isClosed_closure.isOpen_compl
    · intro y
      by_cases hy : y∈B i
      · exact ⟨B i,mem_insert _ _,hy⟩
      · exact ⟨_,mem_insert_of_mem _ rfl,fun h => hy (hAB i h)⟩
  have hw (i : I) : ∃ V∈r (U i), x i∈V := (hr (U i) (hU i)).1.2 (x i)
  choose W hW hxW using hw
  have hlocal (i : I) : IsOpen (W i) ∧ x i∈W i ∧ W i⊆B i := by
    obtain ⟨V,hV,hsub⟩ := (hr (U i) (hU i)).2.2 _ (hW i)
    refine ⟨(hr (U i) (hU i)).1.1 _ (hW i),hxW i,?_⟩
    rcases mem_insert_iff.mp hV with he | he
    · simpa [he] using hsub
    · have he' : V=(closure (A i))ᶜ := he
      have hbad : x i∈(closure (A i))ᶜ := he' ▸ hsub (hxW i)
      exact False.elim (hbad (subset_closure (hx i)))
  refine ⟨W,hlocal,?_⟩
  intro S
  by_cases hs : S.Nonempty
  · let V : Set (Set X) := ⋃ i : S, U i.val
    have hV : Cover V := by
      constructor
      · intro P hP
        obtain ⟨i,hi⟩ := mem_iUnion.mp hP
        exact (hU i.val).1 P hi
      · intro y
        obtain ⟨i,hi⟩ := hs
        obtain ⟨P,hP,hy⟩ := (hU i).2 y
        exact ⟨P,mem_iUnion.mpr ⟨⟨i,hi⟩,hP⟩,hy⟩
    have hchoose (P : r V) : ∃ j∈S, P.val⊆B j ∨ Disjoint P.val (A j) := by
      obtain ⟨Q,hQ,hPQ⟩ := (hr V hV).2.2 P.val P.property
      obtain ⟨j,hj⟩ := mem_iUnion.mp hQ
      refine ⟨j.val,j.property,?_⟩
      rcases mem_insert_iff.mp hj with he | he
      · exact Or.inl (he ▸ hPQ)
      · have he' : Q=(closure (A j.val))ᶜ := he
        exact Or.inr (Set.disjoint_left.mpr (fun y hy hyA =>
          (he' ▸ hPQ hy) (subset_closure hyA)))
    choose pick hp hcompat using hchoose
    letI : Countable (r V) := (hr V hV).2.1.to_subtype
    refine ⟨range pick,?_,Set.countable_range _,?_⟩
    · rintro j ⟨P,rfl⟩
      exact hp P
    · intro i hi
      have hUV : Refines (U i) V := fun P hP =>
        ⟨P,mem_iUnion.mpr ⟨⟨i,hi⟩,hP⟩,Subset.rfl⟩
      obtain ⟨P,hP,hsub⟩ := hm (U i) V (hU i) hV hUV (W i) (hW i)
      refine ⟨pick ⟨P,hP⟩,⟨⟨P,hP⟩,rfl⟩,?_⟩
      rcases hcompat ⟨P,hP⟩ with h | h
      · exact Or.inl (hsub.trans h)
      · exact Or.inr (h.mono_left hsub)
  · exact ⟨∅,empty_subset _,Set.countable_empty,fun i hi => False.elim (hs ⟨i,hi⟩)⟩

#print axioms monotone_lindelof_trace
#print axioms monotone_pair_compression
end MonotoneCompression


namespace HereditaryCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Hereditary countable compression excludes uncountable disjoint
families: apply the cover certificate to their open union. -/
theorem hereditary_trace_ccc (h : ∀ A : Set X, LindelofTrace A) :
    ConePruning.CCC X := by
  intro U hU hdis
  obtain ⟨W,hW,hWc,hcov⟩ := h (⋃₀ U) U (fun V hV => (hU V hV).1)
    (fun x hx => mem_sUnion.mp hx)
  apply hWc.mono
  intro V hV
  obtain ⟨x,hx⟩ := (hU V hV).2
  obtain ⟨P,hP,hxP⟩ := hcov x (mem_sUnion.mpr ⟨V,hV,hx⟩)
  have he : V=P := by
    by_contra hn
    exact Set.disjoint_left.mp (hdis hV (hW hP) hn) hx hxP
  exact he.symm ▸ hP

/-- The converse of perfect_hereditary_trace for regular spaces:
shrink locally away from a closed set, then compress to countably
many closed witnesses on its complement. -/
theorem hereditary_trace_perfect (h : ∀ A : Set X, LindelofTrace A)
    (hshrink : ∀ C : Set X, IsClosed C → ∀ x∉C,
      ∃ V : Set X, IsOpen V ∧ x∈V ∧ Disjoint (closure V) C) :
    Perfect X := by
  intro C hC
  let U : Set (Set X) := {V | IsOpen V ∧ Disjoint (closure V) C}
  have hcov : ∀ x∈Cᶜ, ∃ V∈U, x∈V := by
    intro x hx
    obtain ⟨V,hV,hxV,hd⟩ := hshrink C hC x hx
    exact ⟨V,⟨hV,hd⟩,hxV⟩
  obtain ⟨W,hW,hWc,hWcov⟩ := h Cᶜ U (fun V hV => hV.1) hcov
  let T : Set (Set X) := (fun V : Set X => (closure V)ᶜ) '' W
  refine ⟨T,?_,hWc.image _,?_⟩
  · rintro V ⟨P,_,rfl⟩
    exact isClosed_closure.isOpen_compl
  · ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro V ⟨P,hP,rfl⟩
      exact fun hcl => Set.disjoint_left.mp (hW hP).2 hcl hx
    · intro hx
      by_contra hn
      obtain ⟨V,hV,hxV⟩ := hWcov x hn
      exact (mem_sInter.mp hx _ ⟨V,hV,rfl⟩) (subset_closure hxV)

theorem regular_hereditary_perfect [RegularSpace X]
    (h : ∀ A : Set X, LindelofTrace A) : Perfect X := by
  apply hereditary_trace_perfect h
  intro C hC x hx
  obtain ⟨V,hV,hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp (hC.isOpen_compl.mem_nhds hx)
  exact ⟨V,hV.2,hV.1,Set.disjoint_left.mpr (fun _ hv hc => hsub hv hc)⟩

/-- Transfer cover compression along an embedding, expressed by
the open-trace identity alone. Injectivity is not necessary here. -/
theorem lindelof_image_trace_lift {Y : Type*} [TopologicalSpace Y]
    (f : Y → X) (h : LindelofTrace (range f))
    (hopen : ∀ U : Set Y, IsOpen U → ∃ V : Set X, IsOpen V ∧ f ⁻¹' V=U) :
    LindelofTrace (univ : Set Y) := by
  classical
  intro U hU hcov
  have hw (O : U) : ∃ V : Set X, IsOpen V ∧ f ⁻¹' V=O.val := hopen _ (hU _ O.property)
  choose V hV he using hw
  let T : Set (Set X) := range V
  have hT : ∀ P∈T, IsOpen P := by
    rintro P ⟨O,rfl⟩
    exact hV O
  have hcovT : ∀ x∈range f, ∃ P∈T, x∈P := by
    rintro x ⟨y,rfl⟩
    obtain ⟨O,hO,hy⟩ := hcov y (mem_univ y)
    refine ⟨V ⟨O,hO⟩,⟨⟨O,hO⟩,rfl⟩,?_⟩
    change y∈f ⁻¹' V ⟨O,hO⟩
    rw [he]
    exact hy
  obtain ⟨W,hW,hWc,hWcov⟩ := h T hT hcovT
  have hp (P : W) : ∃ O : U, V O=P.val := hW P.property
  choose pick hpick using hp
  letI : Countable W := hWc.to_subtype
  let S : Set (Set Y) := range (fun P : W => (pick P).val)
  refine ⟨S,?_,Set.countable_range _,?_⟩
  · rintro O ⟨P,rfl⟩
    exact (pick P).property
  · intro y _
    obtain ⟨P,hP,hy⟩ := hWcov (f y) ⟨y,rfl⟩
    refine ⟨(pick ⟨P,hP⟩).val,⟨⟨P,hP⟩,rfl⟩,?_⟩
    rw [← he (pick ⟨P,hP⟩),hpick]
    exact hy

#print axioms hereditary_trace_ccc
#print axioms regular_hereditary_perfect
#print axioms lindelof_image_trace_lift
end HereditaryCompression


namespace HereditaryCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem perfect_embedding (f : Y → X) (hf : IsEmbedding f)
    (hp : Perfect X) : Perfect Y := by
  intro A hA
  have he : f ⁻¹' closure (f '' A)=A := by
    rw [← hf.isInducing.closure_eq_preimage_closure_image,hA.closure_eq]
  rw [← he]
  exact CategoryWitness.gdelta_preimage f hf.continuous (hp _ isClosed_closure)

omit [TopologicalSpace Y] in
/-- Weak perfection already implies countable pseudocharacter at
every point; in ordered spaces this suffices for first countability. -/
theorem weakPerfect_gdelta_point [T1Space X] (h : CategoryWitness.WeakPerfect X)
    (x : X) : IsGδ ({x} : Set X) := by
  obtain ⟨D,hD,hcl⟩ := h {x} isClosed_singleton
  have hsub : D⊆{x} := hcl ▸ subset_closure
  have hx : x∈D := by
    by_contra hn
    have he : D=∅ := by
      ext y
      constructor
      · intro hy
        have he : y=x := hsub hy
        exact False.elim (hn (he ▸ hy))
      · intro hy
        exact False.elim hy
    rw [he,closure_empty] at hcl
    exact (show x∉(∅ : Set X) by simp) (hcl.symm ▸ mem_singleton x)
  have he : D={x} := Subset.antisymm hsub (singleton_subset_iff.mpr hx)
  exact he ▸ hD

theorem weakPerfect_go_countable_base {L : Type u} [LinearOrder L] [TopologicalSpace L]
    [T1Space L] (hGO : ConvexLocal L) (hp : CategoryWitness.WeakPerfect L)
    (x : L) :
    ∃ B : Set (Set L), B.Countable ∧ (∀ V∈B, IsOpen V ∧ x∈V) ∧
      ∀ U : Set L, IsOpen U → x∈U → ∃ V∈B, V⊆U :=
  gdelta_point_countable_base hGO x (weakPerfect_gdelta_point hp x)

end HereditaryCompression

namespace MonotoneCompression
open Set Topology HereditaryCompression
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- P14 reduction: the only imported assertion is Gruenhage's
first-countable Lindelof GO theorem, expressed for the subspace Y. -/
theorem P14_of_firstCountable_lindelof [LinearOrder Y] [T1Space Y]
    (f : Y → X) (hf : IsEmbedding f)
    (hopen : ∀ U : Set Y, IsOpen U → ∃ V : Set X, IsOpen V ∧ f ⁻¹' V=U)
    (hX : MonotoneLindelof X) (hp : Perfect X)
    (hGO : ConvexLocal Y)
    (hGruenhage : LindelofTrace (univ : Set Y) →
      (∀ x : Y, ∃ B : Set (Set Y), B.Countable ∧
        (∀ V∈B, IsOpen V ∧ x∈V) ∧
        ∀ U : Set Y, IsOpen U → x∈U → ∃ V∈B, V⊆U) →
      MonotoneLindelof Y) : MonotoneLindelof Y := by
  apply hGruenhage
  · exact lindelof_image_trace_lift f
      (perfect_hereditary_trace (monotone_lindelof_trace hX) hp (range f)) hopen
  · exact perfect_go_countable_base hGO (perfect_embedding f hf hp)

#print axioms HereditaryCompression.perfect_embedding
#print axioms HereditaryCompression.weakPerfect_gdelta_point
#print axioms HereditaryCompression.weakPerfect_go_countable_base
#print axioms P14_of_firstCountable_lindelof
end MonotoneCompression


namespace PointCountableCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} [TopologicalSpace X]

def PC (B : Set (Set X)) : Prop := ∀ x : X, {V ∈ B | x∈V}.Countable
def Base (B : Set (Set X)) : Prop :=
  (∀ V∈B, IsOpen V) ∧ ∀ x : X, ∀ U : Set X, IsOpen U → x∈U →
    ∃ V∈B, x∈V ∧ V⊆U

/-- Local bases glue along any point-countable open cover.
The global base has point-countable fibers by a countable union. -/
theorem glue (C : Set (Set X)) (hC : PC C)
    (hcover : ∀ x : X, ∃ U∈C, x∈U)
    (B : C → Set (Set X))
    (hB : ∀ U, PC (B U))
    (hsub : ∀ U, ∀ V∈B U, V⊆U.val)
    (hopen : ∀ U, ∀ V∈B U, IsOpen V)
    (hlocal : ∀ U : C, ∀ x∈U.val, ∀ V : Set X, IsOpen V → x∈V →
      ∃ W∈B U, x∈W ∧ W⊆V) :
    ∃ A : Set (Set X), PC A ∧ Base A := by
  let A := ⋃ U : C, B U
  refine ⟨A,?_,?_,?_⟩
  · intro x
    let I : Set C := {U | x∈U.val}
    have hi : I.Countable := by
      let g : I → {U ∈ C | x∈U} := fun U =>
        ⟨U.val.val,U.val.property,U.property⟩
      letI : Countable {U ∈ C | x∈U} := (hC x).to_subtype
      have hg : Function.Injective g := by
        intro a b he
        have he' : a.val.val = b.val.val := congrArg (fun z : {U ∈ C | x∈U} => z.val) he
        exact Subtype.ext (Subtype.ext he')
      letI : Countable I := hg.countable
      exact Set.to_countable I
    letI : Countable I := hi.to_subtype
    apply (Set.countable_iUnion (fun U : I => hB U.val x)).mono
    rintro V ⟨hV,hxV⟩
    obtain ⟨U,hUV⟩ := mem_iUnion.mp hV
    exact mem_iUnion.mpr ⟨⟨U,hsub U V hUV hxV⟩,hUV,hxV⟩
  · intro V hV
    obtain ⟨U,hUV⟩ := mem_iUnion.mp hV
    exact hopen U V hUV
  · intro x U hU hx
    obtain ⟨V,hV,hxV⟩ := hcover x
    obtain ⟨W,hW,hxW,hWU⟩ := hlocal ⟨V,hV⟩ x hxV U hU hx
    exact ⟨W,mem_iUnion.mpr ⟨⟨V,hV⟩,hW⟩,hxW,hWU⟩

omit [TopologicalSpace X] in
theorem pair_intersections_pc (C : Set (Set X)) (hC : PC C) :
    PC {W | ∃ U∈C, ∃ V∈C, W=U∩V} := by
  intro x
  let I := {U∈C | x∈U}
  letI : Countable I := (hC x).to_subtype
  let g (p : I × I) : Set X := p.1.val ∩ p.2.val
  apply (Set.countable_range g).mono
  rintro W ⟨⟨U,hU,V,hV,rfl⟩,hx⟩
  exact ⟨(⟨U,hU,hx.1⟩,⟨V,hV,hx.2⟩),rfl⟩

section Ordered
variable [LinearOrder X]

/-- Every finite interval test at x is compressed to two members of
a point-countable convex separating family. -/
theorem convex_pair_base (C : Set (Set X))
    (hC : PC C) (hopen : ∀ V∈C, IsOpen V)
    (hconv : ∀ V∈C, OrdConnected V)
    (hcover : ∀ x : X, ∃ V∈C, x∈V)
    (hsep : ∀ x y : X, x≠y → ∃ V∈C, x∈V ∧ y∉V)
    (hinterval : ∀ x : X, ∀ U : Set X, IsOpen U → x∈U →
      ∃ a b : Option X,
        (∀ l, a=some l → l<x) ∧ (∀ r, b=some r → x<r) ∧
        {y | (∀ l, a=some l → l<y) ∧ (∀ r, b=some r → y<r)}⊆U) :
    ∃ B : Set (Set X), PC B ∧ Base B := by
  let B : Set (Set X) := {W | ∃ U∈C, ∃ V∈C, W=U∩V}
  refine ⟨B,pair_intersections_pc C hC,?_,?_⟩
  · rintro W ⟨U,hU,V,hV,rfl⟩
    exact (hopen U hU).inter (hopen V hV)
  · intro x U hU hx
    obtain ⟨a,b,ha,hb,hsub⟩ := hinterval x U hU hx
    have hleft : ∃ V∈C, x∈V ∧ ∀ y∈V, ∀ l, a=some l → l<y := by
      cases a with
      | none =>
        obtain ⟨V,hV,hxV⟩ := hcover x
        exact ⟨V,hV,hxV,fun y hy l he => by cases he⟩
      | some l =>
        have hl := ha l rfl
        obtain ⟨V,hV,hxV,hlV⟩ := hsep x l (ne_of_gt hl)
        refine ⟨V,hV,hxV,?_⟩
        intro y hy k he
        have hek : l=k := Option.some.inj he
        subst k
        by_contra hn
        exact hlV ((hconv V hV).out hy hxV ⟨le_of_not_gt hn,hl.le⟩)
    have hright : ∃ V∈C, x∈V ∧ ∀ y∈V, ∀ r, b=some r → y<r := by
      cases b with
      | none =>
        obtain ⟨V,hV,hxV⟩ := hcover x
        exact ⟨V,hV,hxV,fun y hy r he => by cases he⟩
      | some r =>
        have hr := hb r rfl
        obtain ⟨V,hV,hxV,hrV⟩ := hsep x r (ne_of_lt hr)
        refine ⟨V,hV,hxV,?_⟩
        intro y hy k he
        have hek : r=k := Option.some.inj he
        subst k
        by_contra hn
        exact hrV ((hconv V hV).out hxV hy ⟨hr.le,le_of_not_gt hn⟩)
    obtain ⟨V,hV,hxV,hVl⟩ := hleft
    obtain ⟨W,hW,hxW,hWr⟩ := hright
    exact ⟨V∩W,⟨V,hV,W,hW,rfl⟩,⟨hxV,hxW⟩,
      fun y hy => hsub ⟨hVl y hy.1,hWr y hy.2⟩⟩

end Ordered
#print axioms glue
#print axioms pair_intersections_pc
#print axioms convex_pair_base
end PointCountableCompression


namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {I : Type v} [TopologicalSpace X]

/-- Arbitrarily many countable constraint families glue to a single
G-delta when their open carriers are disjoint. The carrier identifies
the witness index, so no countability of I is needed. -/
theorem disjoint_gdelta_glue (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i≠j → Disjoint (U i) (U j))
    (D : I → Set X) (hsub : ∀ i, D i⊆U i)
    (hD : ∀ i, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ D i=⋂ n, V n) :
    IsGδ (⋃ i, D i) := by
  classical
  choose V hV he using hD
  let W (n : ℕ) : Set X := ⋃ i, U i ∩ V i n
  have hW (n : ℕ) : IsOpen (W n) :=
    isOpen_iUnion (fun i => (hU i).inter (hV i n))
  have heq : (⋃ i, D i)=⋂ n, W n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      apply mem_iInter.mpr
      intro n
      exact mem_iUnion.mpr ⟨i,hsub i hi,mem_iInter.mp (he i ▸ hi) n⟩
    · intro hx
      obtain ⟨i,hi,hVi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
      have hmem : x∈D i := by
        rw [he i]
        apply mem_iInter.mpr
        intro n
        obtain ⟨j,hj,hVj⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
        have hij : i=j := by
          by_contra hn
          exact Set.disjoint_left.mp (hd i j hn) hi hj
        exact hij.symm ▸ hVj
      exact mem_iUnion.mpr ⟨i,hmem⟩
  refine ⟨range W,?_,Set.countable_range _,?_⟩
  · rintro O ⟨n,rfl⟩
    exact hW n
  · rw [heq]
    ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro O ⟨n,rfl⟩
      exact mem_iInter.mp hx n
    · intro hx
      exact mem_iInter.mpr (fun n => mem_sInter.mp hx _ ⟨n,rfl⟩)

/-- Disjoint carriers can be selected for relatively discrete
families via the point-neighborhood form of monotone normality. -/
theorem monotone_disjoint_carriers
    (H : X → Set X → Set X)
    (hopen : ∀ x O, IsOpen O → x∈O → IsOpen (H x O) ∧ x∈H x O ∧ H x O⊆O)
    (hsep : ∀ x y O P, IsOpen O → IsOpen P → x∈O → y∈P →
      x∉P → y∉O → Disjoint (H x O) (H y P))
    (D : Set X)
    (hdisc : ∀ x∈D, ∃ U : Set X, IsOpen U ∧ x∈U ∧
      ∀ y∈D, y∈U → y=x) :
    ∃ V : D → Set X, (∀ d, IsOpen (V d) ∧ d.val∈V d) ∧
      ∀ d e : D, d≠e → Disjoint (V d) (V e) := by
  classical
  have hw (d : D) := hdisc d.val d.property
  choose U hU hUx hUd using hw
  refine ⟨fun d => H d.val (U d),fun d => ⟨(hopen _ _ (hU d) (hUx d)).1,
    (hopen _ _ (hU d) (hUx d)).2.1⟩,?_⟩
  intro d e hne
  exact hsep _ _ _ _ (hU d) (hU e) (hUx d) (hUx e)
    (fun h => hne (Subtype.ext (hUd e d.val d.property h)))
    (fun h => hne (Subtype.ext (hUd d e.val e.property h).symm))

/-- A relatively discrete set with disjoint open carriers and
countable singleton tests is a G-delta. -/
theorem discrete_gdelta_of_carriers (D : Set X)
    (U : D → Set X) (hU : ∀ d, IsOpen (U d) ∧ d.val∈U d)
    (hd : ∀ d e : D, d≠e → Disjoint (U d) (U e))
    (hp : ∀ x∈D, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ {x}=⋂ n, V n) :
    IsGδ D := by
  have h := disjoint_gdelta_glue U (fun d => (hU d).1) hd
    (fun d : D => {d.val}) (fun d => singleton_subset_iff.mpr (hU d).2)
    (fun d => hp d.val d.property)
  have he : (⋃ d : D, ({d.val} : Set X))=D := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      have hx' : x=d.val := hd
      exact hx'.symm ▸ d.property
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
  exact he ▸ h

/-- If closed traces have dense relatively discrete witnesses,
the monotone separation operator and countable point tests imply
weak perfection. In particular this recovers the scattered case. -/
theorem weakPerfect_of_discrete_traces
    (H : X → Set X → Set X)
    (hopen : ∀ x O, IsOpen O → x∈O → IsOpen (H x O) ∧ x∈H x O ∧ H x O⊆O)
    (hsep : ∀ x y O P, IsOpen O → IsOpen P → x∈O → y∈P →
      x∉P → y∉O → Disjoint (H x O) (H y P))
    (hp : ∀ x : X, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ {x}=⋂ n, V n)
    (hdisc : ∀ C : Set X, IsClosed C → ∃ D : Set X, closure D=C ∧
      ∀ x∈D, ∃ U : Set X, IsOpen U ∧ x∈U ∧ ∀ y∈D, y∈U → y=x) :
    WeakPerfect X := by
  intro C hC
  obtain ⟨D,hcl,hD⟩ := hdisc C hC
  obtain ⟨U,hU,hd⟩ := monotone_disjoint_carriers H hopen hsep D hD
  exact ⟨D,discrete_gdelta_of_carriers D U hU hd (fun x _ => hp x),hcl⟩

#print axioms disjoint_gdelta_glue
#print axioms monotone_disjoint_carriers
#print axioms discrete_gdelta_of_carriers
#print axioms weakPerfect_of_discrete_traces
end CategoryWitness


namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {I : Type v} [TopologicalSpace X]

/-- Finite multiplicity, rather than disjointness, suffices to
synchronize decreasing countable constraints. -/
theorem pointFinite_gdelta_glue (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hfin : ∀ x : X, ({i | x∈U i} : Set I).Finite)
    (D : I → Set X) (hsub : ∀ i, D i⊆U i)
    (V : I → ℕ → Set X) (hV : ∀ i n, IsOpen (V i n))
    (hmono : ∀ (i : I) (n m : ℕ), n ≤ m → V i m ⊆ V i n)
    (he : ∀ i, D i=⋂ n, V i n) :
    IsGδ (⋃ i, D i) := by
  classical
  let W (n : ℕ) : Set X := ⋃ i, U i ∩ V i n
  have hW (n : ℕ) : IsOpen (W n) :=
    isOpen_iUnion (fun i => (hU i).inter (hV i n))
  have heq : (⋃ i, D i)=⋂ n, W n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iInter.mpr (fun n =>
        mem_iUnion.mpr ⟨i,hsub i hi,mem_iInter.mp (he i ▸ hi) n⟩)
    · intro hx
      by_contra hn
      let F := (hfin x).toFinset
      have hw (i : I) : ∃ n : ℕ, x∉V i n := by
        by_contra h
        apply hn
        refine mem_iUnion.mpr ⟨i,?_⟩
        rw [he i]
        exact mem_iInter.mpr (fun n => by
          by_contra hbad
          exact h ⟨n,hbad⟩)
      choose k hk using hw
      obtain ⟨i,hi,hVi⟩ := mem_iUnion.mp (mem_iInter.mp hx (F.sup k))
      have hiF : i∈F := (hfin x).mem_toFinset.mpr hi
      exact hk i (hmono i (k i) (F.sup k) (Finset.le_sup hiF) hVi)
  refine ⟨range W,?_,Set.countable_range _,?_⟩
  · rintro O ⟨n,rfl⟩
    exact hW n
  · rw [heq]
    ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro O ⟨n,rfl⟩
      exact mem_iInter.mp hx n
    · intro hx
      exact mem_iInter.mpr (fun n => mem_sInter.mp hx _ ⟨n,rfl⟩)

/-- Every countable family of open constraints admits decreasing
finite-intersection tests, without any separation assumption. -/
theorem decreasing_tests (V : ℕ → Set X) (hV : ∀ n, IsOpen (V n)) :
    ∃ W : ℕ → Set X, (∀ n, IsOpen (W n)) ∧
      (∀ n m : ℕ, n ≤ m → W m ⊆ W n) ∧ (⋂ n, W n) = ⋂ n, V n := by
  let W (n : ℕ) := ⋂ i : Fin (n+1), V i.val
  refine ⟨W,fun n => isOpen_iInter_of_finite (fun i => hV i.val),?_,?_⟩
  · intro n m hnm x hx
    apply mem_iInter.mpr
    intro i
    exact mem_iInter.mp hx ⟨i.val,by omega⟩
  · ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun n => mem_iInter.mp (mem_iInter.mp hx n) ⟨n,by omega⟩)
    · intro hx
      exact mem_iInter.mpr (fun n => mem_iInter.mpr (fun i => mem_iInter.mp hx i.val))

theorem pointFinite_gdelta_glue_general (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hfin : ∀ x : X, ({i | x∈U i} : Set I).Finite)
    (D : I → Set X) (hsub : ∀ i, D i⊆U i)
    (hD : ∀ i, ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ D i=⋂ n, V n) :
    IsGδ (⋃ i, D i) := by
  classical
  choose V hV he using hD
  have hw (i : I) := decreasing_tests (V i) (hV i)
  choose W hW hm hEq using hw
  exact pointFinite_gdelta_glue U hU hfin D hsub W hW hm
    (fun i => (he i).trans (hEq i).symm)

/-- An exact trace obstruction for dense G-delta selection:
meager-in-itself spaces with a countable pi-base and G-delta
singletons have a countable dense G-delta witness. The proof
diagonalizes against a countable closed nowhere-dense cover. -/
theorem meager_piBase_dense_gdelta (P : ℕ → Set X)
    (hP : ∀ n, IsOpen (P n) ∧ (P n).Nonempty)
    (hbase : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n, P n⊆U)
    (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n))
    (havoid : ∀ n, Dense (F n)ᶜ)
    (hcover : ∀ x : X, ∃ n, x∈F n)
    (hp : ∀ x : X, IsGδ ({x} : Set X)) :
    ∃ D : Set X, D.Countable ∧ Dense D ∧ IsGδ D := by
  classical
  have hw (n : ℕ) : ∃ x∈P n, ∀ i≤n, x∉F i := by
    let Q : ℕ → Set X := fun m => P n ∩ ⋂ i : Fin (m+1), (F i.val)ᶜ
    have hQ (m : ℕ) : IsOpen (Q m) :=
      (hP n).1.inter (isOpen_iInter_of_finite (fun i => (hF i.val).isOpen_compl))
    have hne (m : ℕ) : (Q m).Nonempty := by
      induction m with
      | zero =>
        obtain ⟨x,hx⟩ := (hP n).2
        obtain ⟨z,hz,hzF⟩ := mem_closure_iff.mp (havoid 0 x) (P n) (hP n).1 hx
        exact ⟨z,hz,mem_iInter.mpr (fun i => by
          have hi : i.val=0 := by omega
          simpa [hi] using hzF)⟩
      | succ m ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨z,hz,hzF⟩ := mem_closure_iff.mp (havoid (m+1) x) (Q m) (hQ m) hx
        refine ⟨z,hz.1,mem_iInter.mpr (fun i => ?_)⟩
        by_cases hi : i.val=m+1
        · simpa [hi] using hzF
        · exact mem_iInter.mp hz.2 ⟨i.val,by omega⟩
    obtain ⟨x,hx,hxF⟩ := hne n
    exact ⟨x,hx,fun i hi => mem_iInter.mp hxF ⟨i,by omega⟩⟩
  choose d hd hdF using hw
  let D : Set X := range d
  have hDense : Dense D := by
    intro x
    apply mem_closure_iff.mpr
    intro U hU hx
    obtain ⟨n,hn⟩ := hbase U hU ⟨x,hx⟩
    exact ⟨d n,hn (hd n),⟨n,rfl⟩⟩
  have htrace (n : ℕ) : (F n∩D).Finite := by
    apply ((Finset.range n).finite_toSet.image d).subset
    rintro x ⟨hx,k,rfl⟩
    have hk : k<n := by
      by_contra hn
      exact hdF k n (le_of_not_gt hn) hx
    exact ⟨k,Finset.mem_range.mpr hk,rfl⟩
  have hG (n : ℕ) : IsGδ ((F n∩D) ∪ (F n)ᶜ) := by
    have hfinite (S : Finset X) : IsGδ (↑S : Set X) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.coe_insert, ← singleton_union]
        exact (hp a).union ih
    have ht : IsGδ (F n∩D) := by
      simpa only [Set.Finite.coe_toFinset] using hfinite (htrace n).toFinset
    exact ht.union (hF n).isOpen_compl.isGδ
  have he : D=⋂ n, (F n∩D) ∪ (F n)ᶜ := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun n => by
        by_cases hf : x∈F n
        · exact Or.inl ⟨hf,hx⟩
        · exact Or.inr hf)
    · intro hx
      obtain ⟨n,hn⟩ := hcover x
      exact ((mem_iInter.mp hx n).resolve_right (fun h => h hn)).2
  refine ⟨D,Set.countable_range _,hDense,?_⟩
  rw [he]
  exact IsGδ.iInter hG

#print axioms pointFinite_gdelta_glue
#print axioms decreasing_tests
#print axioms pointFinite_gdelta_glue_general
#print axioms meager_piBase_dense_gdelta
end CategoryWitness


namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {I : Type v} [TopologicalSpace X] [TopologicalSpace I]

/-- Compactness of the active witness fiber replaces finite
multiplicity. The previously verified finite-realizability theorem
is applied on the index space, not on the original space. -/
theorem compactCarrier_gdelta_glue (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hK : ∀ x : X, IsCompact {i : I | x∈U i})
    (D : I → Set X) (hsub : ∀ i, D i⊆U i)
    (V : I → ℕ → Set X) (hV : ∀ i n, IsOpen (V i n))
    (hclosed : ∀ (x : X) (n : ℕ), IsClosed {i : I | x∈V i n})
    (hmono : ∀ (i : I) (n m : ℕ), n ≤ m → V i m ⊆ V i n)
    (he : ∀ i, D i=⋂ n, V i n) :
    IsGδ (⋃ i, D i) := by
  let W (n : ℕ) : Set X := ⋃ i, U i ∩ V i n
  have hW (n : ℕ) : IsOpen (W n) :=
    isOpen_iUnion (fun i => (hU i).inter (hV i n))
  have heq : (⋃ i, D i)=⋂ n, W n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iInter.mpr (fun n =>
        mem_iUnion.mpr ⟨i,hsub i hi,mem_iInter.mp (he i ▸ hi) n⟩)
    · intro hx
      let K : Set I := {i | x∈U i}
      let C (n : ℕ) : Set I := {i | x∈V i n}
      have hn (n : ℕ) : (K∩C n).Nonempty := by
        obtain ⟨i,hi,hV⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
        exact ⟨i,hi,hV⟩
      have hf : ConstraintCompression.FiniteRealizable K C :=
        ConstraintCompression.decreasing_finiteRealizable K C
          (fun n m hnm i hi => hmono i n m hnm hi) hn
      obtain ⟨i,_,hi⟩ :=
        ConstraintCompression.compact_compressed K (hK x) C (hclosed x) hf
      exact mem_iUnion.mpr ⟨i,(he i).symm ▸ mem_iInter.mpr hi⟩
  refine ⟨range W,?_,Set.countable_range _,?_⟩
  · rintro O ⟨n,rfl⟩
    exact hW n
  · rw [heq]
    ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro O ⟨n,rfl⟩
      exact mem_iInter.mp hx n
    · intro hx
      exact mem_iInter.mpr (fun n => mem_sInter.mp hx _ ⟨n,rfl⟩)

#print axioms compactCarrier_gdelta_glue
end CategoryWitness


namespace ConstraintCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Countably compact trace, in countable open-cover formulation.
This concerns the trace topology and does not assume ambient
compactness. -/
def CountableCoverCompact (K : Set X) : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → K⊆⋃ n, U n →
    ∃ F : Finset ℕ, K⊆⋃ n∈F, U n

theorem countableCover_of_compact (K : Set X) (hK : IsCompact K) :
    CountableCoverCompact K := by
  intro U hU hcov
  exact hK.elim_finite_subcover U hU hcov

theorem countableCover_iff_compressed (K : Set X) :
    CountableCoverCompact K ↔
      ∀ C : ℕ → Set X, (∀ n, IsClosed (C n)) → Compressed K C := by
  classical
  constructor
  · intro h C hC hfin
    by_contra hn
    have hcov : K⊆⋃ n, (C n)ᶜ := by
      intro x hx
      by_contra hmiss
      apply hn
      refine ⟨x,hx,?_⟩
      intro n
      by_contra hbad
      exact hmiss (mem_iUnion.mpr ⟨n,hbad⟩)
    obtain ⟨F,hF⟩ := h _ (fun n => (hC n).isOpen_compl) hcov
    obtain ⟨x,hx,hall⟩ := hfin F
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hnF,hxC⟩ := mem_iUnion.mp hn
    exact hxC (hall n hnF)
  · intro h U hU hcov
    by_contra hn
    let C : ℕ → Set X := fun n => (U n)ᶜ
    have hfin : FiniteRealizable K C := by
      intro F
      by_contra hbad
      apply hn
      refine ⟨F,?_⟩
      intro x hx
      by_contra hmiss
      apply hbad
      refine ⟨x,hx,?_⟩
      intro n hnF hxU
      exact hmiss (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnF,hxU⟩⟩)
    obtain ⟨x,hx,hall⟩ := h C (fun n => (hU n).isClosed_compl) hfin
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov hx)
    exact hall n hn

theorem countableCover_nested_realize (K : Set X) (hK : CountableCoverCompact K)
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (hmono : ∀ n m : ℕ, n ≤ m → C m ⊆ C n)
    (hne : ∀ n, (K∩C n).Nonempty) : Realizable K C :=
  (countableCover_iff_compressed K).mp hK C hC
    (decreasing_finiteRealizable K C hmono hne)

#print axioms countableCover_of_compact
#print axioms countableCover_iff_compressed
#print axioms countableCover_nested_realize
end ConstraintCompression

namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {I : Type v} [TopologicalSpace X] [TopologicalSpace I]

/-- For a countable family of tests, countably compact witness fibers
are enough; ambient compactness and finite multiplicity can both be
dropped. -/
theorem countableCompactCarrier_gdelta_glue (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hK : ∀ x : X, ConstraintCompression.CountableCoverCompact {i : I | x∈U i})
    (D : I → Set X) (hsub : ∀ i, D i⊆U i)
    (V : I → ℕ → Set X) (hV : ∀ i n, IsOpen (V i n))
    (hclosed : ∀ (x : X) (n : ℕ), IsClosed {i : I | x∈V i n})
    (hmono : ∀ (i : I) (n m : ℕ), n ≤ m → V i m ⊆ V i n)
    (he : ∀ i, D i=⋂ n, V i n) :
    IsGδ (⋃ i, D i) := by
  let W (n : ℕ) : Set X := ⋃ i, U i ∩ V i n
  have hW (n : ℕ) : IsOpen (W n) :=
    isOpen_iUnion (fun i => (hU i).inter (hV i n))
  have heq : (⋃ i, D i)=⋂ n, W n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iInter.mpr (fun n =>
        mem_iUnion.mpr ⟨i,hsub i hi,mem_iInter.mp (he i ▸ hi) n⟩)
    · intro hx
      let K : Set I := {i | x∈U i}
      let C (n : ℕ) : Set I := {i | x∈V i n}
      have hn (n : ℕ) : (K∩C n).Nonempty := by
        obtain ⟨i,hi,hV⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
        exact ⟨i,hi,hV⟩
      obtain ⟨i,_,hi⟩ := ConstraintCompression.countableCover_nested_realize
        K (hK x) C (hclosed x)
        (fun n m hnm i hi => hmono i n m hnm hi) hn
      exact mem_iUnion.mpr ⟨i,(he i).symm ▸ mem_iInter.mpr hi⟩
  refine ⟨range W,?_,Set.countable_range _,?_⟩
  · rintro O ⟨n,rfl⟩
    exact hW n
  · rw [heq]
    ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro O ⟨n,rfl⟩
      exact mem_iInter.mp hx n
    · intro hx
      exact mem_iInter.mpr (fun n => mem_sInter.mp hx _ ⟨n,rfl⟩)

#print axioms countableCompactCarrier_gdelta_glue
end CategoryWitness


namespace ConstraintCompression
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}

/-- Finite fibers realize all finitely compatible tests, without
requiring any topology or closedness of the individual tests. -/
theorem finite_fiber_realize (p : X → Y) (y : Y)
    (hf : (p ⁻¹' {y}).Finite) (C : I → Set X)
    (h : FiniteRealizable (p ⁻¹' {y}) C) : Realizable (p ⁻¹' {y}) C := by
  classical
  by_contra hn
  have hw (x : p ⁻¹' {y}) : ∃ i, x.val∉C i := by
    by_contra hbad
    apply hn
    refine ⟨x.val,x.property,?_⟩
    intro i
    by_contra hi
    exact hbad ⟨i,hi⟩
  choose k hk using hw
  letI : Fintype (p ⁻¹' {y}) := hf.fintype
  obtain ⟨x,hx,hall⟩ := h (Finset.univ.image k)
  exact hk ⟨x,hx⟩ (hall _ (Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩))

/-- Unlike compact fibers, finite fibers commute with finite-test
reconstruction even for nonclosed constraints. -/
theorem finite_fibers_image_intersection (p : X → Y)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (C : I → Set X) :
    p '' (⋂ i, C i) = ⋂ F : Finset I, p '' (⋂ i∈F, C i) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mem_iInter.mpr (fun F => ⟨x,mem_iInter.mpr
      (fun i => mem_iInter.mpr (fun _ => mem_iInter.mp hx i)),rfl⟩)
  · intro hy
    have hfin : FiniteRealizable (p ⁻¹' {y}) C := by
      intro F
      obtain ⟨x,hx,hxy⟩ := mem_iInter.mp hy F
      exact ⟨x,hxy,fun i hi => mem_iInter.mp (mem_iInter.mp hx i) hi⟩
    obtain ⟨x,hxy,hx⟩ := finite_fiber_realize p y (hf y) C hfin
    exact ⟨x,mem_iInter.mpr hx,hxy⟩

/-- The arbitrary-test identity itself detects finite fibers. A
family of punctured constraints removes one possible witness at a
time, and every finite collection is consistent in an infinite fiber. -/
theorem finite_fibers_iff_all_tests (p : X → Y) :
    (∀ y, (p ⁻¹' {y}).Finite) ↔
      ∀ C : X → Set X, p '' (⋂ i, C i) = ⋂ F : Finset X, p '' (⋂ i∈F, C i) := by
  constructor
  · intro hf C
    exact finite_fibers_image_intersection p hf C
  · intro h y
    classical
    by_contra hn
    let C (i : X) : Set X := {i}ᶜ
    have hy : y∈⋂ F : Finset X, p '' (⋂ i∈F, C i) := by
      apply mem_iInter.mpr
      intro F
      have hex : ∃ x∈p ⁻¹' {y}, x∉F := by
        by_contra hbad
        apply hn
        apply F.finite_toSet.subset
        intro x hx
        by_contra hxF
        exact hbad ⟨x,hx,hxF⟩
      obtain ⟨x,hxy,hx⟩ := hex
      refine ⟨x,mem_iInter.mpr (fun i => mem_iInter.mpr (fun hi => ?_)),hxy⟩
      intro he
      have he' : x=i := he
      exact hx (he'.symm ▸ hi)
    rw [← h C] at hy
    obtain ⟨x,hx,_⟩ := hy
    exact (mem_iInter.mp hx x) rfl

#print axioms finite_fiber_realize
#print axioms finite_fibers_image_intersection
#print axioms finite_fibers_iff_all_tests
end ConstraintCompression

namespace CategoryWitness
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Finite fibers and open maps preserve countable decreasing
open-test presentations, with no closed-map premise. -/
theorem gdelta_image_finite_open (p : X → Y)
    (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (D : Set X) (V : ℕ → Set X) (hV : ∀ n, IsOpen (V n))
    (he : D=⋂ n, V n) : IsGδ (p '' D) := by
  obtain ⟨W,hW,hm,hEq⟩ := decreasing_tests V hV
  have hDW : D=⋂ n, W n := he.trans hEq.symm
  have heq : p '' D=⋂ n, p '' W n := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_iInter.mpr (fun n => ⟨x,mem_iInter.mp (hDW ▸ hx) n,rfl⟩)
    · intro hy
      have hn (n : ℕ) : ((p ⁻¹' {y})∩W n).Nonempty := by
        obtain ⟨x,hx,hxy⟩ := mem_iInter.mp hy n
        exact ⟨x,hxy,hx⟩
      obtain ⟨x,hxy,hx⟩ := ConstraintCompression.finite_fiber_realize p y
        (hf y) W (ConstraintCompression.decreasing_finiteRealizable _ W hm hn)
      exact ⟨x,hDW.symm ▸ mem_iInter.mpr hx,hxy⟩
  refine ⟨range (fun n => p '' W n),?_,Set.countable_range _,?_⟩
  · rintro O ⟨n,rfl⟩
    exact ho _ (hW n)
  · rw [heq]
    ext y
    constructor
    · intro hy
      apply mem_sInter.mpr
      rintro O ⟨n,rfl⟩
      exact mem_iInter.mp hy n
    · intro hy
      exact mem_iInter.mpr (fun n => mem_sInter.mp hy _ ⟨n,rfl⟩)

/-- Use a countable family of open sets as an index space, with an
extra universal test to allow finite and empty families. -/
theorem gdelta_sequence (D : Set X) (hD : IsGδ D) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ D=⋂ n, V n := by
  classical
  obtain ⟨T,hT,hTc,he⟩ := hD
  let J := insert (univ : Set X) T
  letI : Countable J := (hTc.insert _).to_subtype
  letI : Nonempty J := ⟨⟨univ,mem_insert _ _⟩⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat J
  refine ⟨fun n => (s n).val,?_,?_⟩
  · intro n
    change IsOpen (s n).val
    rcases mem_insert_iff.mp (s n).property with h | h
    · rw [h]
      exact isOpen_univ
    · exact hT _ h
  · rw [he]
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro n
      change x ∈ (s n).val
      rcases mem_insert_iff.mp (s n).property with h | h
      · rw [h]
        exact mem_univ _
      · exact mem_sInter.mp hx _ h
    · intro hx
      apply mem_sInter.mpr
      intro O hO
      obtain ⟨n,hn⟩ := hs ⟨O,mem_insert_of_mem _ hO⟩
      have hm := mem_iInter.mp hx n
      rw [hn] at hm
      exact hm

theorem weakPerfect_finite_open_image (p : X → Y) (hc : Continuous p)
    (ho : IsOpenMap p) (hs : Function.Surjective p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (hX : WeakPerfect X) :
    WeakPerfect Y := by
  intro B hB
  obtain ⟨D,hD,hcl⟩ := hX (p ⁻¹' B) (hB.preimage hc)
  obtain ⟨V,hV,he⟩ := gdelta_sequence D hD
  refine ⟨p '' D,gdelta_image_finite_open p ho hf D V hV he,?_⟩
  apply Subset.antisymm
  · apply closure_minimal _ hB
    rintro y ⟨x,hx,rfl⟩
    change x ∈ p ⁻¹' B
    exact hcl ▸ subset_closure hx
  · intro y hy
    obtain ⟨x,rfl⟩ := hs y
    have hx : x∈closure D := hcl.symm ▸ hy
    exact image_closure_subset_closure_image hc ⟨x,hx,rfl⟩

#print axioms gdelta_image_finite_open
#print axioms gdelta_sequence
#print axioms weakPerfect_finite_open_image
end CategoryWitness


/-! P26: complete hereditary weak-perfection attack.
The central operation selects one point from each maximal disjoint
convex carrier, then synchronizes countably many levels. -/
namespace OrderedCategory
open Set Topology CategoryWitness HereditaryCompression
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u}

theorem maximal_disjoint (S : Set (Set X)) (hne : ∀ O∈S, O.Nonempty) :
    ∃ M ⊆ S, M.Pairwise Disjoint ∧ ∀ W∈S, ∃ O∈M, ¬ Disjoint W O := by
  classical
  let T : Set (Set (Set X)) := {M | M ⊆ S ∧ M.Pairwise Disjoint}
  have hc : ∀ C ⊆ T, IsChain (fun a b : Set (Set X) => a ⊆ b) C →
      ∃ B∈T, ∀ A∈C, A⊆B := by
    intro C hC hchain
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun A hA => subset_sUnion_of_mem hA⟩
    · intro O hO
      obtain ⟨A,hA,hOA⟩ := mem_sUnion.mp hO
      exact (hC hA).1 hOA
    · intro O hO P hP hne'
      obtain ⟨A,hA,hOA⟩ := mem_sUnion.mp hO
      obtain ⟨B,hB,hPB⟩ := mem_sUnion.mp hP
      by_cases he : A=B
      · exact (hC hA).2 hOA (he.symm ▸ hPB) hne'
      · rcases hchain hA hB he with hab | hba
        · exact (hC hB).2 (hab hOA) hPB hne'
        · exact (hC hA).2 hOA (hba hPB) hne'
  obtain ⟨M,hM⟩ := zorn_subset T hc
  refine ⟨M,hM.1.1,hM.1.2,?_⟩
  intro W hW
  by_contra hn
  have hd (O : Set X) (hO : O∈M) : Disjoint W O := by
    by_contra h
    exact hn ⟨O,hO,h⟩
  have hI : insert W M ∈ T := by
    refine ⟨?_,?_⟩
    · intro O hO
      rcases mem_insert_iff.mp hO with he | hm
      · exact he.symm ▸ hW
      · exact hM.1.1 hm
    · intro O hO P hP hne'
      rcases mem_insert_iff.mp hO with he | hm
      · rcases mem_insert_iff.mp hP with he' | hp
        · exact False.elim (hne' (he.trans he'.symm))
        · rw [he]
          exact hd P hp
      · rcases mem_insert_iff.mp hP with he | hp
        · rw [he]
          exact (hd O hm).symm
        · exact hM.1.2 hm hp hne'
  have hback : insert W M ⊆ M := hM.2 hI (subset_insert _ _)
  obtain ⟨x,hx⟩ := hne W hW
  exact Set.disjoint_left.mp (hd W (hback (mem_insert _ _))) hx hx

section Topological
variable [TopologicalSpace X]

theorem disjoint_selection_subsets {I : Type v} (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hd : ∀ i j, i≠j → Disjoint (U i) (U j))
    (d : I → X) (hx : ∀ i, d i∈U i) (hp : ∀ x : X, IsGδ ({x} : Set X))
    (B : Set X) (hB : B⊆range d) : IsGδ B := by
  classical
  let A (i : I) : Set X := if d i∈B then {d i} else ∅
  have hsub (i : I) : A i⊆U i := by
    unfold A
    split_ifs
    · exact singleton_subset_iff.mpr (hx i)
    · exact empty_subset _
  have hG (i : I) : IsGδ (A i) := by
    unfold A
    split_ifs
    · exact hp _
    · exact isOpen_empty.isGδ
  have h := disjoint_gdelta_glue U hU hd A hsub (fun i => gdelta_sequence _ (hG i))
  have he : (⋃ i, A i)=B := by
    ext x
    constructor
    · intro hx'
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
      by_cases hb : d i∈B
      · have he' : x=d i := by simpa [A,hb] using hi
        exact he'.symm ▸ hb
      · simp [A,hb] at hi
    · intro hx'
      obtain ⟨i,rfl⟩ := hB hx'
      exact mem_iUnion.mpr ⟨i,by simp [A,hx']⟩
  exact he ▸ h

section Ordered
variable [LinearOrder X]

/-- A single open test can be sampled in disjoint convex carriers.
Any interval bracketed by two excluded points is hit by the sample
if its relative trace is nonempty and the test is relatively dense. -/
theorem convex_test_sample (hGO : ConvexLocal X)
    (hp : ∀ x : X, IsGδ ({x} : Set X))
    (C V : Set X) (hV : IsOpen V)
    (hDense : ∀ O : Set X, IsOpen O → (O∩C).Nonempty → ((O∩C)∩V).Nonempty) :
    ∃ D : Set X, D⊆C∩V ∧ (∀ B⊆D, IsGδ B) ∧
      ∀ a b : X, a∉V → b∉V → (Ioo a b∩C).Nonempty → (D∩Ioo a b).Nonempty := by
  classical
  let S : Set (Set X) := {O | IsOpen O ∧ OrdConnected O ∧ O⊆V ∧ (O∩C).Nonempty}
  obtain ⟨M,hM,hd,hm⟩ := maximal_disjoint S (fun O hO =>
    (hO.2.2.2).mono inter_subset_left)
  have hw (O : M) : ∃ d : X, d∈O.val ∧ d∈C := (hM O.property).2.2.2
  choose d hdO hdC using hw
  let D : Set X := range d
  refine ⟨D,?_,?_,?_⟩
  · rintro x ⟨O,rfl⟩
    exact ⟨hdC O,(hM O.property).2.2.1 (hdO O)⟩
  · intro B hB
    exact disjoint_selection_subsets (fun O : M => O.val)
      (fun O => (hM O.property).1)
      (fun O P hne => hd O.property P.property (fun he => hne (Subtype.ext he)))
      d hdO hp B hB
  · intro a b ha hb hne
    have hI : IsOpen (Ioo a b) := (hGO.1 a).1.inter (hGO.1 b).2
    obtain ⟨x,⟨hxI,hxC⟩,hxV⟩ := hDense _ hI hne
    obtain ⟨W,hW,hxW,hWI,hWc⟩ := hGO.2 x (Ioo a b∩V) (hI.inter hV) ⟨hxI,hxV⟩
    have hWS : W∈S := ⟨hW,hWc,fun _ h => (hWI h).2,⟨x,hxW,hxC⟩⟩
    obtain ⟨O,hOM,hnd⟩ := hm W hWS
    have hmeet : (W∩O).Nonempty := by
      by_contra h
      exact hnd (Set.disjoint_left.mpr (fun z hzW hzO => h ⟨z,hzW,hzO⟩))
    obtain ⟨z,hzW,hzO⟩ := hmeet
    let j : M := ⟨O,hOM⟩
    have hz := (hWI hzW).1
    have hcO := (hM hOM).2.1
    have hOV := (hM hOM).2.2.1
    have hleft : a<d j := by
      by_contra hn
      exact ha (hOV (hcO.out (hdO j) hzO ⟨le_of_not_gt hn,hz.1.le⟩))
    have hright : d j<b := by
      by_contra hn
      exact hb (hOV (hcO.out hzO (hdO j) ⟨hz.2.le,le_of_not_gt hn⟩))
    exact ⟨d j,⟨j,rfl⟩,hleft,hright⟩

omit [TopologicalSpace X] in
/-- Three distinct ordered points admit a sorted triple. -/
theorem sort_three (S : Set X) (x y z : X) (hx : x∈S) (hy : y∈S) (hz : z∈S)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ a∈S, ∃ b∈S, ∃ c∈S, a<b ∧ b<c := by
  rcases lt_or_gt_of_ne hxy with hxy' | hyx
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx
    · rcases lt_or_gt_of_ne hyz with hyz' | hzy
      · exact ⟨x,hx,y,hy,z,hz,hxy',hyz'⟩
      · exact ⟨x,hx,z,hz,y,hy,hxz',hzy⟩
    · exact ⟨z,hz,x,hx,y,hy,hzx,hxy'⟩
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx
      · exact ⟨y,hy,x,hx,z,hz,hyx,hxz'⟩
      · exact ⟨y,hy,z,hz,x,hx,hyz',hzx⟩
    · exact ⟨z,hz,y,hy,x,hx,hzy,hyx⟩

/-- The dense-trace repair principle. It requires neither a
countable pi-base nor Baire assumptions. The exceptional part of
each test only sees finitely many sample levels. -/
theorem repair_dense_tests (hGO : ConvexLocal X)
    (hp : ∀ x : X, IsGδ ({x} : Set X))
    (C : Set X) (hC : IsClosed C)
    (V : ℕ → Set X) (hV : ∀ n, IsOpen (V n))
    (hm : ∀ n m : ℕ, n ≤ m → V m ⊆ V n)
    (hDense : ∀ n (O : Set X), IsOpen O → (O∩C).Nonempty → ((O∩C)∩V n).Nonempty)
    (hE : (⋂ n, V n)⊆C) :
    ∃ R : Set X, IsGδ R ∧ closure R=C := by
  classical
  have hw (n : ℕ) := convex_test_sample hGO hp C (V n) (hV n) (hDense n)
  choose D hD hG hhit using hw
  let E : Set X := ⋂ n, V n
  let B : Set X := ⋃ n, D n
  let R := E∪B
  have hfinite (n : ℕ) : IsGδ (B∩(V n)ᶜ) := by
    have he : B∩(V n)ᶜ = ⋃ k : Fin n, D k.val∩(V n)ᶜ := by
      ext x
      constructor
      · rintro ⟨hx,hxV⟩
        obtain ⟨k,hxD⟩ := mem_iUnion.mp hx
        have hk : k<n := by
          by_contra hn
          exact hxV (hm n k (le_of_not_gt hn) (hD k hxD).2)
        exact mem_iUnion.mpr ⟨⟨k,hk⟩,hxD,hxV⟩
      · intro hx
        obtain ⟨k,hk,hxV⟩ := mem_iUnion.mp hx
        exact ⟨mem_iUnion.mpr ⟨k.val,hk⟩,hxV⟩
    rw [he]
    exact IsGδ.iUnion (fun k : Fin n => hG k.val _ inter_subset_left)
  have hR : IsGδ R := by
    have he : R=⋂ n, (B∩(V n)ᶜ)∪V n := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact mem_iInter.mpr (fun n => Or.inr (mem_iInter.mp hx n))
        · exact mem_iInter.mpr (fun n => by
            by_cases h : x∈V n
            · exact Or.inr h
            · exact Or.inl ⟨hx,h⟩)
      · intro hx
        by_cases hb : x∈B
        · exact Or.inr hb
        · exact Or.inl (mem_iInter.mpr (fun n => by
            rcases mem_iInter.mp hx n with h | h
            · exact False.elim (hb h.1)
            · exact h))
    rw [he]
    exact IsGδ.iInter (fun n => (hfinite n).union (hV n).isGδ)
  refine ⟨R,hR,Subset.antisymm (closure_minimal ?_ hC) ?_⟩
  · rintro x (hx | hx)
    · exact hE hx
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (hD n hn).1
  · intro x hxC
    apply mem_closure_iff.mpr
    intro O hO hxO
    by_cases hgood : (O∩E).Nonempty
    · obtain ⟨y,hyO,hyE⟩ := hgood
      exact ⟨y,hyO,Or.inl hyE⟩
    · obtain ⟨U,hU,hxU,hUO,hUc⟩ := hGO.2 x O hO hxO
      have hexcl (y : X) (hy : y∈U) : ∃ n, y∉V n := by
        by_contra hn
        exact hgood ⟨y,hUO hy,mem_iInter.mpr (fun n => by
          by_contra h
          exact hn ⟨n,h⟩)⟩
      obtain ⟨n,hn⟩ := hexcl x hxU
      obtain ⟨y,⟨hyU,hyC⟩,hyV⟩ := hDense n U hU ⟨x,hxU,hxC⟩
      have hxy : x≠y := fun he => hn (he.symm ▸ hyV)
      obtain ⟨m,hm'⟩ := hexcl y hyU
      let k := max n m
      obtain ⟨z,⟨hzU,hzC⟩,hzV⟩ := hDense k U hU ⟨x,hxU,hxC⟩
      have hxz : x≠z := fun he => hn (he.symm ▸ hm n k (le_max_left _ _) hzV)
      have hyz : y≠z := fun he => hm' (he.symm ▸ hm m k (le_max_right _ _) hzV)
      obtain ⟨a,ha,b,hb,c,hc,hab,hbc⟩ := sort_three (U∩C) x y z
        ⟨hxU,hxC⟩ ⟨hyU,hyC⟩ ⟨hzU,hzC⟩ hxy hxz hyz
      obtain ⟨i,hi⟩ := hexcl a ha.1
      obtain ⟨j,hj⟩ := hexcl c hc.1
      let t := max i j
      have haV : a∉V t := fun h => hi (hm i t (le_max_left _ _) h)
      have hcV : c∉V t := fun h => hj (hm j t (le_max_right _ _) h)
      obtain ⟨w,hwD,hwI⟩ := hhit t a c haV hcV ⟨b,⟨hab,hbc⟩,hb.2⟩
      exact ⟨w,hUO (hUc.out ha.1 hc.1 ⟨hwI.1.le,hwI.2.le⟩),
        Or.inr (mem_iUnion.mpr ⟨t,hwD⟩)⟩

end Ordered
end Topological

section Transfer
variable {Y : Type v} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [LinearOrder Y]

/-- No additional trace, category, or cardinality hypothesis:
a GO subspace of a weakly perfect T1 space is weakly perfect. -/
theorem weakPerfect_ordered_embedding (f : Y → X) (hf : IsEmbedding f)
    (hX : WeakPerfect X) (hGO : ConvexLocal Y) : WeakPerfect Y := by
  intro C hC
  obtain ⟨D,hD,hcl⟩ := hX (closure (f '' C)) isClosed_closure
  obtain ⟨V,hV,he⟩ := gdelta_sequence D hD
  obtain ⟨W,hW,hm,hEq⟩ := decreasing_tests V hV
  have hDW : D=⋂ n, W n := he.trans hEq.symm
  let U (n : ℕ) : Set Y := f ⁻¹' W n
  have hCeq : f ⁻¹' closure (f '' C)=C := by
    rw [← hf.isInducing.closure_eq_preimage_closure_image,hC.closure_eq]
  have hp (y : Y) : IsGδ ({y} : Set Y) := by
    have h := gdelta_preimage f hf.continuous (weakPerfect_gdelta_point hX (f y))
    have he' : f ⁻¹' ({f y} : Set X) = {y} := by
      ext z
      constructor
      · intro hz
        exact hf.injective hz
      · intro hz
        have hz' : z=y := hz
        exact congrArg f hz'
    exact he' ▸ h
  have hDense (n : ℕ) (O : Set Y) (hO : IsOpen O) (hne : (O∩C).Nonempty) :
      ((O∩C)∩U n).Nonempty := by
    obtain ⟨P,hP,hPO⟩ := hf.isInducing.isOpen_iff.mp hO
    obtain ⟨x,hxO,hxC⟩ := hne
    have hxP : f x∈P := by
      change x∈f ⁻¹' P
      rw [hPO]
      exact hxO
    have hxcl : f x∈closure D := hcl.symm ▸ subset_closure ⟨x,hxC,rfl⟩
    obtain ⟨d,hdP,hdD⟩ := mem_closure_iff.mp hxcl P hP hxP
    have hdW : d∈W n := mem_iInter.mp (hDW ▸ hdD) n
    have hdcl : d∈closure (f '' C) := hcl ▸ subset_closure hdD
    obtain ⟨z,hzPW,hzC⟩ := mem_closure_iff.mp hdcl (P∩W n)
      (hP.inter (hW n)) ⟨hdP,hdW⟩
    obtain ⟨y,hyC,rfl⟩ := hzC
    refine ⟨y,⟨?_,hyC⟩,hzPW.2⟩
    rw [← hPO]
    exact hzPW.1
  have hE : (⋂ n, U n)⊆C := by
    intro y hy
    have hyD : f y∈D := hDW.symm ▸ mem_iInter.mpr (fun n => mem_iInter.mp hy n)
    have h : y∈f ⁻¹' closure (f '' C) := hcl ▸ subset_closure hyD
    exact hCeq ▸ h
  exact repair_dense_tests hGO hp C hC U
    (fun n => (hW n).preimage hf.continuous)
    (fun n m hnm y hy => hm n m hnm hy) hDense hE

end Transfer

section Subspace
variable [TopologicalSpace X] [LinearOrder X]

theorem convexLocal_subtype (hGO : ConvexLocal X) (S : Set X) : ConvexLocal S := by
  constructor
  · intro x
    exact ⟨(hGO.1 x.val).1.preimage continuous_subtype_val,
      (hGO.1 x.val).2.preimage continuous_subtype_val⟩
  · intro x U hU hx
    obtain ⟨P,hP,hPU⟩ := isOpen_induced_iff.mp hU
    have hxP : x.val∈P := by
      change x∈Subtype.val ⁻¹' P
      rw [hPU]
      exact hx
    obtain ⟨V,hV,hxV,hVP,hVc⟩ := hGO.2 x.val P hP hxP
    refine ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hxV,?_,?_⟩
    · intro y hy
      rw [← hPU]
      exact hVP hy
    · constructor
      intro a ha b hb c hc
      exact hVc.out ha hb hc

theorem convexLocal_of_basis [T1Space X]
    (h : ∀ x : X, ∀ U : Set X, IsOpen U → x∈U →
      ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆U ∧ OrdConnected V) : ConvexLocal X := by
  refine ⟨?_,h⟩
  intro a
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V,hV,hxV,hsub,hc⟩ := h x ({a}ᶜ) isClosed_singleton.isOpen_compl
      (show x∈({a}ᶜ : Set X) from ne_of_gt hx)
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    by_contra hn
    exact (hsub (hc.out hy hxV ⟨le_of_not_gt hn,hx.le⟩)) rfl
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V,hV,hxV,hsub,hc⟩ := h x ({a}ᶜ) isClosed_singleton.isOpen_compl
      (show x∈({a}ᶜ : Set X) from ne_of_lt hx)
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    by_contra hn
    exact (hsub (hc.out hxV hy ⟨hx.le,le_of_not_gt hn⟩)) rfl

/-- P26, in the defining convex-basis formulation of a GO-space. -/
theorem P26_hereditary [T1Space X]
    (hGO : ∀ x : X, ∀ U : Set X, IsOpen U → x∈U →
      ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆U ∧ OrdConnected V)
    (hX : WeakPerfect X) (S : Set X) : WeakPerfect S :=
  weakPerfect_ordered_embedding (Subtype.val : S → X) IsEmbedding.subtypeVal
    hX (convexLocal_subtype (convexLocal_of_basis hGO) S)

end Subspace

#print axioms maximal_disjoint
#print axioms disjoint_selection_subsets
#print axioms convex_test_sample
#print axioms repair_dense_tests
#print axioms weakPerfect_ordered_embedding
#print axioms convexLocal_subtype
#print axioms convexLocal_of_basis
#print axioms P26_hereditary
end OrderedCategory


/-! P29: countable ordered carriers and removal of boundary exceptions. -/
namespace BranchCategory
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u

def Between (S : Set ℝ) : Set ℝ :=
  {x | ∃ a∈S, ∃ b∈S, a<x ∧ x<b}

def ConvexTrace (A S : Set ℝ) : Prop :=
  S⊆A ∧ ∀ a∈S, ∀ b∈S, ∀ x∈A, a≤x → x≤b → x∈S

def Low (S : Set ℝ) : Set ℝ := {x∈S | ∀ y∈S, x≤y}
def High (S : Set ℝ) : Set ℝ := {x∈S | ∀ y∈S, y≤x}

theorem low_countable (S : Set ℝ) : (Low S).Countable :=
  Set.Subsingleton.countable (fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

theorem high_countable (S : Set ℝ) : (High S).Countable :=
  Set.Subsingleton.countable (fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1))

theorem between_open (S : Set ℝ) : IsOpen (Between S) := by
  have he : Between S=⋃ a : S, ⋃ b : S, Ioo a.val b.val := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,hax,hxb⟩
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,mem_iUnion.mpr ⟨⟨b,hb⟩,hax,hxb⟩⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp ha
      exact ⟨a.val,a.property,b.val,b.property,hb.1,hb.2⟩
  rw [he]
  exact isOpen_iUnion (fun a => isOpen_iUnion (fun b => isOpen_Ioo))

theorem between_mem {A S : Set ℝ} (h : ConvexTrace A S)
    {x : ℝ} (hx : x∈A) (hb : x∈Between S) : x∈S := by
  obtain ⟨a,ha,b,hb,hax,hxb⟩ := hb
  exact h.2 a ha b hb x hx hax.le hxb.le

theorem between_or_edge {S : Set ℝ} {x : ℝ} (hx : x∈S) :
    x∈Between S ∨ x∈Low S ∨ x∈High S := by
  classical
  by_cases hl : ∃ a∈S, a<x
  · by_cases hr : ∃ b∈S, x<b
    · obtain ⟨a,ha,hax⟩ := hl
      obtain ⟨b,hb,hxb⟩ := hr
      exact Or.inl ⟨a,ha,b,hb,hax,hxb⟩
    · exact Or.inr (Or.inr ⟨hx,fun y hy => le_of_not_gt (fun h => hr ⟨y,hy,h⟩)⟩)
  · exact Or.inr (Or.inl ⟨hx,fun y hy => le_of_not_gt (fun h => hl ⟨y,hy,h⟩)⟩)

theorem between_disjoint {A S T : Set ℝ} (hS : ConvexTrace A S)
    (hT : ConvexTrace A T) (hd : Disjoint S T) : Disjoint (Between S) (Between T) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,b,hb,hax,hxb⟩ := hx
  obtain ⟨c,hc,d,hd',hcx,hxd⟩ := hy
  rcases le_total a c with hac | hca
  · exact Set.disjoint_left.mp hd (hS.2 a ha b hb c (hT.1 hc) hac (hcx.trans hxb).le) hc
  · exact Set.disjoint_left.mp hd ha (hT.2 c hc d hd' a (hS.1 ha) hca (hax.trans hxd).le)

def LeftTest (A : Set ℝ) (q : ℚ) : Set ℝ :=
  Iic (q : ℝ) ∪ ⋃ a : {a ∈ A | (q : ℝ)<a}, Ioi a.val

def RightTest (A : Set ℝ) (q : ℚ) : Set ℝ :=
  Ici (q : ℝ) ∪ ⋃ a : {a ∈ A | a<(q : ℝ)}, Iio a.val

def TwoSided (A : Set ℝ) : Set ℝ :=
  ⋂ q : ℚ, LeftTest A q ∩ RightTest A q

theorem leftTest_gdelta (A : Set ℝ) (q : ℚ) : IsGδ (LeftTest A q) :=
  isClosed_Iic.isGδ.union (isOpen_iUnion (fun _ => isOpen_Ioi)).isGδ

theorem rightTest_gdelta (A : Set ℝ) (q : ℚ) : IsGδ (RightTest A q) :=
  isClosed_Ici.isGδ.union (isOpen_iUnion (fun _ => isOpen_Iio)).isGδ

theorem twoSided_gdelta (A : Set ℝ) : IsGδ (TwoSided A) :=
  IsGδ.iInter (fun q => (leftTest_gdelta A q).inter (rightTest_gdelta A q))

theorem left_exception (A : Set ℝ) (q : ℚ) : (A \ LeftTest A q).Countable := by
  apply Set.Subsingleton.countable
  intro x hx y hy
  have hxq : (q : ℝ)<x := lt_of_not_ge (fun h => hx.2 (Or.inl h))
  have hyq : (q : ℝ)<y := lt_of_not_ge (fun h => hy.2 (Or.inl h))
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (hy.2 (Or.inr (mem_iUnion.mpr ⟨⟨x,hx.1,hxq⟩,h⟩)))
  · exact h
  · exact False.elim (hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨y,hy.1,hyq⟩,h⟩)))

theorem right_exception (A : Set ℝ) (q : ℚ) : (A \ RightTest A q).Countable := by
  apply Set.Subsingleton.countable
  intro x hx y hy
  have hxq : x<(q : ℝ) := lt_of_not_ge (fun h => hx.2 (Or.inl h))
  have hyq : y<(q : ℝ) := lt_of_not_ge (fun h => hy.2 (Or.inl h))
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨y,hy.1,hyq⟩,h⟩)))
  · exact h
  · exact False.elim (hy.2 (Or.inr (mem_iUnion.mpr ⟨⟨x,hx.1,hxq⟩,h⟩)))

theorem twoSided_exceptions_countable (A : Set ℝ) : (A \ TwoSided A).Countable := by
  classical
  apply (Set.countable_iUnion (fun q : ℚ =>
    (left_exception A q).union (right_exception A q))).mono
  rintro x ⟨hx,hn⟩
  by_contra h
  apply hn
  apply mem_iInter.mpr
  intro q
  constructor
  · by_contra hl
    exact h (mem_iUnion.mpr ⟨q,Or.inl ⟨hx,hl⟩⟩)
  · by_contra hr
    exact h (mem_iUnion.mpr ⟨q,Or.inr ⟨hx,hr⟩⟩)

theorem twoSided_left {A : Set ℝ} {x y : ℝ} (hx : x∈TwoSided A)
    (hy : y<x) : ∃ z∈A, y<z ∧ z<x := by
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hy
  rcases (mem_iInter.mp hx q).1 with h | h
  · exact False.elim (not_le_of_gt hq2 h)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact ⟨a.val,a.property.1,hq1.trans a.property.2,ha⟩

theorem twoSided_right {A : Set ℝ} {x y : ℝ} (hx : x∈TwoSided A)
    (hy : x<y) : ∃ z∈A, x<z ∧ z<y := by
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hy
  rcases (mem_iInter.mp hx q).2 with h | h
  · exact False.elim (not_le_of_gt hq1 h)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact ⟨a.val,a.property.1,ha,a.property.2.trans hq2⟩

section Certificates
variable {I : Type u} [PartialOrder I]
def Compatible (i j : I) : Prop := i ≤ j ∨ j ≤ i

def MaxChain (M : Set I) : Prop :=
  (∀ i∈M, ∀ j∈M, Compatible i j) ∧
    ∀ i, i∈M ∨ ∃ j∈M, ¬ Compatible i j

/-- Exact realization of maximal chains of countably many ordered
convex carriers. These are precisely the incidence properties
of node cylinders in a branch-space representation. -/
structure CarrierModel (A : Set ℝ) (C : I → Set ℝ) : Prop where
  convex : ∀ i, ConvexTrace A (C i)
  disjoint : ∀ i j, ¬ Compatible i j → Disjoint (C i) (C j)
  maximal : ∀ x∈A, MaxChain {i | x∈C i}
  realize : ∀ M : Set I, MaxChain M → ∃ x∈A, ∀ i, x∈C i ↔ i∈M
  separate : ∀ x∈A, ∀ y∈A, x≠y → ∃ i, x∈C i ∧ y∉C i

def EdgeSet (C : I → Set ℝ) : Set ℝ := ⋃ i, Low (C i) ∪ High (C i)

omit [PartialOrder I] in
theorem edgeSet_countable [Countable I] (C : I → Set ℝ) : (EdgeSet C).Countable :=
  Set.countable_iUnion (fun i => (low_countable (C i)).union (high_countable (C i)))

def ChainTests (C : I → Set ℝ) : Set ℝ :=
  ⋂ i, Between (C i) ∪ ⋃ j : {j : I | ¬ Compatible i j}, Between (C j.val)

theorem chainTests_gdelta [Countable I] (C : I → Set ℝ) : IsGδ (ChainTests C) :=
  IsGδ.iInter (fun i => ((between_open (C i)).union
    (isOpen_iUnion (fun j : {j : I | ¬ Compatible i j} => between_open (C j.val)))).isGδ)

theorem chainTests_realize {A : Set ℝ} {C : I → Set ℝ}
    (h : CarrierModel A C) {x : ℝ}
    (hx : x∈TwoSided A) (ht : x∈ChainTests C) : x∈A := by
  classical
  let M : Set I := {i | x∈Between (C i)}
  have hm : MaxChain M := by
    constructor
    · intro i hi j hj
      by_contra hn
      exact Set.disjoint_left.mp (between_disjoint (h.convex i) (h.convex j)
        (h.disjoint i j hn)) hi hj
    · intro i
      rcases mem_iInter.mp ht i with hi | hi
      · exact Or.inl hi
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hi
        exact Or.inr ⟨j.val,hj,j.property⟩
  obtain ⟨y,hy,he⟩ := h.realize M hm
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · obtain ⟨z,hz,hxz,hzy⟩ := twoSided_right hx hxy
    obtain ⟨i,hiy,hiz⟩ := h.separate y hy z hz (ne_of_gt hzy)
    obtain ⟨a,ha,b,_,hax,_⟩ := (he i).mp hiy
    exact False.elim (hiz ((h.convex i).2 a ha y hiy z hz (hax.trans hxz).le hzy.le))
  · exact hxy ▸ hy
  · obtain ⟨z,hz,hyz,hzx⟩ := twoSided_left hx hyx
    obtain ⟨i,hiy,hiz⟩ := h.separate y hy z hz (ne_of_lt hyz)
    obtain ⟨a,_,b,hb,_,hxb⟩ := (he i).mp hiy
    exact False.elim (hiz ((h.convex i).2 y hiy b hb z hz hyz.le (hzx.trans hxb).le))

/-- The necessary half of the proposed P29 characterization:
after deleting countably many boundary points, a countable convex
maximal-chain carrier model is an actual G-delta of the real line. -/
theorem carrierModel_countable_repair [Countable I] {A : Set ℝ} {C : I → Set ℝ}
    (h : CarrierModel A C) : ∃ D⊆A, D.Countable ∧ IsGδ (A \ D) := by
  classical
  let D := (A \ TwoSided A) ∪ (A∩EdgeSet C)
  have hDc : D.Countable := (twoSided_exceptions_countable A).union
    ((edgeSet_countable C).mono inter_subset_right)
  have hDA : D⊆A := union_subset (fun _ hx => hx.1) inter_subset_left
  have he : A \ D = (TwoSided A ∩ ChainTests C) ∩ (EdgeSet C)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx,hD⟩
      have hxT : x∈TwoSided A := by
        by_contra hn
        exact hD (Or.inl ⟨hx,hn⟩)
      have hxE : x∉EdgeSet C := fun hE => hD (Or.inr ⟨hx,hE⟩)
      have hb (i : I) (hi : x∈C i) : x∈Between (C i) := by
        rcases between_or_edge hi with h' | h' | h'
        · exact h'
        · exact False.elim (hxE (mem_iUnion.mpr ⟨i,Or.inl h'⟩))
        · exact False.elim (hxE (mem_iUnion.mpr ⟨i,Or.inr h'⟩))
      refine ⟨⟨hxT,mem_iInter.mpr (fun i => ?_)⟩,hxE⟩
      rcases (h.maximal x hx).2 i with hi | ⟨j,hj,hn⟩
      · exact Or.inl (hb i hi)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hn⟩,hb j hj⟩)
    · rintro ⟨⟨hxT,hxC⟩,hxE⟩
      have hx := chainTests_realize h hxT hxC
      refine ⟨hx,?_⟩
      rintro (hn | hn)
      · exact hn.2 hxT
      · exact hxE hn.2
  refine ⟨D,hDA,hDc,?_⟩
  rw [he]
  exact ((twoSided_gdelta A).inter (chainTests_gdelta C)).inter
    (edgeSet_countable C).isGδ_compl
end Certificates

#print axioms between_disjoint
#print axioms twoSided_exceptions_countable
#print axioms chainTests_realize
#print axioms carrierModel_countable_repair
end BranchCategory


namespace BranchCategory
open Set Topology
set_option autoImplicit false
set_option warningAsError true

def CutCell (F : Finset ℝ) (x : ℝ) : Set ℝ :=
  {y | ∀ a∈F, (y<a ↔ x<a) ∧ (a<y ↔ a<x)}

theorem cutCell_self (F : Finset ℝ) (x : ℝ) : x∈CutCell F x :=
  fun _ _ => ⟨Iff.rfl,Iff.rfl⟩

theorem cutCell_eq (F : Finset ℝ) {x y : ℝ} (hy : y∈CutCell F x) :
    CutCell F y=CutCell F x := by
  ext z
  constructor
  · intro hz a ha
    exact ⟨(hz a ha).1.trans (hy a ha).1,(hz a ha).2.trans (hy a ha).2⟩
  · intro hz a ha
    exact ⟨(hz a ha).1.trans (hy a ha).1.symm,(hz a ha).2.trans (hy a ha).2.symm⟩

theorem cutCell_mono {F G : Finset ℝ} (h : F⊆G) (x : ℝ) :
    CutCell G x⊆CutCell F x := fun _ hz a ha => hz a (h ha)

theorem cutCell_countable (F : Finset ℝ) : (range (CutCell F)).Countable := by
  classical
  let T := (↑F : Set ℝ) → Bool × Bool
  let g (s : T) : Set ℝ := {y | ∀ a : (↑F : Set ℝ),
    decide (y<a.val)=(s a).1 ∧ decide (a.val<y)=(s a).2}
  apply (Set.finite_range g).countable.mono
  rintro _ ⟨x,rfl⟩
  refine ⟨fun a => (decide (x<a.val),decide (a.val<x)),?_⟩
  ext y
  simp only [g,CutCell,mem_setOf_eq,decide_eq_decide]
  constructor
  · intro h a ha
    exact h ⟨a,ha⟩
  · intro h a
    exact h a.val a.property

theorem cutCell_convex (F : Finset ℝ) (x : ℝ) : OrdConnected (CutCell F x) := by
  constructor
  intro a ha b hb y hy
  intro t ht
  constructor
  · constructor
    · intro h
      exact (ha t ht).1.mp (hy.1.trans_lt h)
    · intro h
      exact hy.2.trans_lt ((hb t ht).1.mpr h)
  · constructor
    · intro h
      exact (hb t ht).2.mp (h.trans_le hy.2)
    · intro h
      exact ((ha t ht).2.mpr h).trans_le hy.1

theorem cutCell_open_or_singleton (F : Finset ℝ) (x : ℝ) :
    IsOpen (CutCell F x) ∨ CutCell F x={x} := by
  classical
  by_cases hx : x∈F
  · right
    ext y
    constructor
    · intro hy
      have hl := (hy x hx).1
      have hr := (hy x hx).2
      exact le_antisymm (le_of_not_gt (fun h => lt_irrefl x (hr.mp h)))
        (le_of_not_gt (fun h => lt_irrefl x (hl.mp h)))
    · intro hy
      have he : y=x := hy
      exact he.symm ▸ cutCell_self F x
  · left
    have he : CutCell F x = ⋂ a : (↑F : Set ℝ), (if x<a.val then Iio a.val else Ioi a.val) := by
      ext y
      constructor
      · intro hy
        apply mem_iInter.mpr
        intro a
        by_cases h : x<a.val
        · simpa [h] using (hy a.val a.property).1.mpr h
        · have h' : a.val<x := lt_of_le_of_ne (le_of_not_gt h)
            (fun he => hx (he ▸ a.property))
          simpa [h] using (hy a.val a.property).2.mpr h'
      · intro hy a ha
        have hm := mem_iInter.mp hy (⟨a,ha⟩ : (↑F : Set ℝ))
        by_cases h : x<a
        · have hy' : y<a := by simpa [h] using hm
          exact ⟨⟨fun _ => h,fun _ => hy'⟩,⟨fun h' => False.elim (not_lt_of_ge hy'.le h'),
            fun h' => False.elim (not_lt_of_ge h.le h')⟩⟩
        · have h' : a<x := lt_of_le_of_ne (le_of_not_gt h) (fun he => hx (he ▸ ha))
          have hy' : a<y := by simpa [h] using hm
          exact ⟨⟨fun h'' => False.elim (not_lt_of_ge hy'.le h''),fun h'' => False.elim (h h'')⟩,
            ⟨fun _ => h',fun _ => hy'⟩⟩
    rw [he]
    exact isOpen_iInter_of_finite (fun a => by
      split_ifs
      · exact isOpen_Iio
      · exact isOpen_Ioi)

/-- Countable disjoint convex cells covering an arbitrary open
subset of the real line, with compact closure inside that open
set and uniformly small diameter. Finite endpoint repairs replace
the usual dyadic grid construction. -/
theorem small_cell_partition (O : Set ℝ) (hO : IsOpen O) (ε : ℝ) (hε : 0<ε) :
    ∃ P : Set (Set ℝ), P.Countable ∧ P.Pairwise Disjoint ∧
      (∀ x∈O, ∃ B∈P, x∈B) ∧
      ∀ B∈P, B.Nonempty ∧ OrdConnected B ∧
        (IsOpen B ∨ ∃ x : ℝ, B={x}) ∧
        IsCompact (closure B) ∧ closure B⊆O ∧
        ∀ x∈closure B, ∀ y∈closure B, dist x y ≤ ε := by
  classical
  obtain ⟨p,hp⟩ := exists_surjective_nat (ℚ × ℚ)
  let a (n : ℕ) : ℝ := (p n).1
  let b (n : ℕ) : ℝ := (p n).2
  let Good (n : ℕ) : Prop := Icc (a n) (b n)⊆O ∧ b n - a n ≤ ε
  let U (n : ℕ) : Set ℝ := if Good n then Ioo (a n) (b n) else ∅
  let F (n : ℕ) : Finset ℝ :=
    (Finset.range (n+1)).image a ∪ (Finset.range (n+1)).image b
  have hFa (n : ℕ) : a n∈F n :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩)
  have hFb (n : ℕ) : b n∈F n :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩)
  have hFm {n m : ℕ} (h : n ≤ m) : F n⊆F m := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hb
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨k,Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),rfl⟩)
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨k,Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),rfl⟩)
  have hconst {n m : ℕ} (hnm : n ≤ m) {x y : ℝ} (hy : y∈CutCell (F m) x) :
      (y∈U n ↔ x∈U n) := by
    have hya := (hy (a n) (hFm hnm (hFa n))).2
    have hyb := (hy (b n) (hFm hnm (hFb n))).1
    unfold U
    split_ifs
    · exact and_congr hya hyb
    · rfl
  have hcover (x : ℝ) (hx : x∈O) : ∃ n, x∈U n := by
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hO x hx
    let t := min (δ/2) (ε/4)
    have ht : 0<t := lt_min (by linarith) (by linarith)
    have htδ : t<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htε : t≤ε/4 := min_le_right _ _
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x-t<x by linarith)
    obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show x<x+t by linarith)
    obtain ⟨n,hn⟩ := hp (q,s)
    have ha : a n=(q : ℝ) := congrArg (fun z : ℚ × ℚ => (z.1 : ℝ)) hn
    have hb : b n=(s : ℝ) := congrArg (fun z : ℚ × ℚ => (z.2 : ℝ)) hn
    have hg : Good n := by
      constructor
      · intro y hy
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        rw [ha,hb] at hy
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      · rw [ha,hb]
        linarith
    exact ⟨n,by simp only [U,if_pos hg,mem_Ioo,ha,hb]; exact ⟨hq2,hs1⟩⟩
  let Q (n : ℕ) : Set (Set ℝ) :=
    {B | ∃ x∈U n, (∀ k < n, x ∉ U k) ∧ B=CutCell (F n) x}
  let P := ⋃ n,Q n
  refine ⟨P,Set.countable_iUnion (fun n => (cutCell_countable (F n)).mono ?_),?_,?_,?_⟩
  · rintro B ⟨x,_,_,rfl⟩
    exact ⟨x,rfl⟩
  · intro B hB C hC hne
    apply Set.disjoint_left.mpr
    intro z hzB hzC
    obtain ⟨n,x,hx,hxmin,rfl⟩ := mem_iUnion.mp hB
    obtain ⟨m,y,hy,hymin,rfl⟩ := mem_iUnion.mp hC
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · have hzU := (hconst (le_refl n) hzB).mpr hx
      exact hymin n hnm ((hconst hnm.le hzC).mp hzU)
    · subst m
      exact hne ((cutCell_eq _ hzB).symm.trans (cutCell_eq _ hzC))
    · have hzU := (hconst (le_refl m) hzC).mpr hy
      exact hxmin m hmn ((hconst hmn.le hzB).mp hzU)
  · intro x hx
    have he := hcover x hx
    let n := Nat.find he
    exact ⟨CutCell (F n) x,mem_iUnion.mpr ⟨n,x,Nat.find_spec he,
      fun k hk => Nat.find_min he hk,rfl⟩,cutCell_self _ _⟩
  · intro B hB
    obtain ⟨n,x,hx,_,rfl⟩ := mem_iUnion.mp hB
    have hg : Good n := by
      by_contra hn
      simp [U,hn] at hx
    have hsub : CutCell (F n) x⊆Icc (a n) (b n) := by
      intro y hy
      have h := (hconst (le_refl n) hy).mpr hx
      simp only [U,if_pos hg,mem_Ioo] at h
      exact ⟨h.1.le,h.2.le⟩
    have hcl := closure_minimal hsub isClosed_Icc
    refine ⟨⟨x,cutCell_self _ _⟩,cutCell_convex _ _,?_,
      isCompact_Icc.of_isClosed_subset isClosed_closure hcl,hcl.trans hg.1,?_⟩
    · rcases cutCell_open_or_singleton (F n) x with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x,h⟩
    · intro y hy z hz
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [(hcl hy).1,(hcl hz).2,hg.2],
        by linarith [(hcl hy).2,(hcl hz).1,hg.2]⟩

#print axioms cutCell_countable
#print axioms small_cell_partition
end BranchCategory


namespace BranchCategory
open Set Topology
set_option autoImplicit false
set_option warningAsError true

def GoodCell (A B : Set ℝ) : Prop :=
  (B∩A).Nonempty ∧ OrdConnected B ∧ (IsOpen B ∨ ∃ x∈A, B={x})

def Partition (A : Set ℝ) (P : Set (Set ℝ)) : Prop :=
  P.Countable ∧ P.Pairwise Disjoint ∧
  (∀ x∈A, ∃ B∈P, x∈B) ∧ ∀ B∈P, GoodCell A B

def SmallIn (A W B : Set ℝ) (ε : ℝ) : Prop :=
  IsCompact (closure B) ∧ (closure B⊆W ∨ ∃ x∈A, B={x}) ∧
  ∀ x∈closure B, ∀ y∈closure B, dist x y≤ε

/-- One level of countable-exception repair: retain compact cells
inside the open test; make each exceptional point a singleton. -/
theorem local_children (A B W : Set ℝ) (hB : GoodCell A B)
    (hW : IsOpen W) (hExc : (A \ W).Countable) (ε : ℝ) (hε : 0<ε) :
    ∃ Q : Set (Set ℝ), Q.Countable ∧ Q.Pairwise Disjoint ∧
      (∀ x∈A∩B, ∃ C∈Q, x∈C) ∧
      ∀ C∈Q, GoodCell A C ∧ closure C⊆B ∧ SmallIn A W C ε := by
  classical
  rcases hB.2.2 with hOpen | ⟨x,hx,he⟩
  · obtain ⟨P,hPc,hPd,hCov,hP⟩ := small_cell_partition (B∩W)
      (hOpen.inter hW) ε hε
    let Q₁ : Set (Set ℝ) := {C∈P | (C∩A).Nonempty}
    let E := (A∩B) \ W
    let Q₂ : Set (Set ℝ) := (fun x : ℝ => ({x} : Set ℝ)) '' E
    have hEc : E.Countable := by
      apply hExc.mono
      intro x hx
      exact ⟨hx.1.1,hx.2⟩
    have hQW (C : Set ℝ) (hC : C∈Q₁) : closure C⊆W :=
      fun _ h => ((hP C hC.1).2.2.2.2.1 h).2
    have hQB (C : Set ℝ) (hC : C∈Q₁) : closure C⊆B :=
      fun _ h => ((hP C hC.1).2.2.2.2.1 h).1
    refine ⟨Q₁∪Q₂,(hPc.mono (show Q₁ ⊆ P from fun _ h => h.1)).union (hEc.image _),?_,?_,?_⟩
    · intro C hC K hK hn
      rcases hC with hC | hC <;> rcases hK with hK | hK
      · exact hPd hC.1 hK.1 hn
      · obtain ⟨x,hx,rfl⟩ := hK
        apply Set.disjoint_left.mpr
        intro y hy hyx
        have he' : y=x := hyx
        exact hx.2 (hQW C hC (subset_closure (he' ▸ hy)))
      · obtain ⟨x,hx,rfl⟩ := hC
        apply Set.disjoint_left.mpr
        intro y hyx hy
        have he' : y=x := hyx
        exact hx.2 (hQW K hK (subset_closure (he' ▸ hy)))
      · obtain ⟨x,_,rfl⟩ := hC
        obtain ⟨y,_,rfl⟩ := hK
        apply Set.disjoint_left.mpr
        intro z hz hz'
        exact hn (congrArg (fun t : ℝ => ({t} : Set ℝ))
          ((show z=x from hz).symm.trans (show z=y from hz')))
    · intro x hx
      by_cases h : x∈W
      · obtain ⟨C,hC,hxC⟩ := hCov x ⟨hx.2,h⟩
        exact ⟨C,Or.inl ⟨hC,x,hxC,hx.1⟩,hxC⟩
      · exact ⟨{x},Or.inr ⟨x,⟨hx,h⟩,rfl⟩,rfl⟩
    · intro C hC
      rcases hC with hC | ⟨x,hx,rfl⟩
      · obtain ⟨_,hconv,hop,hcomp,_,hd⟩ := hP C hC.1
        refine ⟨⟨hC.2,hconv,?_⟩,hQB C hC,⟨hcomp,Or.inl (hQW C hC),hd⟩⟩
        rcases hop with hop | ⟨x,he'⟩
        · exact Or.inl hop
        · obtain ⟨y,hy,hyA⟩ := hC.2
          rw [he'] at hy
          exact Or.inr ⟨x,(show y=x from hy) ▸ hyA,he'⟩
      · refine ⟨⟨⟨x,rfl,hx.1.1⟩,ordConnected_singleton,Or.inr ⟨x,hx.1.1,rfl⟩⟩,?_,?_⟩
        · rw [closure_singleton]
          exact singleton_subset_iff.mpr hx.1.2
        · rw [SmallIn,closure_singleton]
          refine ⟨isCompact_singleton,Or.inr ⟨x,hx.1.1,rfl⟩,?_⟩
          intro a ha b hb
          have ha' : a=x := ha
          have hb' : b=x := hb
          simpa [ha',hb'] using hε.le
  · subst B
    refine ⟨{{x}},Set.countable_singleton _,?_,?_,?_⟩
    · intro C hC K hK hn
      exact False.elim (hn ((show C=({x} : Set ℝ) from hC).trans
        (show K=({x} : Set ℝ) from hK).symm))
    · intro y hy
      exact ⟨{x},rfl,hy.2⟩
    · intro C hC
      have he' : C=({x} : Set ℝ) := hC
      subst C
      refine ⟨hB,by rw [closure_singleton],?_⟩
      rw [SmallIn,closure_singleton]
      refine ⟨isCompact_singleton,Or.inr ⟨x,hx,rfl⟩,?_⟩
      intro a ha b hb
      have ha' : a=x := ha
      have hb' : b=x := hb
      simpa [ha',hb'] using hε.le

theorem refine_partition (A W : Set ℝ) (P : Set (Set ℝ)) (hP : Partition A P)
    (hW : IsOpen W) (hExc : (A \ W).Countable) (ε : ℝ) (hε : 0<ε) :
    ∃ Q : Set (Set ℝ), Partition A Q ∧
      ∀ B∈Q, (∃ C∈P, closure B⊆C) ∧ SmallIn A W B ε := by
  classical
  have hw (B : P) := local_children A B.val W (hP.2.2.2 B.val B.property)
    hW hExc ε hε
  choose Q hc hd hcov hcell using hw
  letI : Countable P := hP.1.to_subtype
  refine ⟨⋃ B : P, Q B,⟨Set.countable_iUnion hc,?_,?_,?_⟩,?_⟩
  · intro C hC K hK hn
    obtain ⟨B,hCB⟩ := mem_iUnion.mp hC
    obtain ⟨E,hKE⟩ := mem_iUnion.mp hK
    by_cases he : B=E
    · subst E
      exact hd B hCB hKE hn
    · exact (hP.2.1 B.property E.property (fun h => he (Subtype.ext h))).mono
        (subset_closure.trans (hcell B C hCB).2.1)
        (subset_closure.trans (hcell E K hKE).2.1)
  · intro x hx
    obtain ⟨B,hB,hxB⟩ := hP.2.2.1 x hx
    obtain ⟨C,hC,hxC⟩ := hcov ⟨B,hB⟩ x ⟨hx,hxB⟩
    exact ⟨C,mem_iUnion.mpr ⟨⟨B,hB⟩,hC⟩,hxC⟩
  · intro C hC
    obtain ⟨B,hB⟩ := mem_iUnion.mp hC
    exact (hcell B C hB).1
  · intro C hC
    obtain ⟨B,hB⟩ := mem_iUnion.mp hC
    exact ⟨⟨B.val,B.property,(hcell B C hB).2.1⟩,(hcell B C hB).2.2⟩

/-- Countable convex partition model with a unique realization of
every nested choice of cells. This is a rooted height-omega tree
after adding a root and using inclusion between successive levels. -/
structure Scheme (A : Set ℝ) (P : ℕ → Set (Set ℝ)) : Prop where
  partition : ∀ n, Partition A (P n)
  parent : ∀ n B, B∈P (n+1) → ∃ C∈P n, closure B⊆C
  complete : ∀ f : ℕ → Set ℝ, (∀ n, f n∈P n) →
    (∀ n, f (n+1)⊆f n) → ∃! x, x∈A ∧ ∀ n, x∈f n

theorem countable_repair_scheme {A D : Set ℝ} (hne : A.Nonempty)
    (hDc : D.Countable) (hG : IsGδ (A \ D)) :
    ∃ P : ℕ → Set (Set ℝ), Scheme A P := by
  classical
  obtain ⟨W,hW,he⟩ := CategoryWitness.gdelta_sequence _ hG
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by
    unfold ε
    positivity
  have hExc (n : ℕ) : (A \ W n).Countable := by
    apply hDc.mono
    rintro x ⟨hx,hn⟩
    by_contra hxD
    exact hn (mem_iInter.mp (he ▸ (show x∈A \ D from ⟨hx,hxD⟩)) n)
  have hroot : Partition A ({univ} : Set (Set ℝ)) := by
    refine ⟨Set.countable_singleton _,?_,?_,?_⟩
    · intro B hB C hC hn
      exact False.elim (hn ((show B=(univ : Set ℝ) from hB).trans
        (show C=(univ : Set ℝ) from hC).symm))
    · intro x _
      exact ⟨univ,rfl,mem_univ _⟩
    · intro B hB
      have he' : B=(univ : Set ℝ) := hB
      subst B
      obtain ⟨x,hx⟩ := hne
      exact ⟨⟨x,mem_univ _,hx⟩,ordConnected_univ,Or.inl isOpen_univ⟩
  let Next (n : ℕ) (P : {P : Set (Set ℝ) // Partition A P}) :=
    Classical.choose (refine_partition A (W n) P.val P.property (hW n) (hExc n) (ε n) (hε n))
  have hNext (n : ℕ) (P : {P : Set (Set ℝ) // Partition A P}) :=
    Classical.choose_spec (refine_partition A (W n) P.val P.property (hW n) (hExc n) (ε n) (hε n))
  let Q : ℕ → {P : Set (Set ℝ) // Partition A P} :=
    Nat.rec ⟨{univ},hroot⟩ (fun n P => ⟨Next n P,(hNext n P).1⟩)
  let P (n : ℕ) : Set (Set ℝ) := (Q n).val
  have hstep (n : ℕ) (B : Set ℝ) (hB : B∈P (n+1)) :
      (∃ C∈P n, closure B⊆C) ∧ SmallIn A (W n) B (ε n) :=
    (hNext n (Q n)).2 B hB
  refine ⟨P,⟨fun n => (Q n).property,fun n B hB => (hstep n B hB).1,?_⟩⟩
  intro f hf hm
  have hmono : ∀ n m : ℕ, n ≤ m → f m⊆f n := by
    intro n m hnm
    induction m with
    | zero =>
      have h : n=0 := by omega
      subst n
      exact Subset.rfl
    | succ m ih =>
      by_cases he' : n=m+1
      · rw [he']
      · exact (hm m).trans (ih (by omega))
  have hcl (n : ℕ) : closure (f (n+1))⊆f n := by
    obtain ⟨B,hB,hsub⟩ := (hstep n _ (hf (n+1))).1
    have he' : B=f n := by
      by_contra hn
      obtain ⟨x,hx,_⟩ := (Q (n+1)).property.2.2.2 _ (hf (n+1)) |>.1
      exact Set.disjoint_left.mp ((Q n).property.2.1 hB (hf n) hn)
        (hsub (subset_closure hx)) (hm n hx)
    exact he' ▸ hsub
  have hSmall (n : ℕ) := (hstep n _ (hf (n+1))).2
  have hclosedMono (n m : ℕ) (hnm : n ≤ m) :
      closure (f (m+1))⊆closure (f (n+1)) :=
    closure_mono (hmono _ _ (by omega))
  have hne' (n : ℕ) : (closure (f 1)∩closure (f (n+1))).Nonempty := by
    obtain ⟨x,hx,_⟩ := (Q (n+1)).property.2.2.2 _ (hf (n+1)) |>.1
    exact ⟨x,hclosedMono 0 n (Nat.zero_le n) (subset_closure hx),subset_closure hx⟩
  obtain ⟨x,_,hx⟩ := ConstraintCompression.compact_compressed
    (closure (f 1)) (hSmall 0).1 (fun n : ℕ => closure (f (n+1)))
    (fun _ => isClosed_closure)
    (ConstraintCompression.decreasing_finiteRealizable _ _ hclosedMono hne')
  have hxf (n : ℕ) : x∈f n := hcl n (hx n)
  have hxA : x∈A := by
    by_cases h : ∃ n y, y∈A ∧ f (n+1)={y}
    · obtain ⟨n,y,hy,he'⟩ := h
      have hx' : x∈({y} : Set ℝ) := he' ▸ hxf (n+1)
      exact (show x=y from hx').symm ▸ hy
    · have hxW : ∀ n, x∈W n := by
        intro n
        rcases (hSmall n).2.1 with hsub | ⟨y,hy,he'⟩
        · exact hsub (hx n)
        · exact False.elim (h ⟨n,y,hy,he'⟩)
      exact (show x∈A \ D from he.symm ▸ mem_iInter.mpr hxW).1
  refine ⟨x,⟨hxA,hxf⟩,?_⟩
  intro y hy
  by_contra hn
  have hp : 0<dist y x := dist_pos.mpr hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/dist y x)
  have hbound := (hSmall n).2.2 y (subset_closure (hy.2 (n+1))) x (hx n)
  have hpos : 0 < (n : ℝ)+1 := by positivity
  have h1 : 1 < (n : ℝ)*dist y x := (div_lt_iff₀ hp).mp hn'
  have h2 : dist y x*((n : ℝ)+1)≤1 := (le_div_iff₀ hpos).mp hbound
  nlinarith

#print axioms local_children
#print axioms refine_partition
#print axioms countable_repair_scheme
end BranchCategory


namespace BranchCategory
open Set Topology
set_option autoImplicit false
set_option warningAsError true

/-- A node is a tagged cell; tags distinguish persistent singleton
cells at different heights. -/
def TreeNode (P : ℕ → Set (Set ℝ)) := {p : ℕ × Set ℝ // p.2 ∈ P p.1}

namespace TreeNode
variable {P : ℕ → Set (Set ℝ)}

def level (t : TreeNode P) : ℕ := t.val.1
def cell (t : TreeNode P) : Set ℝ := t.val.2

theorem cell_mem (t : TreeNode P) : t.cell ∈ P t.level := t.property

theorem ext_node {t u : TreeNode P} (hl : t.level=u.level) (hc : t.cell=u.cell) :
    t=u := Subtype.ext (Prod.ext hl hc)

instance : PartialOrder (TreeNode P) where
  le t u := t.level ≤ u.level ∧ u.cell ⊆ t.cell
  le_refl _ := ⟨le_rfl,Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,k.2.trans h.2⟩
  le_antisymm t u h k := ext_node (le_antisymm h.1 k.1) (Subset.antisymm k.2 h.2)

theorem countable_nodes (A : Set ℝ) (h : Scheme A P) : Countable (TreeNode P) := by
  letI (n : ℕ) : Countable (P n) := (h.partition n).1.to_subtype
  let g : TreeNode P → Σ n : ℕ, P n := fun t => ⟨t.level,⟨t.cell,t.cell_mem⟩⟩
  apply Function.Injective.countable (f := g)
  intro t u he
  apply Subtype.ext
  exact congrArg (fun z : Σ n : ℕ, P n => (z.1,z.2.val)) he

theorem same_level (A : Set ℝ) (h : Scheme A P) {t u : TreeNode P}
    (hl : t.level=u.level) {x : ℝ} (ht : x∈t.cell) (hu : x∈u.cell) : t=u := by
  apply ext_node hl
  by_contra hn
  have huP : u.cell∈P t.level := hl.symm ▸ u.cell_mem
  exact Set.disjoint_left.mp ((h.partition t.level).2.1 t.cell_mem huP hn) ht hu

theorem cell_nonempty (A : Set ℝ) (h : Scheme A P) (t : TreeNode P) :
    (t.cell∩A).Nonempty := ((h.partition t.level).2.2.2 _ t.cell_mem).1

noncomputable def atPoint (A : Set ℝ) (h : Scheme A P) (x : A) (n : ℕ) : TreeNode P :=
  ⟨(n,Classical.choose ((h.partition n).2.2.1 x.val x.property)),
    (Classical.choose_spec ((h.partition n).2.2.1 x.val x.property)).1⟩

theorem atPoint_level (A : Set ℝ) (h : Scheme A P) (x : A) (n : ℕ) :
    (atPoint A h x n).level=n := rfl

theorem atPoint_mem (A : Set ℝ) (h : Scheme A P) (x : A) (n : ℕ) :
    x.val∈(atPoint A h x n).cell :=
  (Classical.choose_spec ((h.partition n).2.2.1 x.val x.property)).2

theorem atPoint_eq (A : Set ℝ) (h : Scheme A P) (x : A) (t : TreeNode P)
    (hx : x.val∈t.cell) : atPoint A h x t.level=t :=
  same_level A h rfl (atPoint_mem A h x _) hx

theorem atPoint_step (A : Set ℝ) (h : Scheme A P) (x : A) (n : ℕ) :
    atPoint A h x n ≤ atPoint A h x (n+1) := by
  let t := atPoint A h x (n+1)
  obtain ⟨B,hB,hsub⟩ := h.parent n t.cell t.cell_mem
  let u : TreeNode P := ⟨(n,B),hB⟩
  have hu : x.val∈u.cell := hsub (subset_closure (atPoint_mem A h x (n+1)))
  have he : atPoint A h x n=u := same_level A h rfl (atPoint_mem A h x n) hu
  rw [he]
  exact ⟨Nat.le_succ _,subset_closure.trans hsub⟩

theorem atPoint_mono (A : Set ℝ) (h : Scheme A P) (x : A) :
    Monotone (atPoint A h x) := monotone_nat_of_le_succ (atPoint_step A h x)

theorem common_point_compatible (A : Set ℝ) (h : Scheme A P) (x : A)
    {t u : TreeNode P} (ht : x.val∈t.cell) (hu : x.val∈u.cell) :
    Compatible t u := by
  rw [← atPoint_eq A h x t ht,← atPoint_eq A h x u hu]
  rcases le_total t.level u.level with hl | hl
  · exact Or.inl (atPoint_mono A h x hl)
  · exact Or.inr (atPoint_mono A h x hl)

theorem ancestor_unique (A : Set ℝ) (h : Scheme A P) (t : TreeNode P)
    (n : ℕ) (hn : n≤t.level) :
    ∃! u : TreeNode P, u.level=n ∧ u≤t := by
  obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
  let z : A := ⟨x,hxA⟩
  refine ⟨atPoint A h z n,⟨rfl,?_⟩,?_⟩
  · rw [← atPoint_eq A h z t hxt]
    exact atPoint_mono A h z hn
  · intro u hu
    exact same_level A h hu.1 (hu.2.2 hxt) (atPoint_mem A h z n)

theorem point_maximal (A : Set ℝ) (h : Scheme A P) (x : A) :
    MaxChain {t : TreeNode P | x.val∈t.cell} := by
  constructor
  · intro t ht u hu
    exact common_point_compatible A h x ht hu
  · intro t
    by_cases ht : x.val∈t.cell
    · exact Or.inl ht
    · refine Or.inr ⟨atPoint A h x t.level,atPoint_mem A h x _,?_⟩
      intro hc
      apply ht
      rcases hc with hc | hc
      · exact hc.2 (atPoint_mem A h x _)
      · have he : t=atPoint A h x t.level := by
          obtain ⟨y,hy,_⟩ := cell_nonempty A h t
          exact same_level A h rfl hy (hc.2 hy)
        rw [he]
        exact atPoint_mem A h x _

/-- Maximal chains visit every natural-number level. A bounded
chain extends by choosing any point of its highest cell. -/
theorem maximal_visits (A : Set ℝ) (hA : A.Nonempty) (h : Scheme A P)
    (M : Set (TreeNode P)) (hM : MaxChain M) (n : ℕ) :
    ∃ t∈M, t.level=n := by
  classical
  have addable (s : TreeNode P) (hs : ∀ u∈M, Compatible s u) : s∈M := by
    rcases hM.2 s with hm | ⟨u,hu,hn⟩
    · exact hm
    · exact False.elim (hn (hs u hu))
  have high (k : ℕ) (t : TreeNode P) (ht : t∈M) (hk : k≤t.level) :
      ∃ s∈M, s.level=k := by
    obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
    let z : A := ⟨x,hxA⟩
    let s := atPoint A h z k
    have hst : s≤t := by
      rw [← atPoint_eq A h z t hxt]
      exact atPoint_mono A h z hk
    refine ⟨s,addable s (fun u hu => ?_),rfl⟩
    rcases hM.1 t ht u hu with htu | hut
    · exact Or.inl (hst.trans htu)
    · exact common_point_compatible A h z (atPoint_mem A h z k) (hut.2 hxt)
  induction n with
  | zero =>
    by_cases hne : M.Nonempty
    · obtain ⟨t,ht⟩ := hne
      exact high 0 t ht (Nat.zero_le _)
    · obtain ⟨x,hx⟩ := hA
      refine ⟨atPoint A h ⟨x,hx⟩ 0,addable _ (fun u hu => False.elim (hne ⟨u,hu⟩)),rfl⟩
  | succ n ih =>
    by_cases hhigh : ∃ t∈M, n+1≤t.level
    · obtain ⟨t,ht,hn⟩ := hhigh
      exact high (n+1) t ht hn
    · obtain ⟨t,ht,hn⟩ := ih
      obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
      let z : A := ⟨x,hxA⟩
      refine ⟨atPoint A h z (n+1),addable _ (fun u hu => ?_),rfl⟩
      have hul : u.level≤n := by
        by_contra hbad
        exact hhigh ⟨u,hu,by omega⟩
      have hut : u≤t := by
        rcases hM.1 u hu t ht with hut | htu
        · exact hut
        · have htl := htu.1
          have he : u.level=t.level := by omega
          have heu : u=t := by
            obtain ⟨y,hy,_⟩ := cell_nonempty A h u
            exact same_level A h he hy (htu.2 hy)
          exact heu.le
      exact common_point_compatible A h z (atPoint_mem A h z _) (hut.2 hxt)

theorem maximal_realized (A : Set ℝ) (hA : A.Nonempty) (h : Scheme A P)
    (M : Set (TreeNode P)) (hM : MaxChain M) :
    ∃ x∈A, ∀ t : TreeNode P, x∈t.cell ↔ t∈M := by
  classical
  choose f hf hlev using maximal_visits A hA h M hM
  have hstep (n : ℕ) : f n≤f (n+1) := by
    rcases hM.1 (f n) (hf n) (f (n+1)) (hf _) with hs | hs
    · exact hs
    · have hl := hs.1
      rw [hlev,hlev] at hl
      omega
  have hmem (n : ℕ) : (f n).cell∈P n := by
    have hh := (f n).cell_mem
    rw [hlev n] at hh
    exact hh
  obtain ⟨x,hx,_⟩ := h.complete (fun n => (f n).cell) hmem (fun n => (hstep n).2)
  refine ⟨x,hx.1,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have he : t=f t.level := same_level A h (hlev _).symm ht (hx.2 _)
    exact he.symm ▸ hf _
  · intro ht
    have he : t=f t.level := by
      rcases hM.1 t ht (f t.level) (hf _) with hle | hle
      · obtain ⟨y,hy,_⟩ := cell_nonempty A h (f t.level)
        exact same_level A h (hlev _).symm (hle.2 hy) hy
      · obtain ⟨y,hy,_⟩ := cell_nonempty A h t
        exact same_level A h (hlev _).symm hy (hle.2 hy)
    exact he.symm ▸ hx.2 _

theorem point_separated (A : Set ℝ) (h : Scheme A P) (x y : A) (hne : x.val≠y.val) :
    ∃ t : TreeNode P, x.val∈t.cell ∧ y.val∉t.cell := by
  classical
  by_contra hn
  let f (n : ℕ) := (atPoint A h x n).cell
  obtain ⟨z,_,hu⟩ := h.complete f (fun n => (atPoint A h x n).cell_mem)
    (fun n => (atPoint_step A h x n).2)
  have hx : x.val=z := hu x.val ⟨x.property,atPoint_mem A h x⟩
  have hy : y.val=z := hu y.val ⟨y.property,fun n => by
    by_contra hbad
    exact hn ⟨atPoint A h x n,atPoint_mem A h x n,hbad⟩⟩
  exact hne (hx.trans hy.symm)

theorem scheme_carrier (A : Set ℝ) (hA : A.Nonempty) (h : Scheme A P) :
    CarrierModel A (fun t : TreeNode P => A∩t.cell) := by
  constructor
  · intro t
    refine ⟨inter_subset_left,?_⟩
    intro a ha b hb x hx hax hxb
    exact ⟨hx,((h.partition t.level).2.2.2 _ t.cell_mem).2.1.out ha.2 hb.2 ⟨hax,hxb⟩⟩
  · intro t u hn
    apply Set.disjoint_left.mpr
    intro x ht hu
    exact hn (common_point_compatible A h ⟨x,ht.1⟩ ht.2 hu.2)
  · intro x hx
    have he : {t : TreeNode P | x∈A∩t.cell}={t : TreeNode P | x∈t.cell} := by
      ext t
      exact ⟨fun ht => ht.2,fun ht => ⟨hx,ht⟩⟩
    rw [he]
    exact point_maximal A h ⟨x,hx⟩
  · intro M hM
    obtain ⟨x,hx,he⟩ := maximal_realized A hA h M hM
    exact ⟨x,hx,fun t => ⟨fun ht => (he t).mp ht.2,fun ht => ⟨hx,(he t).mpr ht⟩⟩⟩
  · intro x hx y hy hne
    obtain ⟨t,ht,hu⟩ := point_separated A h ⟨x,hx⟩ ⟨y,hy⟩ hne
    exact ⟨t,⟨hx,ht⟩,fun h => hu h.2⟩

end TreeNode

/-- Exact countable maximal-chain carrier characterization, with
a constructive countable leveled tree in the reverse direction. -/
theorem countable_carrier_iff (A : Set ℝ) (hA : A.Nonempty) :
    (∃ (I : Type) (_ : PartialOrder I) (_ : Countable I) (C : I → Set ℝ),
      CarrierModel A C) ↔ ∃ D⊆A, D.Countable ∧ IsGδ (A \ D) := by
  constructor
  · rintro ⟨I,hI,hIc,C,hC⟩
    letI := hI
    letI := hIc
    exact carrierModel_countable_repair hC
  · rintro ⟨D,_,hDc,hG⟩
    obtain ⟨P,hP⟩ := countable_repair_scheme hA hDc hG
    exact ⟨TreeNode P,inferInstance,TreeNode.countable_nodes A hP,
      fun t => A∩t.cell,TreeNode.scheme_carrier A hA hP⟩

#print axioms TreeNode.ancestor_unique
#print axioms TreeNode.maximal_visits
#print axioms TreeNode.maximal_realized
#print axioms TreeNode.scheme_carrier
#print axioms countable_carrier_iff
end BranchCategory


namespace BranchCategory.TreeNode
open Set Topology
set_option autoImplicit false
set_option warningAsError true
variable {P : ℕ → Set (Set ℝ)}

/-- The sibling ordering is the actual left-to-right ordering
of disjoint convex real cells, not an arbitrary linear extension. -/
theorem convex_cells_left {B C : Set ℝ} (hB : OrdConnected B)
    (hC : OrdConnected C) (hd : Disjoint B C)
    {x y : ℝ} (hx : x∈B) (hy : y∈C) (hxy : x<y) :
    ∀ b∈B, ∀ c∈C, b<c := by
  intro b hb c hc
  have hxc : x<c := lt_of_not_ge (fun h =>
    Set.disjoint_left.mp hd hx (hC.out hc hy ⟨h,hxy.le⟩))
  exact lt_of_not_ge (fun h => Set.disjoint_left.mp hd
    (hB.out hx hb ⟨hxc.le,h⟩) hc)

def LexBefore (f g : ℕ → TreeNode P) : Prop :=
  ∃ n : ℕ, (∀ k<n, f k=g k) ∧
    ∀ b∈(f n).cell, ∀ c∈(g n).cell, b<c

/-- The order of realized points is exactly the lexicographic
order of their distinct branches. -/
theorem point_order_iff (A : Set ℝ) (h : Scheme A P) (x y : A) :
    x.val<y.val ↔ LexBefore (atPoint A h x) (atPoint A h y) := by
  classical
  constructor
  · intro hxy
    obtain ⟨t,ht,hu⟩ := point_separated A h x y hxy.ne
    have hex : ∃ n, atPoint A h x n≠atPoint A h y n := by
      refine ⟨t.level,?_⟩
      intro he
      have hxt := atPoint_eq A h x t ht
      exact hu (hxt ▸ (he.symm ▸ atPoint_mem A h y t.level))
    let n := Nat.find hex
    have hne := Nat.find_spec hex
    have hcne : (atPoint A h x n).cell≠(atPoint A h y n).cell :=
      fun he => hne (ext_node rfl he)
    have hd := (h.partition n).2.1 (atPoint A h x n).cell_mem
      (atPoint A h y n).cell_mem hcne
    exact ⟨n,fun k hk => by
      by_contra hbad
      exact Nat.find_min hex hk hbad,
      convex_cells_left
        ((h.partition n).2.2.2 _ (atPoint A h x n).cell_mem).2.1
        ((h.partition n).2.2.2 _ (atPoint A h y n).cell_mem).2.1
        hd (atPoint_mem A h x n) (atPoint_mem A h y n) hxy⟩
  · rintro ⟨n,_,hord⟩
    exact hord x.val (atPoint_mem A h x n) y.val (atPoint_mem A h y n)

#print axioms convex_cells_left
#print axioms point_order_iff
end BranchCategory.TreeNode


namespace MonotoneRepair
open Set Topology MonotoneCompression HereditaryCompression
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Canonical monotone open lift of a relative open set. -/
def liftOpen {Y : Type v} [TopologicalSpace Y] (f : Y → X) (U : Set Y) : Set X :=
  ⋃₀ {V : Set X | IsOpen V ∧ f ⁻¹' V ⊆ U}

theorem liftOpen_open {Y : Type v} [TopologicalSpace Y] (f : Y → X) (U : Set Y) :
    IsOpen (liftOpen f U) := isOpen_sUnion (fun _ h => h.1)

theorem liftOpen_mono {Y : Type v} [TopologicalSpace Y] (f : Y → X) :
    Monotone (liftOpen f) := by
  intro U V h x hx
  obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
  exact mem_sUnion.mpr ⟨W,⟨hW.1,hW.2.trans h⟩,hxW⟩

theorem liftOpen_trace {Y : Type v} [TopologicalSpace Y] (f : Y → X)
    (hf : IsInducing f) {U : Set Y} (hU : IsOpen U) :
    f ⁻¹' liftOpen f U=U := by
  ext y
  constructor
  · intro hy
    obtain ⟨W,hW,hyW⟩ := mem_sUnion.mp hy
    exact hW.2 hyW
  · intro hy
    obtain ⟨W,hW,he⟩ := hf.isOpen_iff.mp hU
    have hyW : y∈f ⁻¹' W := by rw [he]; exact hy
    exact mem_sUnion.mpr ⟨W,⟨hW,he ▸ Subset.rfl⟩,hyW⟩

/-- F-sigma embeddings preserve mL, with an operator monotone
on all covers and no order or perfection premise. -/
theorem monotone_fsigma_embedding {Y : Type v} [TopologicalSpace Y]
    (f : Y → X) (hf : IsEmbedding f) (hX : MonotoneLindelof X)
    (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n))
    (he : range f=⋃ n, F n) : MonotoneLindelof Y := by
  classical
  obtain ⟨r,hr,hm⟩ := hX
  let L (n : ℕ) (U : Set (Set Y)) : Set (Set X) :=
    insert (F n)ᶜ (liftOpen f '' U)
  have hL (n : ℕ) (U : Set (Set Y)) (hU : Cover U) : Cover (L n U) := by
    constructor
    · intro O hO
      rcases mem_insert_iff.mp hO with h | ⟨V,hV,rfl⟩
      · rw [h]
        exact (hF n).isOpen_compl
      · exact liftOpen_open f V
    · intro x
      by_cases hx : x∈F n
      · have hx' : x∈range f := he.symm ▸ mem_iUnion.mpr ⟨n,hx⟩
        obtain ⟨y,rfl⟩ := hx'
        obtain ⟨V,hV,hyV⟩ := hU.2 y
        refine ⟨liftOpen f V,mem_insert_of_mem _ ⟨V,hV,rfl⟩,?_⟩
        change y∈f ⁻¹' liftOpen f V
        rw [liftOpen_trace f hf.isInducing (hU.1 V hV)]
        exact hyV
      · exact ⟨(F n)ᶜ,mem_insert _ _,hx⟩
  let R (n : ℕ) (U : Set (Set Y)) :=
    (fun O : Set X => f ⁻¹' O) '' {O∈r (L n U) | (O∩F n).Nonempty}
  let s (U : Set (Set Y)) := ⋃ n, R n U
  refine ⟨s,?_,?_⟩
  · intro U hU
    refine ⟨⟨?_,?_⟩,Set.countable_iUnion (fun n =>
      (((hr _ (hL n U hU)).2.1).mono (show {O∈r (L n U) | (O∩F n).Nonempty} ⊆
        r (L n U) from fun _ h => h.1)).image _),?_⟩
    · intro V hV
      obtain ⟨n,hV⟩ := mem_iUnion.mp hV
      obtain ⟨O,hO,rfl⟩ := hV
      exact ((hr _ (hL n U hU)).1.1 _ hO.1).preimage hf.continuous
    · intro y
      have hy : f y∈⋃ n,F n := he ▸ mem_range_self y
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨O,hO,hyO⟩ := (hr _ (hL n U hU)).1.2 (f y)
      exact ⟨f ⁻¹' O,mem_iUnion.mpr ⟨n,O,⟨hO,f y,hyO,hn⟩,rfl⟩,hyO⟩
    · intro V hV
      obtain ⟨n,hV⟩ := mem_iUnion.mp hV
      obtain ⟨O,hO,rfl⟩ := hV
      obtain ⟨W,hW,hsub⟩ := (hr _ (hL n U hU)).2.2 O hO.1
      rcases mem_insert_iff.mp hW with hw | ⟨T,hT,rfl⟩
      · obtain ⟨x,hx,hxF⟩ := hO.2
        exact False.elim ((hw ▸ hsub hx : x∈(F n)ᶜ) hxF)
      · refine ⟨T,hT,?_⟩
        rw [← liftOpen_trace f hf.isInducing (hU.1 T hT)]
        exact preimage_mono hsub
  · intro U V hU hV huv W hW
    obtain ⟨n,hW⟩ := mem_iUnion.mp hW
    obtain ⟨O,hO,rfl⟩ := hW
    have hLV : Refines (L n U) (L n V) := by
      intro P hP
      rcases mem_insert_iff.mp hP with hp | ⟨T,hT,rfl⟩
      · exact ⟨(F n)ᶜ,mem_insert _ _,hp ▸ Subset.rfl⟩
      · obtain ⟨T',hT',hsub⟩ := huv T hT
        exact ⟨liftOpen f T',mem_insert_of_mem _ ⟨T',hT',rfl⟩,liftOpen_mono f hsub⟩
    obtain ⟨O',hO',hsub⟩ := hm _ _ (hL n U hU) (hL n V hV) hLV O hO.1
    obtain ⟨x,hx,hxF⟩ := hO.2
    exact ⟨f ⁻¹' O',mem_iUnion.mpr ⟨n,O',⟨hO',x,hsub hx,hxF⟩,rfl⟩,preimage_mono hsub⟩

theorem monotone_open_perfect (hX : MonotoneLindelof X) (hp : Perfect X)
    (A : Set X) (hA : IsOpen A) : MonotoneLindelof A := by
  obtain ⟨V,hV,he⟩ := CategoryWitness.gdelta_sequence _ (hp Aᶜ hA.isClosed_compl)
  have hEq : range (Subtype.val : A → X)=⋃ n,(V n)ᶜ := by
    rw [Subtype.range_coe]
    ext x
    constructor
    · intro hx
      by_contra hn
      have hx' : x∈⋂ n,V n := mem_iInter.mpr (fun n => by
        by_contra h
        exact hn (mem_iUnion.mpr ⟨n,h⟩))
      exact (he.symm ▸ hx' : x∈Aᶜ) hx
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      by_contra h
      exact hn (mem_iInter.mp (he ▸ (show x∈Aᶜ from h)) n)
  exact monotone_fsigma_embedding Subtype.val IsEmbedding.subtypeVal hX
    (fun n => (V n)ᶜ) (fun n => (hV n).isClosed_compl) hEq

/-- A chain of open sets admits countably many cofinal members
in a hereditarily Lindelof space. This cofinality, rather than
an arbitrary subcover, is what ensures monotonicity. -/
theorem chain_cofinal (h : ∀ A : Set X, LindelofTrace A)
    (C : Set (Set X)) (ho : ∀ V∈C, IsOpen V)
    (hc : ∀ V∈C, ∀ W∈C, V⊆W ∨ W⊆V) :
    ∃ D⊆C, D.Countable ∧ Refines C D := by
  classical
  obtain ⟨D,hD,hDc,hcov⟩ := h (⋃₀ C) C ho (fun _ hx => mem_sUnion.mp hx)
  by_cases hm : ∃ M∈C, ∀ V∈C, V⊆M
  · obtain ⟨M,hM,hm⟩ := hm
    exact ⟨{M},singleton_subset_iff.mpr hM,Set.countable_singleton _,fun V hV => ⟨M,rfl,hm V hV⟩⟩
  · refine ⟨D,hD,hDc,?_⟩
    intro V hV
    by_contra hn
    apply hm
    refine ⟨V,hV,?_⟩
    intro W hW x hx
    obtain ⟨O,hO,hxO⟩ := hcov x (mem_sUnion.mpr ⟨W,hW,hx⟩)
    rcases hc V hV O (hD hO) with hVO | hOV
    · exact False.elim (hn ⟨O,hO,hVO⟩)
    · exact hOV hxO

/-- A cover-independent countable family of chains, together
with countably many isolated local witnesses, gives mL. -/
theorem chain_base_monotone {I : Type v} [Countable I]
    (h : ∀ A : Set X, LindelofTrace A)
    (C : I → Set (Set X)) (ho : ∀ i V, V∈C i → IsOpen V)
    (hc : ∀ i V, V∈C i → ∀ W∈C i, V⊆W ∨ W⊆V)
    (B : Set (Set X)) (hBc : B.Countable) (hBo : ∀ V∈B, IsOpen V)
    (hbase : ∀ x : X, ∀ U : Set X, IsOpen U → x∈U →
      ∃ V, (V∈B ∨ ∃ i, V∈C i) ∧ x∈V ∧ V⊆U) : MonotoneLindelof X := by
  classical
  let A (U : Set (Set X)) (i : I) := {V∈C i | ∃ O∈U, V⊆O}
  have hw (U : Set (Set X)) (i : I) :=
    chain_cofinal h (A U i) (fun V hV => ho i V hV.1)
      (fun V hV W hW => hc i V hV.1 W hW.1)
  choose D hD hDc hcov using hw
  let R (U : Set (Set X)) := {V∈B | ∃ O∈U, V⊆O} ∪ ⋃ i, D U i
  refine ⟨R,?_,?_⟩
  · intro U hU
    refine ⟨⟨?_,?_⟩, (hBc.mono (fun _ h => h.1)).union
      (Set.countable_iUnion (hDc U)),?_⟩
    · intro V hV
      rcases hV with hV | hV
      · exact hBo V hV.1
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hV
        exact ho i V (hD U i hi).1
    · intro x
      obtain ⟨O,hO,hx⟩ := hU.2 x
      obtain ⟨V,hV,hxV,hsub⟩ := hbase x O (hU.1 O hO) hx
      rcases hV with hB | ⟨i,hi⟩
      · exact ⟨V,Or.inl ⟨hB,O,hO,hsub⟩,hxV⟩
      · obtain ⟨W,hW,hVW⟩ := hcov U i V ⟨hi,O,hO,hsub⟩
        exact ⟨W,Or.inr (mem_iUnion.mpr ⟨i,hW⟩),hVW hxV⟩
    · intro V hV
      rcases hV with hV | hV
      · exact hV.2
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hV
        exact (hD U i hi).2
  · intro U V _ _ hUV W hW
    rcases hW with hW | hW
    · obtain ⟨O,hO,hsub⟩ := hW.2
      obtain ⟨P,hP,hOP⟩ := hUV O hO
      exact ⟨W,Or.inl ⟨hW.1,P,hP,hsub.trans hOP⟩,Subset.rfl⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hW
      obtain ⟨O,hO,hWO⟩ := (hD U i hi).2
      obtain ⟨P,hP,hOP⟩ := hUV O hO
      obtain ⟨T,hT,hWT⟩ := hcov V i W ⟨(hD U i hi).1,P,hP,hWO.trans hOP⟩
      exact ⟨T,Or.inr (mem_iUnion.mpr ⟨i,hT⟩),hWT⟩

section Ordered
variable [LinearOrder X]

def Side (d : X) (b : Bool) : Set (Set X) :=
  {W | ∃ V : Set X, IsOpen V ∧ OrdConnected V ∧ d∈V ∧
    W=V∩(if b then Ioi d else Iio d)}

theorem side_chain (d : X) (b : Bool) (V W : Set X)
    (hV : V∈Side d b) (hW : W∈Side d b) : V⊆W ∨ W⊆V := by
  classical
  obtain ⟨A,_,hA,hdA,rfl⟩ := hV
  obtain ⟨B,_,hB,hdB,rfl⟩ := hW
  by_contra hn
  have hx : ∃ x∈A∩(if b then Ioi d else Iio d), x∉B∩(if b then Ioi d else Iio d) := by
    by_contra h
    exact hn (Or.inl (fun x hx => by
      by_contra hn'
      exact h ⟨x,hx,hn'⟩))
  have hy : ∃ y∈B∩(if b then Ioi d else Iio d), y∉A∩(if b then Ioi d else Iio d) := by
    by_contra h
    exact hn (Or.inr (fun y hy => by
      by_contra hn'
      exact h ⟨y,hy,hn'⟩))
  obtain ⟨x,⟨hxA,hx⟩,hxB⟩ := hx
  obtain ⟨y,⟨hyB,hy⟩,hyA⟩ := hy
  cases b
  · have hx' : x<d := hx
    have hy' : y<d := hy
    rcases le_total x y with h | h
    · exact hyA ⟨hA.out hxA hdA ⟨h,hy'.le⟩,hy⟩
    · exact hxB ⟨hB.out hyB hdB ⟨h,hx'.le⟩,hx⟩
  · have hx' : d<x := hx
    have hy' : d<y := hy
    rcases le_total x y with h | h
    · exact hxB ⟨hB.out hdB hyB ⟨hx'.le,h⟩,hx⟩
    · exact hyA ⟨hA.out hdA hxA ⟨hy'.le,h⟩,hy⟩

/-- No transfinite tree is needed for the separable case of
Gruenhage's theorem: two chains per dense anchor suffice. -/
theorem separable_ordered_monotone (hGO : ConvexLocal X)
    (hHL : ∀ A : Set X, LindelofTrace A)
    (D : Set X) (hD : D.Countable) (hd : Dense D)
    (hbase : ∀ x : X, ∃ B : Set (Set X), B.Countable ∧
      (∀ V∈B, IsOpen V ∧ x∈V) ∧
      ∀ U : Set X, IsOpen U → x∈U → ∃ V∈B, V⊆U) :
    MonotoneLindelof X := by
  classical
  have hw (d : D) := hbase d.val
  choose B hBc hBo hB using hw
  letI : Countable D := hD.to_subtype
  apply chain_base_monotone hHL (fun p : D×Bool => Side p.1.val p.2) ?_
    (fun p V hV W hW => side_chain p.1.val p.2 V W hV hW)
    (⋃ d : D,B d) (Set.countable_iUnion hBc) ?_ ?_
  · intro p W hW
    obtain ⟨V,hV,_,_,rfl⟩ := hW
    cases hb : p.2
    · simpa only [hb,Bool.false_eq_true,if_false] using hV.inter (hGO.1 p.1.val).2
    · simpa only [hb,if_true] using hV.inter (hGO.1 p.1.val).1
  · intro W hW
    obtain ⟨d,hdW⟩ := mem_iUnion.mp hW
    exact (hBo d W hdW).1
  · intro x U hU hx
    obtain ⟨V,hV,hxV,hsub,hconv⟩ := hGO.2 x U hU hx
    obtain ⟨d,hdV,hdD⟩ := mem_closure_iff.mp (hd x) V hV hxV
    rcases lt_trichotomy d x with hdx | he | hxd
    · refine ⟨V∩Ioi d,Or.inr ⟨(⟨d,hdD⟩,true),V,hV,hconv,hdV,rfl⟩,⟨hxV,hdx⟩,?_⟩
      exact inter_subset_left.trans hsub
    · subst d
      obtain ⟨W,hW,hWU⟩ := hB ⟨x,hdD⟩ U hU hx
      exact ⟨W,Or.inl (mem_iUnion.mpr ⟨⟨x,hdD⟩,hW⟩),(hBo _ W hW).2,hWU⟩
    · refine ⟨V∩Iio d,Or.inr ⟨(⟨d,hdD⟩,false),V,hV,hconv,hdV,rfl⟩,⟨hxV,hxd⟩,?_⟩
      exact inter_subset_left.trans hsub

end Ordered
#print axioms liftOpen_trace
#print axioms monotone_fsigma_embedding
#print axioms monotone_open_perfect
#print axioms chain_cofinal
#print axioms chain_base_monotone
#print axioms separable_ordered_monotone
end MonotoneRepair


namespace SouslinRepair
open Set Topology HereditaryCompression MonotoneCompression
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [tGO : TopologicalSpace X]

/-- The P26 maximal-disjoint selection principle gives countable
cofinal witnesses in *every* subset of a CCC ordered space,
without any transfinite induction. -/
theorem ccc_cofinal (hGO : ConvexLocal X) (hc : ConePruning.CCC X)
    (A : Set X) : ∃ D⊆A, D.Countable ∧ ∀ x∈A, ∃ d∈D, x≤d := by
  classical
  let S : Set (Set X) := {U | ∃ a∈A, ∃ b∈A, U=Ioo a b ∧ U.Nonempty}
  obtain ⟨M,hM,hd,hm⟩ := OrderedCategory.maximal_disjoint S
    (fun U hU => by obtain ⟨a,ha,b,hb,he,hn⟩ := hU; exact hn)
  have hMc : M.Countable := hc M (fun U hU => by
    obtain ⟨a,ha,b,hb,rfl,hn⟩ := hM hU
    exact ⟨(hGO.1 a).1.inter (hGO.1 b).2,hn⟩) hd
  have hw (U : M) : ∃ a∈A, ∃ b∈A, U.val=Ioo a b ∧ U.val.Nonempty :=
    hM U.property
  choose a ha b hb he hn using hw
  letI : Countable M := hMc.to_subtype
  let B := range b
  have hBc : B.Countable := Set.countable_range _
  have hBA : B⊆A := by rintro _ ⟨U,rfl⟩; exact hb U
  by_cases hmax : ∃ m∈A, ∀ x∈A, x ≤ m
  · obtain ⟨m,hmA,hm⟩ := hmax
    exact ⟨{m},singleton_subset_iff.mpr hmA,Set.countable_singleton _,fun x hx => ⟨m,rfl,hm x hx⟩⟩
  · refine ⟨B,hBA,hBc,?_⟩
    intro x hx
    by_contra hbad
    have hmore (z : X) (hz : z∈A) : ∃ y∈A, z<y := by
      by_contra h
      apply hmax
      exact ⟨z,hz,fun y hy => le_of_not_gt (fun hzy => h ⟨y,hy,hzy⟩)⟩
    obtain ⟨y,hy,hxy⟩ := hmore x hx
    obtain ⟨z,hz,hyz⟩ := hmore y hy
    have hS : Ioo x z∈S := ⟨x,hx,z,hz,rfl,y,hxy,hyz⟩
    obtain ⟨U,hU,hnd⟩ := hm _ hS
    let t : M := ⟨U,hU⟩
    have hbx : b t < x := lt_of_not_ge (fun h => hbad ⟨b t,⟨t,rfl⟩,h⟩)
    apply hnd
    rw [show U=Ioo (a t) (b t) from he t]
    exact Set.disjoint_left.mpr (fun w hw hw' =>
      (not_lt_of_ge (hbx.le.trans hw.1.le)) hw'.2)
 
/-- Dual formulation, proved without changing the ambient topology. -/
theorem ccc_coinitial (hGO : ConvexLocal X) (hc : ConePruning.CCC X)
    (A : Set X) : ∃ D⊆A, D.Countable ∧ ∀ x∈A, ∃ d∈D, d≤x := by
  classical
  let S : Set (Set X) := {U | ∃ a∈A, ∃ b∈A, U=Ioo a b ∧ U.Nonempty}
  obtain ⟨M,hM,hd,hm⟩ := OrderedCategory.maximal_disjoint S
    (fun U hU => by obtain ⟨a,ha,b,hb,he,hn⟩ := hU; exact hn)
  have hMc : M.Countable := hc M (fun U hU => by
    obtain ⟨a,ha,b,hb,rfl,hn⟩ := hM hU
    exact ⟨(hGO.1 a).1.inter (hGO.1 b).2,hn⟩) hd
  have hw (U : M) : ∃ a∈A, ∃ b∈A, U.val=Ioo a b ∧ U.val.Nonempty :=
    hM U.property
  choose a ha b hb he hn using hw
  letI : Countable M := hMc.to_subtype
  let B := range a
  have hBc : B.Countable := Set.countable_range _
  have hBA : B⊆A := by rintro _ ⟨U,rfl⟩; exact ha U
  by_cases hmin : ∃ m∈A, ∀ x∈A, m≤x
  · obtain ⟨m,hmA,hm⟩ := hmin
    exact ⟨{m},singleton_subset_iff.mpr hmA,Set.countable_singleton _,fun x hx => ⟨m,rfl,hm x hx⟩⟩
  · refine ⟨B,hBA,hBc,?_⟩
    intro x hx
    by_contra hbad
    have hmore (z : X) (hz : z∈A) : ∃ y∈A, y<z := by
      by_contra h
      apply hmin
      exact ⟨z,hz,fun y hy => le_of_not_gt (fun hyz => h ⟨y,hy,hyz⟩)⟩
    obtain ⟨y,hy,hyx⟩ := hmore x hx
    obtain ⟨z,hz,hzy⟩ := hmore y hy
    have hS : Ioo z x∈S := ⟨z,hz,x,hx,rfl,y,hzy,hyx⟩
    obtain ⟨U,hU,hnd⟩ := hm _ hS
    let t : M := ⟨U,hU⟩
    have hxa : x < a t := lt_of_not_ge (fun h => hbad ⟨a t,⟨t,rfl⟩,h⟩)
    apply hnd
    rw [show U=Ioo (a t) (b t) from he t]
    exact Set.disjoint_left.mpr (fun w hw hw' =>
      (not_lt_of_ge (hw.2.le.trans hxa.le)) hw'.1)

/-- All convex covers of an open trace can be compressed by
maximal disjoint carriers, and then by the two cofinal directions
on the family crossing each chosen carrier. -/
theorem ccc_convex_cover (hGO : ConvexLocal X) (hc : ConePruning.CCC X)
    (S : Set (Set X)) (hS : ∀ U∈S, IsOpen U ∧ OrdConnected U ∧ U.Nonempty) :
    ∃ W⊆S, W.Countable ∧ ⋃₀ S⊆⋃₀ W := by
  classical
  obtain ⟨M,hM,hd,hm⟩ := OrderedCategory.maximal_disjoint S (fun U hU => (hS U hU).2.2)
  have hMc : M.Countable := hc M (fun U hU => ⟨(hS U (hM hU)).1,(hS U (hM hU)).2.2⟩) hd
  let T (U : M) := {V∈S | (V∩U.val).Nonempty}
  let A (U : M) := ⋃₀ T U
  have hleft (U : M) := ccc_coinitial hGO hc (A U)
  have hright (U : M) := ccc_cofinal hGO hc (A U)
  choose D hDA hDc hD using hleft
  choose E hEA hEc hE using hright
  letI : Countable M := hMc.to_subtype
  have hw (U : M) (x : ↥(D U ∪ E U)) : ∃ V∈T U, x.val∈V :=
    mem_sUnion.mp (show x.val∈A U from by
      rcases x.property with h | h
      · exact hDA U h
      · exact hEA U h)
  choose V hVT hxV using hw
  let W (U : M) := range (V U)
  have hWc (U : M) : (W U).Countable := by
    letI : Countable ↥(D U∪E U) := ((hDc U).union (hEc U)).to_subtype
    exact Set.countable_range _
  let R := M ∪ ⋃ U : M, W U
  refine ⟨R,?_,hMc.union (Set.countable_iUnion hWc),?_⟩
  · intro P hP
    rcases hP with h | h
    · exact hM h
    · obtain ⟨U,hU⟩ := mem_iUnion.mp h
      obtain ⟨x,rfl⟩ := hU
      exact (hVT U x).1
  · intro x hx
    obtain ⟨P,hP,hxP⟩ := mem_sUnion.mp hx
    obtain ⟨B,hB,hnd⟩ := hm P hP
    have hmeet : (P∩B).Nonempty := by
      by_cases h : (P∩B).Nonempty
      · exact h
      · exact False.elim (hnd (Set.disjoint_left.mpr (fun y hyP hyB => h ⟨y,hyP,hyB⟩)))
    let U : M := ⟨B,hB⟩
    have hxA : x∈A U := mem_sUnion.mpr ⟨P,⟨hP,hmeet⟩,hxP⟩
    by_cases hxB : x∈B
    · exact mem_sUnion.mpr ⟨B,Or.inl hB,hxB⟩
    · by_cases hl : ∀ z∈B, x≤z
      · obtain ⟨d,hd,hdx⟩ := hD U x hxA
        let t : ↥(D U ∪ E U) := ⟨d,Or.inl hd⟩
        obtain ⟨z,hzV,hzB⟩ := (hVT U t).2
        have hxV' : x∈V U t :=
          ((hS _ (hVT U t).1).2.1).out (hxV U t) hzV ⟨hdx,hl z hzB⟩
        exact mem_sUnion.mpr ⟨V U t,Or.inr (mem_iUnion.mpr ⟨U,t,rfl⟩),hxV'⟩
      · have hr : ∀ z∈B, z≤x := by
          intro z hz
          apply le_of_not_gt
          intro hz'
          apply hxB
          have hneg : ∃ y∈B, y<x := by
            by_contra h
            apply hl
            exact fun y hy => le_of_not_gt (fun hyx => h ⟨y,hy,hyx⟩)
          obtain ⟨y,hy,hyx⟩ := hneg
          exact ((hS B (hM hB)).2.1).out hy hz ⟨hyx.le,hz'.le⟩
        obtain ⟨e,he,hxe⟩ := hE U x hxA
        let t : ↥(D U ∪ E U) := ⟨e,Or.inr he⟩
        obtain ⟨z,hzV,hzB⟩ := (hVT U t).2
        have hxV' : x∈V U t :=
          ((hS _ (hVT U t).1).2.1).out hzV (hxV U t) ⟨hr z hzB,hxe⟩
        exact mem_sUnion.mpr ⟨V U t,Or.inr (mem_iUnion.mpr ⟨U,t,rfl⟩),hxV'⟩

theorem ccc_go_hereditary (hGO : ConvexLocal X) (hc : ConePruning.CCC X) :
    ∀ A : Set X, LindelofTrace A := by
  classical
  intro A U hU hcov
  let S : Set (Set X) := {V | IsOpen V ∧ OrdConnected V ∧ V.Nonempty ∧ ∃ O∈U, V⊆O}
  have hA : A⊆⋃₀ S := by
    intro x hx
    obtain ⟨O,hO,hxO⟩ := hcov x hx
    obtain ⟨V,hV,hxV,hsub,hconv⟩ := hGO.2 x O (hU O hO) hxO
    exact mem_sUnion.mpr ⟨V,⟨hV,hconv,⟨x,hxV⟩,O,hO,hsub⟩,hxV⟩
  obtain ⟨W,hW,hWc,hcovW⟩ := ccc_convex_cover hGO hc S (fun V hV => ⟨hV.1,hV.2.1,hV.2.2.1⟩)
  have hw (V : W) : ∃ O∈U, V.val⊆O := (hW V.property).2.2.2
  choose O hO hsub using hw
  letI : Countable W := hWc.to_subtype
  refine ⟨range O,?_,Set.countable_range _,?_⟩
  · rintro _ ⟨V,rfl⟩
    exact hO V
  · intro x hx
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp (hcovW (hA hx))
    exact ⟨O ⟨V,hV⟩,⟨⟨V,hV⟩,rfl⟩,hsub ⟨V,hV⟩ hxV⟩

def SeparableWitness (L : Type u) [TopologicalSpace L] : Prop :=
  ∃ D : Set L, D.Countable ∧ Dense D

def SouslinGO : Prop :=
  ∀ (L : Type u) [LinearOrder L] [TopologicalSpace L],
    ConvexLocal L → ConePruning.CCC L → SeparableWitness L

/-- The order topology version of SH, with no consistency claim
encoded as an axiom. -/
def SouslinLOTS : Prop :=
  ∀ (L : Type u) [LinearOrder L] [TopologicalSpace L] [OrderTopology L],
    ConePruning.CCC L → SeparableWitness L

omit [LinearOrder X] in
theorem isolated_countable (hc : ConePruning.CCC X) :
    {x : X | IsOpen ({x} : Set X)}.Countable := by
  let A : Set (Set X) := (fun x : X => ({x} : Set X)) '' {x | IsOpen ({x} : Set X)}
  have hA : A.Countable := hc A (by
    rintro U ⟨x,hx,rfl⟩
    exact ⟨hx,x,rfl⟩) (by
    rintro U ⟨x,hx,rfl⟩ V ⟨y,hy,rfl⟩ hne
    exact Set.disjoint_left.mpr (fun z hz hz' =>
      hne (congrArg (fun x : X => ({x} : Set X)) ((show z=x from hz).symm.trans (show z=y from hz')))))
  let g : {x : X | IsOpen ({x} : Set X)} → A :=
    fun x => ⟨{x.val},⟨x.val,x.property,rfl⟩⟩
  letI : Countable A := hA.to_subtype
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    have h : ({x.val} : Set X)={y.val} := congrArg Subtype.val he
    exact (h ▸ mem_singleton x.val : x.val∈({y.val} : Set X))
  letI : Countable {x : X | IsOpen ({x} : Set X)} := hg.countable
  exact Set.to_countable _

/-- A dense set for the coarser order topology, plus isolated
points of the GO topology, is dense for the GO topology. -/
theorem go_dense_repair [T1Space X] (hGO : ConvexLocal X) (hc : ConePruning.CCC X)
    (D : Set X) (hDc : D.Countable)
    (hD : ∀ a b : X, (Ioo a b : Set X).Nonempty → (Ioo a b∩D).Nonempty) :
    SeparableWitness X := by
  classical
  let E := {x : X | IsOpen ({x} : Set X)}
  refine ⟨D∪E,hDc.union (isolated_countable hc),?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V,hV,hxV,hVU,hconv⟩ := hGO.2 x U hU hx
  by_cases h : (V∩D).Nonempty
  · obtain ⟨y,hyV,hyD⟩ := h
    exact ⟨y,hVU hyV,Or.inl hyD⟩
  · have hf : (V \ {x}).Subsingleton := by
      intro y hy z hz
      by_contra hn
      obtain ⟨a,ha,b,hb,c,hc',hab,hbc⟩ := OrderedCategory.sort_three V x y z hxV hy.1 hz.1
        (fun he => hy.2 he.symm) (fun he => hz.2 he.symm) hn
      obtain ⟨w,hw,hwD⟩ := hD a c ⟨b,hab,hbc⟩
      exact h ⟨w,hconv.out ha hc' ⟨hw.1.le,hw.2.le⟩,hwD⟩
    have hclosed : IsClosed (V \ {x}) := hf.finite.isClosed
    have he : V \ (V \ {x}) = {x} := by
      ext y
      constructor
      · rintro ⟨hy,hbad⟩
        by_contra hn
        exact hbad ⟨hy,hn⟩
      · intro hy
        have hy' : y=x := hy
        subst y
        exact ⟨hxV,fun hn => hn.2 rfl⟩
    have hIso : IsOpen ({x} : Set X) := by
      rw [← he]
      exact hV.sdiff hclosed
    exact ⟨x,hx,Or.inr hIso⟩

theorem SH_lots_to_go [hT1 : T1Space X] (hSH : SouslinLOTS.{u})
    (hGO : ConvexLocal X) (hc : ConePruning.CCC X) : SeparableWitness X := by
  let t : TopologicalSpace X := Preorder.topology X
  have ht : ∀ V : Set X, @IsOpen X t V → @IsOpen X tGO V := by
    intro V hv
    change TopologicalSpace.GenerateOpen _ V at hv
    induction hv with
    | basic U hU =>
      rcases hU with ⟨a,rfl | rfl⟩
      · exact (hGO.1 a).1
      · exact (hGO.1 a).2
    | univ => exact @isOpen_univ X tGO
    | inter U W hU hW ihU ihW => exact @IsOpen.inter X tGO U W ihU ihW
    | sUnion S hS ih => exact @isOpen_sUnion X tGO S ih
  have hccc : @ConePruning.CCC X t := by
    intro U hU hd
    exact hc U (fun V hV => ⟨ht V (hU V hV).1,(hU V hV).2⟩) hd
  have hSep : @SeparableWitness X t := by
    letI : TopologicalSpace X := t
    letI : OrderTopology X := ⟨rfl⟩
    exact hSH X hccc
  change ∃ D : Set X, D.Countable ∧ @Dense X t D at hSep
  obtain ⟨D,hDc,hD⟩ := hSep
  have hIntervals : ∀ a b : X, (Ioo a b : Set X).Nonempty → (Ioo a b∩D).Nonempty := by
    intro a b hne
    letI : TopologicalSpace X := t
    letI : OrderTopology X := ⟨rfl⟩
    obtain ⟨x,hx⟩ := hne
    exact mem_closure_iff.mp (hD x) (Ioo a b) isOpen_Ioo hx
  exact @go_dense_repair X ‹LinearOrder X› tGO hT1 hGO hc D hDc hIntervals

/-- The forward direction of P10, under the standard LOTS
formulation of the Souslin hypothesis. -/
theorem P10_under_SH [T1Space X] (hSH : SouslinLOTS.{u})
    (hGO : ConvexLocal X) (hp : Perfect X) (hm : MonotoneLindelof X) :
    SeparableWitness X :=
  SH_lots_to_go hSH hGO (hereditary_trace_ccc
    (perfect_hereditary_trace (monotone_lindelof_trace hm) hp))

/-- Converse conditional on exactly the remaining Gruenhage
implication. No claim of formalizing set-theoretic independence. -/
theorem P10_converse_reduction
    (hP10 : ∀ (L : Type u) [LinearOrder L] [TopologicalSpace L] [T1Space L],
      ConvexLocal L → Perfect L → MonotoneLindelof L → SeparableWitness L)
    (hG : ∀ (L : Type u) [LinearOrder L] [TopologicalSpace L],
      ConvexLocal L → (∀ A : Set L, LindelofTrace A) → Perfect L → MonotoneLindelof L) :
    ∀ (L : Type u) [LinearOrder L] [TopologicalSpace L] [T1Space L] [RegularSpace L],
      ConvexLocal L → ConePruning.CCC L → SeparableWitness L := by
  intro L _ _ _ _ hGO hc
  have hHL := ccc_go_hereditary hGO hc
  have hp := regular_hereditary_perfect hHL
  exact hP10 L hGO hp (hG L hGO hHL hp)

#print axioms ccc_cofinal
#print axioms ccc_coinitial
#print axioms ccc_convex_cover
#print axioms ccc_go_hereditary
#print axioms go_dense_repair
#print axioms SH_lots_to_go
#print axioms P10_under_SH
#print axioms P10_converse_reduction
end SouslinRepair


namespace SouslinRepair
open Set Topology HereditaryCompression MonotoneCompression
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [T1Space X]

/-- P14 under SH, with the refinement operator constructed rather
than imported from the general first-countable GO theorem. -/
theorem P14_under_SH (hSH : SouslinLOTS.{u}) (hGO : ConvexLocal X)
    (hp : Perfect X) (hm : MonotoneLindelof X) (S : Set X) :
    MonotoneLindelof S := by
  have hHL := perfect_hereditary_trace (monotone_lindelof_trace hm) hp
  have hS_L := lindelof_image_trace_lift (Subtype.val : S → X)
    (hHL (range (Subtype.val : S → X)))
    (fun U hU => IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU)
  have hpS : HereditaryCompression.Perfect S := perfect_embedding (Subtype.val : S → X) IsEmbedding.subtypeVal hp
  have hS_HL := perfect_hereditary_trace hS_L hpS
  have hS_GO := OrderedCategory.convexLocal_subtype hGO S
  obtain ⟨D,hDc,hD⟩ := SH_lots_to_go hSH hS_GO (hereditary_trace_ccc hS_HL)
  exact MonotoneRepair.separable_ordered_monotone hS_GO hS_HL D hDc hD
    (perfect_go_countable_base hS_GO hpS)

#print axioms P14_under_SH
end SouslinRepair

namespace BranchCategory
open Set
set_option autoImplicit false
set_option warningAsError true

/-- P28: a countable tree cannot contain a copy of an
uncountable real order in any sibling set (indeed anywhere). -/
theorem P28_uncountable_carrier_case (A : Set ℝ) (hA : ¬ A.Countable)
    (hG : ∃ D⊆A, D.Countable ∧ IsGδ (A \ D)) :
    ∃ (I : Type) (_ : PartialOrder I) (_ : Countable I) (C : I → Set ℝ),
      CarrierModel A C ∧ ¬ ∃ f : A → I, Function.Injective f := by
  have hne : A.Nonempty := by
    by_contra hn
    exact hA (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  obtain ⟨I,hI,hIc,C,hC⟩ := (countable_carrier_iff A hne).mpr hG
  letI := hIc
  refine ⟨I,hI,hIc,C,hC,?_⟩
  rintro ⟨f,hf⟩
  exact hA (letI : Countable A := hf.countable; Set.to_countable A)

#print axioms P28_uncountable_carrier_case
end BranchCategory


namespace BranchCategory
open Set
set_option autoImplicit false
set_option warningAsError true
universe u
variable {I : Type u} [PartialOrder I]

def TreeLike (I : Type u) [PartialOrder I] : Prop :=
  ∀ t a b : I, a≤t → b≤t → Compatible a b

def Sibling (a b : I) : Prop :=
  a≠b ∧ ∀ t, t<a ↔ t<b

theorem sibling_incompatible {a b : I} (h : Sibling a b) : ¬ Compatible a b := by
  rintro (hab | hba)
  · exact (lt_irrefl a) ((h.2 a).mpr (lt_of_le_of_ne hab h.1))
  · exact (lt_irrefl b) ((h.2 b).mp (lt_of_le_of_ne hba h.1.symm))

theorem maximal_downward (hT : TreeLike I) {M : Set I} (hM : MaxChain M)
    {a t : I} (ht : t∈M) (ha : a≤t) : a∈M := by
  rcases hM.2 a with hm | ⟨b,hb,hn⟩
  · exact hm
  · rcases hM.1 t ht b hb with htb | hbt
    · exact False.elim (hn (Or.inl (ha.trans htb)))
    · exact False.elim (hn (hT t a b ha hbt))

/-- The standard lexicographic comparison of branches uses the
strict order of two distinct nodes with the same predecessor set. -/
def BranchLex (L : I → I → Prop) (M N : Set I) : Prop :=
  ∃ a∈M, ∃ b∈N, Sibling a b ∧ L a b

theorem branch_cylinder_convex (hT : TreeLike I)
    (L : I → I → Prop) (hL : ∀ a b, L a b → ¬ L b a)
    {M N P : Set I} (hM : MaxChain M) (hN : MaxChain N) (hP : MaxChain P)
    (hMN : BranchLex L M N) (hNP : BranchLex L N P)
    {t : I} (htM : t∈M) (htP : t∈P) : t∈N := by
  classical
  by_contra hn
  obtain ⟨a,ha,b,hb,hs,hab⟩ := hMN
  obtain ⟨c,hc,d,hd,hs',hcd⟩ := hNP
  have hat : a≤t := by
    rcases hM.1 a ha t htM with h | h
    · exact h
    · by_cases he : t=a
      · exact he.ge
      · exact False.elim (hn (maximal_downward hT hN hb
          ((hs.2 t).mp (lt_of_le_of_ne h he)).le))
  have hdt : d≤t := by
    rcases hP.1 d hd t htP with h | h
    · exact h
    · by_cases he : t=d
      · exact he.ge
      · exact False.elim (hn (maximal_downward hT hN hc
          ((hs'.2 t).mpr (lt_of_le_of_ne h he)).le))
  have had : a=d := by
    rcases hT t a d hat hdt with h | h
    · apply Classical.byContradiction
      intro he
      have haN := maximal_downward hT hN hc ((hs'.2 a).mpr (lt_of_le_of_ne h he)).le
      exact sibling_incompatible hs (hN.1 a haN b hb)
    · apply Classical.byContradiction
      intro he
      have hdN := maximal_downward hT hN hb ((hs.2 d).mp (lt_of_le_of_ne h (Ne.symm he))).le
      exact sibling_incompatible hs' (hN.1 c hc d hdN)
  subst d
  have hbc : b=c := by
    rcases hN.1 b hb c hc with h | h
    · apply Classical.byContradiction
      intro he
      have hba : b<a := (hs'.2 b).mp (lt_of_le_of_ne h he)
      exact sibling_incompatible hs (Or.inr hba.le)
    · apply Classical.byContradiction
      intro he
      have hca : c<a := (hs.2 c).mpr (lt_of_le_of_ne h (Ne.symm he))
      exact sibling_incompatible hs' (Or.inl hca.le)
  subst c
  exact hL a b hab hcd

/-- Necessity crosswalk from a genuine ordered tree representation:
an order-preserving bijection with maximal chains yields exactly
the convex carrier certificates used in P29. -/
theorem ordered_tree_carrier (A : Set ℝ) (hT : TreeLike I)
    (L : I → I → Prop) (hL : ∀ a b, L a b → ¬ L b a)
    (f : A ≃ {M : Set I // MaxChain M})
    (horder : ∀ x y : A, x.val<y.val → BranchLex L (f x).val (f y).val) :
    ∃ C : I → Set ℝ, CarrierModel A C := by
  classical
  let C (i : I) : Set ℝ := {x | ∃ hx : x∈A, i∈(f ⟨x,hx⟩).val}
  refine ⟨C,?_⟩
  constructor
  · intro i
    refine ⟨fun x hx => hx.choose,?_⟩
    intro a ha b hb x hx hax hxb
    obtain ⟨haA,hai⟩ := ha
    obtain ⟨hbA,hbi⟩ := hb
    by_cases he : x=a
    · subst x
      exact ⟨haA,hai⟩
    · by_cases he' : x=b
      · subst x
        exact ⟨hbA,hbi⟩
      · exact ⟨hx,branch_cylinder_convex hT L hL (f ⟨a,haA⟩).property
          (f ⟨x,hx⟩).property (f ⟨b,hbA⟩).property
          (horder ⟨a,haA⟩ ⟨x,hx⟩ (lt_of_le_of_ne hax (Ne.symm he)))
          (horder ⟨x,hx⟩ ⟨b,hbA⟩ (lt_of_le_of_ne hxb he')) hai hbi⟩
  · intro i j hn
    apply Set.disjoint_left.mpr
    rintro x ⟨hx,hi⟩ ⟨_,hj⟩
    exact hn ((f ⟨x,hx⟩).property.1 i hi j hj)
  · intro x hx
    have he : {i | x∈C i}=(f ⟨x,hx⟩).val := by
      ext i
      exact ⟨fun ⟨_,hi⟩ => hi,fun hi => ⟨hx,hi⟩⟩
    rw [he]
    exact (f ⟨x,hx⟩).property
  · intro M hM
    let x := f.symm ⟨M,hM⟩
    have he : f x=⟨M,hM⟩ := f.apply_symm_apply _
    refine ⟨x.val,x.property,fun i => ?_⟩
    change (∃ hx : x.val∈A, i∈(f ⟨x.val,hx⟩).val) ↔ i∈M
    constructor
    · rintro ⟨hx,hi⟩
      change i∈(f x).val at hi
      rw [he] at hi
      exact hi
    · intro hi
      refine ⟨x.property,?_⟩
      change i∈(f x).val
      rw [he]
      exact hi
  · intro x hx y hy hne
    apply Classical.byContradiction
    intro hn
    have hsub : (f ⟨x,hx⟩).val⊆(f ⟨y,hy⟩).val := by
      intro i hi
      apply Classical.byContradiction
      intro hbad
      exact hn ⟨i,⟨hx,hi⟩,fun hj => hbad (show i∈(f ⟨y,hy⟩).val from hj.choose_spec)⟩
    have he : (f ⟨x,hx⟩).val=(f ⟨y,hy⟩).val := by
      apply Subset.antisymm hsub
      intro i hi
      rcases (f ⟨x,hx⟩).property.2 i with hm | ⟨j,hj,hbad⟩
      · exact hm
      · exact False.elim (hbad ((f ⟨y,hy⟩).property.1 i hi j (hsub hj)))
    exact hne (congrArg Subtype.val (f.injective (Subtype.ext he)))

theorem P29_ordered_tree_necessity [Countable I] (A : Set ℝ) (hT : TreeLike I)
    (L : I → I → Prop) (hL : ∀ a b, L a b → ¬ L b a)
    (f : A ≃ {M : Set I // MaxChain M})
    (horder : ∀ x y : A, x.val<y.val → BranchLex L (f x).val (f y).val) :
    ∃ D⊆A, D.Countable ∧ IsGδ (A \ D) := by
  obtain ⟨C,hC⟩ := ordered_tree_carrier A hT L hL f horder
  exact carrierModel_countable_repair hC

#print axioms branch_cylinder_convex
#print axioms ordered_tree_carrier
#print axioms P29_ordered_tree_necessity
end BranchCategory


namespace BranchCategory
open Set
set_option autoImplicit false
set_option warningAsError true

/-- A single representation interface: well-founded strict predecessors,
linearly ordered ancestor sets, and strict linear ordering on siblings.
Only the sibling comparisons are used in branch lexicography. -/
structure OrderedTree (I : Type) [PartialOrder I] (L : I → I → Prop) : Prop where
  wf : WellFounded ((· < ·) : I → I → Prop)
  tree : TreeLike I
  asymm : ∀ a b, L a b → ¬ L b a
  sibling_total : ∀ a b, Sibling a b → L a b ∨ L b a
  trans : ∀ a b c, L a b → L b c → L a c

def OrderedRepresentation (A : Set ℝ) (I : Type) [PartialOrder I]
    (L : I → I → Prop) : Prop :=
  OrderedTree I L ∧ ∃ f : A ≃ {M : Set I // MaxChain M},
    ∀ x y : A, x.val < y.val ↔ BranchLex L (f x).val (f y).val

namespace TreeNode
variable {P : ℕ → Set (Set ℝ)}

theorem strict_level (A : Set ℝ) (h : Scheme A P) {t u : TreeNode P}
    (htu : t<u) : t.level < u.level := by
  apply lt_of_le_of_ne htu.le.1
  intro he
  obtain ⟨x,hx,_⟩ := cell_nonempty A h u
  exact htu.ne (same_level A h he (htu.le.2 hx) hx)

theorem treeLike (A : Set ℝ) (h : Scheme A P) : TreeLike (TreeNode P) := by
  intro t a b ha hb
  obtain ⟨x,hx,hxA⟩ := cell_nonempty A h t
  exact common_point_compatible A h ⟨x,hxA⟩ (ha.2 hx) (hb.2 hx)

def Left (t u : TreeNode P) : Prop :=
  ∀ b∈t.cell, ∀ c∈u.cell, b<c

theorem sibling_level (A : Set ℝ) (h : Scheme A P) {t u : TreeNode P}
    (hs : Sibling t u) : t.level=u.level := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · obtain ⟨v,⟨hv,hle⟩,_⟩ := ancestor_unique A h u t.level hlt.le
    have hvu : v<u := lt_of_le_of_ne hle (fun he => hlt.ne (hv.symm.trans (congrArg level he)))
    have hvt := (hs.2 v).mpr hvu
    have hh := strict_level A h hvt
    omega
  · obtain ⟨v,⟨hv,hle⟩,_⟩ := ancestor_unique A h t u.level hlt.le
    have hvt : v<t := lt_of_le_of_ne hle (fun he => hlt.ne (hv.symm.trans (congrArg level he)))
    have hvu := (hs.2 v).mp hvt
    have hh := strict_level A h hvu
    omega

theorem left_asymm (A : Set ℝ) (h : Scheme A P) (t u : TreeNode P)
    (htu : Left t u) : ¬ Left u t := by
  intro hut
  obtain ⟨x,hx,_⟩ := cell_nonempty A h t
  obtain ⟨y,hy,_⟩ := cell_nonempty A h u
  exact (not_lt_of_ge (htu x hx y hy).le) (hut y hy x hx)

theorem left_trans (A : Set ℝ) (h : Scheme A P) (a b c : TreeNode P)
    (hab : Left a b) (hbc : Left b c) : Left a c := by
  obtain ⟨z,hz,_⟩ := cell_nonempty A h b
  exact fun x hx y hy => (hab x hx z hz).trans (hbc z hz y hy)

theorem siblings_left_total (A : Set ℝ) (h : Scheme A P) (t u : TreeNode P)
    (hs : Sibling t u) : Left t u ∨ Left u t := by
  have hl := sibling_level A h hs
  have hne : t.cell ≠ u.cell := fun he => hs.1 (ext_node hl he)
  have hu : u.cell∈P t.level := hl.symm ▸ u.cell_mem
  have hd := (h.partition t.level).2.1 t.cell_mem hu hne
  obtain ⟨x,hx,_⟩ := cell_nonempty A h t
  obtain ⟨y,hy,_⟩ := cell_nonempty A h u
  have hxy : x≠y := fun he => Set.disjoint_left.mp hd hx (he.symm ▸ hy)
  have hc := ((h.partition t.level).2.2.2 _ t.cell_mem).2.1
  have hc' := ((h.partition u.level).2.2.2 _ u.cell_mem).2.1
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact Or.inl (convex_cells_left hc hc' hd hx hy hlt)
  · exact Or.inr (convex_cells_left hc' hc hd.symm hy hx hlt)

noncomputable def pointBranch (A : Set ℝ) (h : Scheme A P) (x : A) :
    {M : Set (TreeNode P) // MaxChain M} :=
  ⟨{t | x.val∈t.cell},point_maximal A h x⟩

theorem pointBranch_bijective (A : Set ℝ) (hne : A.Nonempty) (h : Scheme A P) :
    Function.Bijective (pointBranch A h) := by
  constructor
  · intro x y he
    apply Subtype.ext
    by_contra hn
    obtain ⟨t,ht,hu⟩ := point_separated A h x y hn
    exact hu (show t∈(pointBranch A h y).val from
      congrArg Subtype.val he ▸ (show t∈(pointBranch A h x).val from ht))
  · intro M
    obtain ⟨x,hx,he⟩ := maximal_realized A hne h M.val M.property
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    ext t
    exact he t

theorem first_difference_siblings (A : Set ℝ) (h : Scheme A P) (x y : A)
    (n : ℕ) (hne : atPoint A h x n ≠ atPoint A h y n)
    (he : ∀ k<n, atPoint A h x k=atPoint A h y k) :
    Sibling (atPoint A h x n) (atPoint A h y n) := by
  refine ⟨hne,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have hl : t.level < n := strict_level A h ht
    have hx : x.val∈t.cell := ht.le.2 (atPoint_mem A h x n)
    have et := atPoint_eq A h x t hx
    have et' : t=atPoint A h y t.level := et.symm.trans (he _ hl)
    apply lt_of_le_of_ne
    · rw [et']
      exact atPoint_mono A h y hl.le
    · intro hh
      have hl' := congrArg level hh
      change t.level=n at hl'
      omega
  · intro ht
    have hl : t.level < n := strict_level A h ht
    have hy : y.val∈t.cell := ht.le.2 (atPoint_mem A h y n)
    have et := atPoint_eq A h y t hy
    have et' : t=atPoint A h x t.level := et.symm.trans (he _ hl).symm
    apply lt_of_le_of_ne
    · rw [et']
      exact atPoint_mono A h x hl.le
    · intro hh
      have hl' := congrArg level hh
      change t.level=n at hl'
      omega

theorem pointBranch_order (A : Set ℝ) (h : Scheme A P) (x y : A) :
    x.val<y.val ↔ BranchLex Left (pointBranch A h x).val (pointBranch A h y).val := by
  constructor
  · intro hxy
    obtain ⟨n,he,hl⟩ := (point_order_iff A h x y).mp hxy
    have hne : atPoint A h x n ≠ atPoint A h y n := by
      intro h'
      have hy : y.val∈(atPoint A h x n).cell := h'.symm ▸ atPoint_mem A h y n
      exact (lt_irrefl y.val) (hl y.val hy y.val (atPoint_mem A h y n))
    exact ⟨atPoint A h x n,atPoint_mem A h x n,atPoint A h y n,atPoint_mem A h y n,
      first_difference_siblings A h x y n hne he,hl⟩
  · rintro ⟨t,ht,u,hu,_,hle⟩
    exact hle x.val ht y.val hu

theorem scheme_ordered_representation (A : Set ℝ) (hne : A.Nonempty) (h : Scheme A P) :
    OrderedRepresentation A (TreeNode P) Left := by
  classical
  refine ⟨⟨?_,treeLike A h,left_asymm A h,siblings_left_total A h,left_trans A h⟩,?_⟩
  · exact (InvImage.wf level Nat.lt_wfRel.wf).mono (fun _ _ ht => strict_level A h ht)
  · exact ⟨Equiv.ofBijective (pointBranch A h) (pointBranch_bijective A hne h),
      pointBranch_order A h⟩
end TreeNode

/-- Integrated original P29 statement, with a genuine well-founded
ordered tree and lexicographic order on the maximal branches. -/
theorem P29_ordered_tree_iff (A : Set ℝ) (hne : A.Nonempty) :
    (∃ (I : Type) (_ : PartialOrder I) (_ : Countable I) (L : I → I → Prop),
      OrderedRepresentation A I L) ↔ ∃ D⊆A, D.Countable ∧ IsGδ (A \ D) := by
  constructor
  · rintro ⟨I,hI,hIc,L,hT,f,hf⟩
    letI := hI
    letI := hIc
    exact P29_ordered_tree_necessity A hT.tree L hT.asymm f (fun x y => (hf x y).mp)
  · rintro ⟨D,_,hDc,hG⟩
    obtain ⟨P,hP⟩ := countable_repair_scheme hne hDc hG
    exact ⟨TreeNode P,inferInstance,TreeNode.countable_nodes A hP,
      TreeNode.Left,TreeNode.scheme_ordered_representation A hne hP⟩

theorem P28_uncountable_case (A : Set ℝ) (hA : ¬ A.Countable)
    (hG : ∃ D⊆A, D.Countable ∧ IsGδ (A \ D)) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ ¬ ∃ f : A → I, Function.Injective f := by
  have hne : A.Nonempty := by
    by_contra hn
    exact hA (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  obtain ⟨I,hI,hIc,L,hrep⟩ := (P29_ordered_tree_iff A hne).mpr hG
  letI := hIc
  refine ⟨I,hI,L,hrep,?_⟩
  rintro ⟨f,hf⟩
  exact hA (letI : Countable A := hf.countable; Set.to_countable A)

#print axioms TreeNode.scheme_ordered_representation
#print axioms P29_ordered_tree_iff
#print axioms P28_uncountable_case
end BranchCategory


namespace BranchCategory
open Set
set_option autoImplicit false
set_option warningAsError true

/-- Every sibling set fails to contain an ordered copy of A.
This is precisely the non-degeneracy requirement of P28. -/
def NoSiblingCopy (A : Set ℝ) {I : Type} [PartialOrder I] (L : I → I → Prop) : Prop :=
  ¬ ∃ f : A → I, Function.Injective f ∧
    (∀ x y, x≠y → Sibling (f x) (f y)) ∧
    ∀ x y, x.val<y.val ↔ L (f x) (f y)

namespace ConvexQuotient
variable {A : Set ℝ} {J : Type} [LinearOrder J]

/-- A tree of height two: the roots are quotient classes, leaves
are the points of A. Keeping the quotient map in the type
makes the tree order canonical. -/
def Node (_q : A → J) := Sum J A

def root (q : A → J) (j : J) : Node q := Sum.inl j
def leaf (q : A → J) (x : A) : Node q := Sum.inr x

def Below (q : A → J) : Node q → Node q → Prop
  | Sum.inl i, Sum.inl j => i=j
  | Sum.inl i, Sum.inr x => i=q x
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr x, Sum.inr y => x=y

instance (q : A → J) : PartialOrder (Node q) where
  le := Below q
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      simp_all [Below]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [Below]

def rank {q : A → J} : Node q → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

omit [LinearOrder J] in
theorem strict_rank {q : A → J} {a b : Node q} (h : a<b) : rank a<rank b := by
  have hle := h.le
  have hn := h.ne
  cases a <;> cases b <;> simp_all [rank,LE.le,Below]

omit [LinearOrder J] in
theorem treeLike (q : A → J) : TreeLike (Node q) := by
  intro t a b ha hb
  cases t <;> cases a <;> cases b <;>
    simp_all [Compatible,LE.le,Below]

def PairBranch (q : A → J) (x : A) : Set (Node q) :=
  {root q (q x),leaf q x}

theorem pair_maximal (q : A → J) (x : A) : MaxChain (PairBranch q x) := by
  constructor
  · intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      subst a <;> subst b <;> simp [Compatible,root,leaf,LE.le,Below]
  · intro t
    cases t with
    | inl j =>
      by_cases he : j=q x
      · exact Or.inl (Or.inl (congrArg (root q) he))
      · exact Or.inr ⟨leaf q x,Or.inr rfl,by
          simp [Compatible,root,leaf,LE.le,Below,he]⟩
    | inr y =>
      by_cases he : y=x
      · exact Or.inl (Or.inr (congrArg (leaf q) he))
      · exact Or.inr ⟨leaf q x,Or.inr rfl,by
          simp [Compatible,root,leaf,LE.le,Below,he,Ne.symm he]⟩

omit [LinearOrder J] in
theorem realized (q : A → J) (hne : A.Nonempty) (hs : Function.Surjective q)
    (M : Set (Node q)) (hM : MaxChain M) : ∃ x : A, PairBranch q x=M := by
  classical
  have add (t : Node q) (h : ∀ u∈M, Compatible t u) : t∈M := by
    rcases hM.2 t with ht | ⟨u,hu,hn⟩
    · exact ht
    · exact False.elim (hn (h u hu))
  have hleaf : ∃ x : A, leaf q x∈M := by
    by_cases he : M.Nonempty
    · obtain ⟨t,ht⟩ := he
      cases t with
      | inr x => exact ⟨x,ht⟩
      | inl j =>
        obtain ⟨x,hx⟩ := hs j
        by_cases h : ∃ y : A, leaf q y∈M
        · exact h
        · refine ⟨x,add _ (fun u hu => ?_)⟩
          cases u with
          | inr y => exact False.elim (h ⟨y,hu⟩)
          | inl k =>
            have hc := hM.1 (root q j) ht (root q k) hu
            have hjk : j=k := by
              rcases hc with h1 | h1
              · exact h1
              · exact h1.symm
            exact Or.inr (hjk.symm.trans hx.symm)
    · obtain ⟨x,hx⟩ := hne
      exact ⟨⟨x,hx⟩,add _ (fun u hu => False.elim (he ⟨u,hu⟩))⟩
  obtain ⟨x,hx⟩ := hleaf
  refine ⟨x,Set.Subset.antisymm ?_ ?_⟩
  · intro t ht
    rcases ht with he | he
    · rw [he]
      exact maximal_downward (treeLike q) hM hx (show root q (q x) ≤ leaf q x from rfl)
    · exact he.symm ▸ hx
  · intro t ht
    have hc := hM.1 t ht (leaf q x) hx
    cases t with
    | inl j =>
      rcases hc with hc | hc
      · exact Or.inl (congrArg (root q) (show j=q x from hc))
      · exact False.elim hc
    | inr y =>
      rcases hc with hc | hc
      · exact Or.inr (congrArg (leaf q) (show y=x from hc))
      · exact Or.inr (congrArg (leaf q) (show x=y from hc).symm)

def Left (q : A → J) : Node q → Node q → Prop
  | Sum.inl i, Sum.inl j => i<j
  | Sum.inr x, Sum.inr y => x.val<y.val
  | _, _ => False

omit [LinearOrder J] in
theorem root_sibling (q : A → J) {i j : J} (hne : i≠j) :
    Sibling (root q i) (root q j) := by
  refine ⟨fun h => hne (Sum.inl.inj h),fun t => ?_⟩
  constructor <;> intro ht
  · have hr := strict_rank ht
    exact False.elim (Nat.not_lt_zero _ hr)
  · have hr := strict_rank ht
    exact False.elim (Nat.not_lt_zero _ hr)

omit [LinearOrder J] in
theorem leaf_sibling (q : A → J) {x y : A} (hne : x≠y) (he : q x=q y) :
    Sibling (leaf q x) (leaf q y) := by
  refine ⟨fun h => hne (Sum.inr.inj h),fun t => ?_⟩
  cases t with
  | inl j =>
    constructor <;> intro ht
    · exact lt_of_le_of_ne ((show j=q x from ht.le).trans he) (by simp [root,leaf])
    · exact lt_of_le_of_ne ((show j=q y from ht.le).trans he.symm) (by simp [root,leaf])
  | inr z =>
    constructor <;> intro ht
    · have hr := strict_rank ht
      exact False.elim (Nat.lt_irrefl _ hr)
    · have hr := strict_rank ht
      exact False.elim (Nat.lt_irrefl _ hr)

omit [LinearOrder J] in
theorem root_leaf_not_sibling (q : A → J) (j : J) (x : A) :
    ¬ Sibling (root q j) (leaf q x) := by
  intro h
  have ht : root q (q x) < leaf q x := lt_of_le_of_ne rfl (by simp [root,leaf])
  exact Nat.not_lt_zero _ (strict_rank ((h.2 _).mpr ht))

omit [LinearOrder J] in
theorem sibling_leaf_fiber (q : A → J) {x y : A} (h : Sibling (leaf q x) (leaf q y)) :
    q x=q y := by
  have ht : root q (q x) < leaf q x := lt_of_le_of_ne rfl (by simp [root,leaf])
  exact ((h.2 _).mp ht).le

noncomputable def equivBranches (q : A → J) (hne : A.Nonempty) (hs : Function.Surjective q) :
    A ≃ {M : Set (Node q) // MaxChain M} :=
  Equiv.ofBijective (fun x => ⟨PairBranch q x,pair_maximal q x⟩) (by
    constructor
    · intro x y he
      have he' : PairBranch q x=PairBranch q y := congrArg Subtype.val he
      have hm : leaf q x∈PairBranch q y := he' ▸ (show leaf q x∈PairBranch q x from Or.inr rfl)
      rcases hm with h | h
      · exact False.elim (Sum.inr_ne_inl h)
      · exact Sum.inr.inj h
    · intro M
      obtain ⟨x,hx⟩ := realized q hne hs M.val M.property
      exact ⟨x,Subtype.ext hx⟩)

theorem order_iff (q : A → J) (hm : Monotone q) (x y : A) :
    x.val<y.val ↔ BranchLex (Left q) (PairBranch q x) (PairBranch q y) := by
  constructor
  · intro hxy
    have hq := hm hxy.le
    rcases lt_or_eq_of_le hq with hlt | he
    · exact ⟨root q (q x),Or.inl rfl,root q (q y),Or.inl rfl,
        root_sibling q hlt.ne,hlt⟩
    · exact ⟨leaf q x,Or.inr rfl,leaf q y,Or.inr rfl,
        leaf_sibling q (fun h => hxy.ne (congrArg Subtype.val h)) he,hxy⟩
  · rintro ⟨s,hs,t,ht,_,hl⟩
    rcases hs with he | he <;> rcases ht with he' | he' <;> subst s <;> subst t
    · exact lt_of_not_ge (fun hn => (not_lt_of_ge (hm hn)) hl)
    · exact False.elim hl
    · exact False.elim hl
    · exact hl

theorem ordered_representation (q : A → J) (hne : A.Nonempty)
    (hs : Function.Surjective q) (hm : Monotone q) :
    OrderedRepresentation A (Node q) (Left q) := by
  refine ⟨⟨?_,treeLike q,?_,?_,?_⟩,equivBranches q hne hs,order_iff q hm⟩
  · exact (InvImage.wf rank Nat.lt_wfRel.wf).mono (fun _ _ h => strict_rank h)
  · intro a b h
    cases a <;> cases b <;> simp_all [Left] <;> exact le_of_lt h
  · intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hn : i≠j := fun he => h.1 (congrArg (root q) he)
        exact lt_or_gt_of_ne hn
      | inr y => exact False.elim (root_leaf_not_sibling q i y h)
    | inr x =>
      cases b with
      | inl j =>
        exact False.elim (root_leaf_not_sibling q j x ⟨h.1.symm,fun t => (h.2 t).symm⟩)
      | inr y =>
        exact lt_or_gt_of_ne (fun he => h.1 (congrArg (leaf q) (Subtype.ext he)))
  · intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp_all [Left] <;> exact lt_trans h1 h2

/-- A quotient whose index order and every individual fiber
are too small in order type to contain A solves P28, even when
the index or the fibers are uncountable. -/
theorem no_copy (q : A → J) (hne : A.Nonempty)
    (hJ : ¬ ∃ f : A → J, Function.Injective f ∧ ∀ x y, x.val<y.val ↔ f x<f y)
    (hF : ∀ j : J, ¬ ∃ f : A → A, Function.Injective f ∧
      (∀ x, q (f x)=j) ∧ ∀ x y, x.val<y.val ↔ (f x).val<(f y).val) :
    NoSiblingCopy A (Left q) := by
  classical
  rintro ⟨f,hf,hs,ho⟩
  obtain ⟨a,ha⟩ := hne
  let x₀ : A := ⟨a,ha⟩
  cases he : f x₀ with
  | inl j =>
    have hw (x : A) : ∃ k : J, f x=root q k := by
      by_cases hx : x=x₀
      · exact ⟨j,hx ▸ he⟩
      · have h := hs x x₀ hx
        rw [he] at h
        cases hx' : f x with
        | inl k => exact ⟨k,rfl⟩
        | inr y =>
          rw [hx'] at h
          exact False.elim (root_leaf_not_sibling q j y ⟨h.1.symm,fun t => (h.2 t).symm⟩)
    choose g hg using hw
    apply hJ
    refine ⟨g,fun x y h => hf ((hg x).trans ((congrArg (root q) h).trans (hg y).symm)),?_⟩
    intro x y
    simpa only [hg x,hg y,Left,root] using ho x y
  | inr z =>
    have hw (x : A) : ∃ y : A, f x=leaf q y ∧ q y=q z := by
      by_cases hx : x=x₀
      · exact ⟨z,hx ▸ he,rfl⟩
      · have h := hs x x₀ hx
        rw [he] at h
        cases hx' : f x with
        | inl j =>
          rw [hx'] at h
          exact False.elim (root_leaf_not_sibling q j z h)
        | inr y =>
          rw [hx'] at h
          exact ⟨y,rfl,sibling_leaf_fiber q h⟩
    choose g hg hq using hw
    apply hF (q z)
    refine ⟨g,fun x y h => hf ((hg x).trans ((congrArg (leaf q) h).trans (hg y).symm)),hq,?_⟩
    intro x y
    simpa only [hg x,hg y,Left,leaf] using ho x y

theorem P28_convex_quotient (q : A → J) (hne : A.Nonempty)
    (hs : Function.Surjective q) (hm : Monotone q)
    (hJ : ¬ ∃ f : A → J, Function.Injective f ∧ ∀ x y, x.val<y.val ↔ f x<f y)
    (hF : ∀ j : J, ¬ ∃ f : A → A, Function.Injective f ∧
      (∀ x, q (f x)=j) ∧ ∀ x y, x.val<y.val ↔ (f x).val<(f y).val) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L :=
  ⟨Node q,inferInstance,Left q,ordered_representation q hne hs hm,no_copy q hne hJ hF⟩

#print axioms ordered_representation
#print axioms no_copy
#print axioms P28_convex_quotient
end ConvexQuotient
end BranchCategory


namespace BranchCategory
open Set
set_option autoImplicit false
set_option warningAsError true

/-- The countable-tree case of P28 meets the actual node restriction,
not merely a carrier-cardinality surrogate. -/
theorem P28_of_P29 (A : Set ℝ) (hA : ¬ A.Countable)
    (hG : ∃ D⊆A, D.Countable ∧ IsGδ (A \ D)) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  obtain ⟨I,hI,L,hrep,hn⟩ := P28_uncountable_case A hA hG
  letI := hI
  exact ⟨I,hI,L,hrep,fun ⟨f,hf,_,_⟩ => hn ⟨f,hf⟩⟩

namespace ConvexQuotient
variable {A : Set ℝ} {J : Type} [LinearOrder J]

def EmbedsIndex (A : Set ℝ) (J : Type) [LinearOrder J] : Prop :=
  ∃ f : A → J, Function.Injective f ∧ ∀ x y, x.val<y.val ↔ f x<f y

def EmbedsFiber (q : A → J) (j : J) : Prop :=
  ∃ f : A → A, Function.Injective f ∧
    (∀ x, q (f x)=j) ∧ ∀ x y, x.val<y.val ↔ (f x).val<(f y).val

/-- Exact criterion for the two-level convex quotient representation:
its node restriction is equivalent to failure of copies in the
quotient and every fiber. -/
theorem no_copy_iff (q : A → J) (hne : A.Nonempty) :
    NoSiblingCopy A (Left q) ↔ ¬ EmbedsIndex A J ∧ ∀ j, ¬ EmbedsFiber q j := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro ⟨f,hf,ho⟩
      apply h
      refine ⟨fun x => root q (f x),?_,?_,?_⟩
      · intro x y he
        exact hf (Sum.inl.inj he)
      · intro x y hn
        exact root_sibling q (fun he => hn (hf he))
      · exact ho
    · intro j
      rintro ⟨f,hf,hq,ho⟩
      apply h
      refine ⟨fun x => leaf q (f x),?_,?_,?_⟩
      · intro x y he
        exact hf (Sum.inr.inj he)
      · intro x y hn
        exact leaf_sibling q (fun he => hn (hf he)) ((hq x).trans (hq y).symm)
      · exact ho
  · rintro ⟨hJ,hF⟩
    exact no_copy q hne hJ hF

/-- Cardinal version: a partition into fewer points than A in
the quotient and in every fiber is sufficient for P28. The
order-copy version is strictly more flexible. -/
theorem P28_quotient_injection_obstruction (q : A → J) (hne : A.Nonempty)
    (hs : Function.Surjective q) (hm : Monotone q)
    (hJ : ¬ ∃ f : A → J, Function.Injective f)
    (hF : ∀ j : J, ¬ ∃ f : A → {x : A // q x=j}, Function.Injective f) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  apply P28_convex_quotient q hne hs hm
  · rintro ⟨f,hf,_⟩
    exact hJ ⟨f,hf⟩
  · intro j
    rintro ⟨f,hf,hq,_⟩
    exact hF j ⟨fun x => ⟨f x,hq x⟩,fun x y he => hf (congrArg Subtype.val he)⟩

end ConvexQuotient
#print axioms P28_of_P29
#print axioms ConvexQuotient.no_copy_iff
#print axioms ConvexQuotient.P28_quotient_injection_obstruction
end BranchCategory


namespace BranchCategory.Graft
open Set
set_option autoImplicit false
set_option warningAsError true

variable {J : Type} {K : J → Type} [∀ j, PartialOrder (K j)]

/-- Attach an independent local tree below each new root. -/
inductive Node (K : J → Type)
  | root (j : J)
  | inner (j : J) (t : K j)

def Below : Node K → Node K → Prop
  | .root j, .root k => j=k
  | .root j, .inner k _ => j=k
  | .inner _ _, .root _ => False
  | .inner j t, .inner k u => ∃ e : j=k, (e ▸ t) ≤ u

instance : PartialOrder (Node K) where
  le := Below
  le_refl a := by cases a with
    | root j => rfl
    | inner j t => exact ⟨rfl,le_rfl⟩
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> try contradiction
    all_goals first
      | exact hab.trans hbc
      | obtain ⟨rfl,_⟩ := hbc; exact hab
      | obtain ⟨rfl,h⟩ := hab; obtain ⟨rfl,k⟩ := hbc; exact ⟨rfl,h.trans k⟩
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> try contradiction
    · exact congrArg Node.root hab
    · obtain ⟨rfl,h⟩ := hab
      obtain ⟨e,k⟩ := hba
      have he : e=rfl := Subsingleton.elim _ _
      rw [he] at k
      exact congrArg (Node.inner _) (le_antisymm h k)

theorem inner_le {j : J} {t u : K j} :
    Node.inner j t ≤ Node.inner j u ↔ t≤u := by
  constructor
  · rintro ⟨e,h⟩
    have he : e=rfl := Subsingleton.elim _ _
    rw [he] at h
    exact h
  · intro h
    exact ⟨rfl,h⟩

theorem inner_lt {j : J} {t u : K j} :
    Node.inner j t < Node.inner j u ↔ t<u := by
  rw [lt_iff_le_not_le,lt_iff_le_not_le,inner_le,inner_le]

theorem root_lt_inner (j : J) (t : K j) :
    Node.root j < Node.inner j t :=
  lt_of_le_of_ne rfl (by intro h; cases h)

theorem no_below_root {a : Node K} {j : J} : ¬ a<Node.root j := by
  intro h
  cases a with
  | root k => exact h.ne (congrArg Node.root h.le)
  | inner k t => exact h.le

theorem treeLike (hT : ∀ j, TreeLike (K j)) : TreeLike (Node K) := by
  intro t a b ha hb
  cases t with
  | root j =>
    cases a with
    | root k =>
      cases b with
      | root m => exact Or.inl (show k=m from (show k=j from ha).trans (show m=j from hb).symm)
      | inner m u => exact False.elim hb
    | inner k s => exact False.elim ha
  | inner j t =>
    cases a with
    | root k =>
      cases b with
      | root m => exact Or.inl (show k=m from (show k=j from ha).trans (show m=j from hb).symm)
      | inner m u =>
        obtain ⟨rfl,_⟩ := hb
        exact Or.inl ha
    | inner k s =>
      obtain ⟨e,ha'⟩ := ha
      subst k
      cases b with
      | root m => exact Or.inr hb
      | inner m u =>
        obtain ⟨e,hb'⟩ := hb
        subst m
        rcases hT j t s u ha' hb' with h | h
        · exact Or.inl (inner_le.mpr h)
        · exact Or.inr (inner_le.mpr h)

theorem wellFounded (hw : ∀ j, WellFounded ((· < ·) : K j → K j → Prop)) :
    WellFounded ((· < ·) : Node K → Node K → Prop) := by
  have hroot (j : J) : Acc ((· < ·) : Node K → Node K → Prop) (Node.root j) :=
    Acc.intro _ (fun _ h => False.elim (no_below_root h))
  refine ⟨?_⟩
  intro a
  cases a with
  | root j => exact hroot j
  | inner j t =>
    induction t using (hw j).induction with
    | h t ih =>
      refine Acc.intro _ (fun b hb => ?_)
      cases b with
      | root k => exact hroot k
      | inner k u =>
        obtain ⟨e,_⟩ := hb.le
        subst k
        exact ih u (inner_lt.mp hb)

/-- Siblings at the new root level, or inside exactly one local tree. -/
theorem root_sibling {j k : J} (hne : j≠k) :
    Sibling (Node.root j : Node K) (Node.root k) :=
  ⟨fun h => hne (Node.root.inj h),fun _ => ⟨fun h => False.elim (no_below_root h),
    fun h => False.elim (no_below_root h)⟩⟩

theorem root_inner_not_sibling (j k : J) (t : K k) :
    ¬ Sibling (Node.root j) (Node.inner k t) := by
  intro h
  exact no_below_root ((h.2 (Node.root k)).mpr (root_lt_inner k t))

theorem inner_sibling_same {j k : J} {t : K j} {u : K k}
    (h : Sibling (Node.inner j t) (Node.inner k u)) : j=k :=
  ((h.2 (Node.root j)).mp (root_lt_inner j t)).le

theorem inner_sibling_iff {j : J} {t u : K j} :
    Sibling (Node.inner j t) (Node.inner j u) ↔ Sibling t u := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (congrArg (Node.inner j) he),fun v =>
      ⟨fun hv => inner_lt.mp ((h.2 _).mp (inner_lt.mpr hv)),
       fun hv => inner_lt.mp ((h.2 _).mpr (inner_lt.mpr hv))⟩⟩
  · intro h
    refine ⟨fun he => h.1 (by cases he; rfl),fun v => ?_⟩
    cases v with
    | root k =>
      constructor <;> intro hv
      · exact lt_of_le_of_ne (show k=j from hv.le) (by intro he; cases he)
      · exact lt_of_le_of_ne (show k=j from hv.le) (by intro he; cases he)
    | inner k s =>
      constructor <;> intro hv
      · obtain ⟨e,_⟩ := hv.le
        subst k
        exact inner_lt.mpr ((h.2 s).mp (inner_lt.mp hv))
      · obtain ⟨e,_⟩ := hv.le
        subst k
        exact inner_lt.mpr ((h.2 s).mpr (inner_lt.mp hv))

def Lex [LinearOrder J] (L : ∀ j, K j → K j → Prop) :
    Node K → Node K → Prop
  | .root j, .root k => j<k
  | .inner j t, .inner k u => ∃ e : j=k, L k (e ▸ t) u
  | _,_ => False

omit [∀ j, PartialOrder (K j)] in
theorem inner_lex [LinearOrder J] (L : ∀ j, K j → K j → Prop)
    {j : J} {t u : K j} : Lex L (Node.inner j t) (Node.inner j u) ↔ L j t u := by
  constructor
  · rintro ⟨e,h⟩
    have he : e=rfl := Subsingleton.elim _ _
    rw [he] at h
    exact h
  · intro h
    exact ⟨rfl,h⟩

theorem orderedTree [LinearOrder J] (L : ∀ j, K j → K j → Prop)
    (hT : ∀ j, OrderedTree (K j) (L j)) : OrderedTree (Node K) (Lex L) := by
  refine ⟨wellFounded (fun j => (hT j).wf),treeLike (fun j => (hT j).tree),?_,?_,?_⟩
  · intro a b hab hba
    cases a <;> cases b <;> try contradiction
    · exact lt_asymm hab hba
    · obtain ⟨rfl,h⟩ := hab
      exact (hT _).asymm _ _ h (inner_lex L |>.mp hba)
  · intro a b hs
    cases a with
    | root j =>
      cases b with
      | root k => exact lt_or_gt_of_ne (fun he => hs.1 (congrArg Node.root he))
      | inner k t => exact False.elim (root_inner_not_sibling j k t hs)
    | inner j t =>
      cases b with
      | root k =>
        exact False.elim (root_inner_not_sibling k j t ⟨hs.1.symm,fun v => (hs.2 v).symm⟩)
      | inner k u =>
        have e := inner_sibling_same hs
        subst k
        rcases (hT j).sibling_total t u (inner_sibling_iff.mp hs) with h | h
        · exact Or.inl (inner_lex L |>.mpr h)
        · exact Or.inr (inner_lex L |>.mpr h)
  · intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> try contradiction
    · exact lt_trans hab hbc
    · obtain ⟨rfl,h⟩ := hab
      obtain ⟨rfl,k⟩ := hbc
      exact ⟨rfl,(hT _).trans _ _ _ h k⟩

def Join (j : J) (M : Set (K j)) : Set (Node K) :=
  insert (Node.root j) (Node.inner j '' M)

omit [∀ j, PartialOrder (K j)] in
theorem inner_mem_join {j : J} {M : Set (K j)} {t : K j} :
    Node.inner j t∈Join j M ↔ t∈M := by
  constructor
  · rintro (he | ⟨u,hu,he⟩)
    · cases he
    · have h : u=t := by cases he; rfl
      exact h ▸ hu
  · intro ht
    exact Or.inr ⟨t,ht,rfl⟩

theorem join_maximal (j : J) (M : Set (K j)) (hM : MaxChain M) :
    MaxChain (Join j M) := by
  constructor
  · intro a ha b hb
    rcases ha with rfl | ⟨s,hs,rfl⟩ <;> rcases hb with rfl | ⟨t,ht,rfl⟩
    · exact Or.inl le_rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hM.1 s hs t ht with h | h
      · exact Or.inl (inner_le.mpr h)
      · exact Or.inr (inner_le.mpr h)
  · intro a
    cases a with
    | root k =>
      by_cases he : k=j
      · exact Or.inl (Or.inl (congrArg Node.root he))
      · refine Or.inr ⟨Node.root j,Or.inl rfl,?_⟩
        rintro (h | h)
        · exact he h
        · exact he h.symm
    | inner k t =>
      by_cases he : k=j
      · subst k
        rcases hM.2 t with h | ⟨u,hu,hn⟩
        · exact Or.inl (inner_mem_join.mpr h)
        · refine Or.inr ⟨Node.inner j u,inner_mem_join.mpr hu,?_⟩
          rintro (h | h)
          · exact hn (Or.inl (inner_le.mp h))
          · exact hn (Or.inr (inner_le.mp h))
      · refine Or.inr ⟨Node.root j,Or.inl rfl,?_⟩
        rintro (h | h)
        · exact h
        · exact he h.symm

theorem maximal_join [Nonempty J] (M : Set (Node K)) (hM : MaxChain M) :
    ∃ j : J, ∃ B : Set (K j), MaxChain B ∧ M=Join j B := by
  classical
  have add (a : Node K) (ha : ∀ b∈M, Compatible a b) : a∈M := by
    rcases hM.2 a with h | ⟨b,hb,hn⟩
    · exact h
    · exact False.elim (hn (ha b hb))
  have hroot : ∃ j : J, Node.root j∈M := by
    by_cases h : M.Nonempty
    · obtain ⟨a,ha⟩ := h
      cases a with
      | root j => exact ⟨j,ha⟩
      | inner j t =>
        refine ⟨j,add _ (fun b hb => ?_)⟩
        rcases hM.1 (Node.inner j t) ha b hb with h | h
        · exact Or.inl ((root_lt_inner j t).le.trans h)
        · cases b with
          | root k => exact Or.inl (show j=k from (show k=j from h).symm)
          | inner k u =>
            obtain ⟨rfl,_⟩ := h
            exact Or.inl rfl
    · exact ⟨Classical.choice ‹Nonempty J›,add _ (fun b hb => False.elim (h ⟨b,hb⟩))⟩
  obtain ⟨j,hj⟩ := hroot
  let B : Set (K j) := {t | Node.inner j t∈M}
  have transport (k : J) (t : K k) (e : j=k) (ht : Node.inner k t∈M) :
      Node.inner k t∈Join j B := by
    cases e
    exact inner_mem_join.mpr ht
  have he : M=Join j B := by
    ext a
    constructor
    · intro ha
      have hc := hM.1 a ha (Node.root j) hj
      cases a with
      | root k =>
        rcases hc with h | h
        · exact Or.inl (congrArg Node.root (show k=j from h))
        · exact Or.inl (congrArg Node.root (show j=k from h).symm)
      | inner k t =>
        rcases hc with h | h
        · exact False.elim h
        · exact transport k t h ha
    · intro ha
      rcases ha with he' | ⟨t,ht,he'⟩
      · exact he'.symm ▸ hj
      · exact he' ▸ (show Node.inner j t∈M from ht)
  refine ⟨j,B,⟨?_,?_⟩,he⟩
  · intro s hs t ht
    rcases hM.1 (Node.inner j s) hs (Node.inner j t) ht with h | h
    · exact Or.inl (inner_le.mp h)
    · exact Or.inr (inner_le.mp h)
  · intro t
    rcases hM.2 (Node.inner j t) with h | ⟨a,ha,hn⟩
    · exact Or.inl h
    · rw [he] at ha
      rcases ha with he' | ⟨s,hs,he'⟩
      · rw [he'] at hn
        exact False.elim (hn (Or.inr rfl))
      · rw [← he'] at hn
        refine Or.inr ⟨s,hs,?_⟩
        rintro (h | h)
        · exact hn (Or.inl (inner_le.mpr h))
        · exact hn (Or.inr (inner_le.mpr h))

#print axioms orderedTree
#print axioms join_maximal
#print axioms maximal_join
end BranchCategory.Graft


namespace BranchCategory.Graft
open Set
set_option autoImplicit false
set_option warningAsError true
variable {J : Type} {K : J → Type} [∀ j, PartialOrder (K j)]

omit [∀ j, PartialOrder (K j)] in
theorem root_mem_join {j k : J} {M : Set (K k)} :
    Node.root j∈Join k M ↔ j=k := by
  constructor
  · rintro (he | ⟨t,ht,he⟩)
    · exact Node.root.inj he
    · cases he
  · intro he
    exact Or.inl (congrArg Node.root he)

noncomputable def joinEquiv [Nonempty J] :
    (Σ j : J, {M : Set (K j) // MaxChain M}) ≃ {M : Set (Node K) // MaxChain M} :=
  Equiv.ofBijective (fun p => ⟨Join p.1 p.2.val,join_maximal p.1 _ p.2.property⟩) (by
    constructor
    · intro p q he
      rcases p with ⟨j,B⟩
      rcases q with ⟨k,C⟩
      have he' : Join j B.val=Join k C.val := congrArg Subtype.val he
      have hjk : j=k := root_mem_join.mp (he' ▸ (show Node.root j∈Join j B.val from Or.inl rfl))
      subst k
      have hBC : B=C := Subtype.ext (by
        ext t
        rw [← inner_mem_join,he',inner_mem_join])
      subst C
      rfl
    · intro M
      obtain ⟨j,B,hB,he⟩ := maximal_join M.val M.property
      exact ⟨⟨j,⟨B,hB⟩⟩,Subtype.ext he.symm⟩)

section Ordered
variable [LinearOrder J]

theorem join_lex_distinct (L : ∀ j, K j → K j → Prop)
    {j k : J} (hne : j≠k) (M : Set (K j)) (N : Set (K k)) :
    BranchLex (Lex L) (Join j M) (Join k N) ↔ j<k := by
  constructor
  · rintro ⟨a,ha,b,hb,hs,hl⟩
    rcases ha with rfl | ⟨t,ht,rfl⟩ <;> rcases hb with rfl | ⟨u,hu,rfl⟩
    · exact hl
    · exact False.elim hl
    · exact False.elim hl
    · exact False.elim (hne (inner_sibling_same hs))
  · intro h
    exact ⟨Node.root j,Or.inl rfl,Node.root k,Or.inl rfl,root_sibling hne,h⟩

theorem join_lex_same (L : ∀ j, K j → K j → Prop)
    (j : J) (M N : Set (K j)) :
    BranchLex (Lex L) (Join j M) (Join j N) ↔ BranchLex (L j) M N := by
  constructor
  · rintro ⟨a,ha,b,hb,hs,hl⟩
    rcases ha with rfl | ⟨t,ht,rfl⟩ <;> rcases hb with rfl | ⟨u,hu,rfl⟩
    · exact False.elim (hs.1 rfl)
    · exact False.elim hl
    · exact False.elim hl
    · exact ⟨t,ht,u,hu,inner_sibling_iff.mp hs,(inner_lex L).mp hl⟩
  · rintro ⟨t,ht,u,hu,hs,hl⟩
    exact ⟨Node.inner j t,inner_mem_join.mpr ht,Node.inner j u,inner_mem_join.mpr hu,
      inner_sibling_iff.mpr hs,(inner_lex L).mpr hl⟩

/-- Unlike the two-level quotient theorem, a fiber may contain
the whole original order: only its internal sibling orders matter. -/
theorem no_copy (A : Set ℝ) (hne : A.Nonempty) (L : ∀ j, K j → K j → Prop)
    (hJ : ¬ ConvexQuotient.EmbedsIndex A J)
    (hK : ∀ j, NoSiblingCopy A (L j)) : NoSiblingCopy A (Lex L) := by
  classical
  rintro ⟨f,hf,hs,ho⟩
  obtain ⟨x,hx⟩ := hne
  let a : A := ⟨x,hx⟩
  cases he : f a with
  | root j =>
    have hw (y : A) : ∃ k, f y=Node.root k := by
      by_cases hy : y=a
      · exact ⟨j,hy ▸ he⟩
      · have hh := hs y a hy
        rw [he] at hh
        cases hy' : f y with
        | root k => exact ⟨k,rfl⟩
        | inner k t =>
          rw [hy'] at hh
          exact False.elim (root_inner_not_sibling j k t ⟨hh.1.symm,fun v => (hh.2 v).symm⟩)
    choose g hg using hw
    apply hJ
    refine ⟨g,fun y z h => hf ((hg y).trans ((congrArg Node.root h).trans (hg z).symm)),?_⟩
    intro y z
    rw [ho y z,hg y,hg z]
    rfl
  | inner j t =>
    have hw (y : A) : ∃ u : K j, f y=Node.inner j u := by
      by_cases hy : y=a
      · exact ⟨t,hy ▸ he⟩
      · have hh := hs y a hy
        rw [he] at hh
        cases hy' : f y with
        | root k =>
          rw [hy'] at hh
          exact False.elim (root_inner_not_sibling k j t hh)
        | inner k u =>
          rw [hy'] at hh
          have hkj := inner_sibling_same hh
          subst k
          exact ⟨u,rfl⟩
    choose g hg using hw
    apply hK j
    refine ⟨g,fun y z h => hf ((hg y).trans ((congrArg (Node.inner j) h).trans (hg z).symm)),?_,?_⟩
    · intro y z hn
      have hh := hs y z hn
      rw [hg y,hg z] at hh
      exact inner_sibling_iff.mp hh
    · intro y z
      rw [ho y z,hg y,hg z,inner_lex]

def Fiber {A : Set ℝ} (q : A → J) (j : J) := {x : A // q x=j}

noncomputable def fiberEquiv {A : Set ℝ} (q : A → J)
    (f : ∀ j, Fiber q j ≃ {M : Set (K j) // MaxChain M}) :
    A ≃ Σ j : J, {M : Set (K j) // MaxChain M} where
  toFun x := ⟨q x,f (q x) ⟨x,rfl⟩⟩
  invFun p := ((f p.1).symm p.2).val
  left_inv x := by simp
  right_inv p := by
    obtain ⟨j,M⟩ := p
    let x := (f j).symm M
    have hj : q x.val=j := x.property
    refine Sigma.ext hj ?_
    have hx : HEq (f (q x.val) ⟨x.val,rfl⟩) (f j x) := by
      obtain ⟨y,hy⟩ := x
      dsimp at hj ⊢
      subst j
      rfl
    exact hx.trans (heq_of_eq ((f j).apply_symm_apply M))

/-- Grafting ordered branch representations across arbitrary convex
quotients preserves the exact order and realizes every maximal branch. -/
theorem representation {A : Set ℝ} (q : A → J) (hne : A.Nonempty)
    (hm : Monotone q) (L : ∀ j, K j → K j → Prop)
    (hT : ∀ j, OrderedTree (K j) (L j))
    (f : ∀ j, Fiber q j ≃ {M : Set (K j) // MaxChain M})
    (hord : ∀ j (x y : Fiber q j), x.val.val<y.val.val ↔
      BranchLex (L j) (f j x).val (f j y).val) :
    OrderedRepresentation A (Node K) (Lex L) := by
  classical
  obtain ⟨a,ha⟩ := hne
  letI : Nonempty J := ⟨q ⟨a,ha⟩⟩
  refine ⟨orderedTree L hT,(fiberEquiv q f).trans joinEquiv,?_⟩
  intro x y
  change x.val<y.val ↔ BranchLex (Lex L)
    (Join (q x) (f (q x) ⟨x,rfl⟩).val) (Join (q y) (f (q y) ⟨y,rfl⟩).val)
  by_cases he : q x=q y
  · have h := hord (q x) ⟨x,rfl⟩ ⟨y,he.symm⟩
    have hJoin : ∀ j k : J, ∀ hj : q y=j, ∀ hk : q y=k,
        Join j (f j ⟨y,hj⟩).val = Join k (f k ⟨y,hk⟩).val := by
      intro j k hj hk
      cases hj
      cases hk
      rfl
    rw [hJoin (q y) (q x) rfl he.symm,join_lex_same]
    exact h
  · rw [join_lex_distinct L he]
    constructor
    · intro hxy
      exact lt_of_le_of_ne (hm hxy.le) he
    · intro hxy
      exact lt_of_not_ge (fun hn => (not_lt_of_ge (hm hn)) hxy)

/-- General P28 composition theorem. Neither the number of fibers
nor their cardinalities need be countable. -/
theorem P28_graft {A : Set ℝ} (q : A → J) (hne : A.Nonempty)
    (hm : Monotone q) (L : ∀ j, K j → K j → Prop)
    (hT : ∀ j, OrderedTree (K j) (L j))
    (f : ∀ j, Fiber q j ≃ {M : Set (K j) // MaxChain M})
    (hord : ∀ j (x y : Fiber q j), x.val.val<y.val.val ↔
      BranchLex (L j) (f j x).val (f j y).val)
    (hJ : ¬ ConvexQuotient.EmbedsIndex A J)
    (hK : ∀ j, NoSiblingCopy A (L j)) :
    ∃ (I : Type) (_ : PartialOrder I) (R : I → I → Prop),
      OrderedRepresentation A I R ∧ NoSiblingCopy A R :=
  ⟨Node K,inferInstance,Lex L,representation q hne hm L hT f hord,no_copy A hne L hJ hK⟩

end Ordered
#print axioms joinEquiv
#print axioms no_copy
#print axioms representation
#print axioms P28_graft
end BranchCategory.Graft


namespace DiagonalRepair
open Set Topology HereditaryCompression
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

/-- Usual small diagonal, expressed for arbitrary uncountable sets.
This is equivalent to the omega-one formulation by taking a subset
of cardinality aleph-one. -/
def SmallDiag (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ P : Set (X×X), (∀ p∈P, p.1≠p.2) → ¬ P.Countable →
    ∃ W : Set (X×X), IsOpen W ∧ (∀ x : X, (x,x)∈W) ∧ ¬ (P \ W).Countable

def ConvexCover (U : Set (Set X)) : Prop :=
  (∀ V∈U, IsOpen V ∧ OrdConnected V) ∧ ∀ x : X, ∃ V∈U, x∈V

def Separated (U : Set (Set X)) (p : X×X) : Prop :=
  ∀ V∈U, ¬ (p.1∈V ∧ p.2∈V)

theorem countable_separation (hGO : ConvexLocal X)
    (hL : LindelofTrace (univ : Set X)) (hS : SmallDiag X)
    (P : Set (X×X)) (hP : ∀ p∈P, p.1≠p.2) (hn : ¬ P.Countable) :
    ∃ U : Set (Set X), ConvexCover U ∧ U.Countable ∧
      ¬ {p∈P | Separated U p}.Countable := by
  classical
  obtain ⟨W,hW,hdiag,hWc⟩ := hS P hP hn
  let V : Set (Set X) := {O | IsOpen O ∧ OrdConnected O ∧ O ×ˢ O⊆W}
  have hcov (x : X) : ∃ O∈V, x∈O := by
    obtain ⟨B,hB,C,hC,hsub⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds (hdiag x))
    obtain ⟨D,hDB,hDo,hxD⟩ := mem_nhds_iff.mp hB
    obtain ⟨E,hEC,hEo,hxE⟩ := mem_nhds_iff.mp hC
    obtain ⟨O,hO,hxO,hsub',hconv⟩ := hGO.2 x (D∩E) (hDo.inter hEo) ⟨hxD,hxE⟩
    refine ⟨O,⟨hO,hconv,?_⟩,hxO⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact hsub ⟨hDB (hsub' ha).1,hEC (hsub' hb).2⟩
  obtain ⟨U,hUV,hUc,hU⟩ := hL V (fun O hO => hO.1) (fun x _ => hcov x)
  refine ⟨U,⟨fun O hO => ⟨(hUV hO).1,(hUV hO).2.1⟩,fun x => hU x (mem_univ x)⟩,hUc,?_⟩
  intro hc
  apply hWc
  apply hc.mono
  rintro p ⟨hp,hpW⟩
  exact ⟨hp,fun O hO h => hpW ((hUV hO).2.2 h)⟩

/-- A family of genuinely disjoint ordered intervals cannot be
uncountable: a convex cover member separates at most one of them
in the same orientation. This also handles adjacent pairs. -/
theorem separated_intervals_countable (hGO : ConvexLocal X)
    (hL : LindelofTrace (univ : Set X)) (hS : SmallDiag X)
    (P : Set (X×X)) (hP : ∀ p∈P, p.1<p.2)
    (hd : ∀ p∈P, ∀ q∈P, p≠q → p.2≤q.1 ∨ q.2≤p.1) :
    P.Countable := by
  classical
  by_contra hn
  obtain ⟨U,hU,hUc,hbad⟩ := countable_separation hGO hL hS P
    (fun p hp => (hP p hp).ne) hn
  let B (V : Set X) := {p∈P | Separated U p ∧ p.1∈V}
  have hB (V : U) : (B V.val).Countable := by
    apply Set.Subsingleton.countable
    intro p hp q hq
    by_contra hne
    rcases hd p hp.1 q hq.1 hne with h | h
    · exact hp.2.1 V.val V.property ⟨hp.2.2,
        (hU.1 V.val V.property).2.out hp.2.2 hq.2.2 ⟨(hP p hp.1).le,h⟩⟩
    · exact hq.2.1 V.val V.property ⟨hq.2.2,
        (hU.1 V.val V.property).2.out hq.2.2 hp.2.2 ⟨(hP q hq.1).le,h⟩⟩
  letI : Countable U := hUc.to_subtype
  apply hbad
  apply (Set.countable_iUnion hB).mono
  rintro p ⟨hp,hsep⟩
  obtain ⟨V,hV,hpV⟩ := hU.2 p.1
  exact mem_iUnion.mpr ⟨⟨V,hV⟩,hp,hsep,hpV⟩

/-- Maximal disjoint *closed* interval carriers give cofinal and
coinitial countable probes for every subset of the order. No
separability, topology on the subset, or transfinite recursion. -/
theorem countable_cut_probes (hGO : ConvexLocal X)
    (hL : LindelofTrace (univ : Set X)) (hS : SmallDiag X)
    (A : Set X) :
    ∃ D E : Set X, D⊆A ∧ E⊆A ∧ D.Countable ∧ E.Countable ∧
      (∀ x∈A, ∃ d∈D, x≤d) ∧ (∀ x∈A, ∃ e∈E, e≤x) := by
  classical
  let S : Set (Set X) := {U | ∃ a∈A, ∃ b∈A, a<b ∧ U=Icc a b}
  obtain ⟨M,hM,hd,hm⟩ := OrderedCategory.maximal_disjoint S (fun U hU => by
    obtain ⟨a,_,b,_,hab,rfl⟩ := hU
    exact ⟨a,le_rfl,hab.le⟩)
  have hw (V : M) : ∃ a∈A, ∃ b∈A, a<b ∧ V.val=Icc a b := hM V.property
  choose a ha b hb hab he using hw
  let P : Set (X×X) := range (fun V : M => (a V,b V))
  have hPc : P.Countable := by
    apply separated_intervals_countable hGO hL hS P
    · rintro p ⟨V,rfl⟩
      exact hab V
    · rintro p ⟨V,rfl⟩ q ⟨W,rfl⟩ hn
      have hne : V≠W := fun h => hn (congrArg (fun V : M => (a V,b V)) h)
      have hdis := hd V.property W.property (fun h => hne (Subtype.ext h))
      rw [he V,he W] at hdis
      by_contra h
      have hv : a V < b W := lt_of_not_ge (fun h' => h (Or.inr h'))
      have hw' : a W < b V := lt_of_not_ge (fun h' => h (Or.inl h'))
      rcases le_total (a V) (a W) with hl | hl
      · exact Set.disjoint_left.mp hdis ⟨hl,hw'.le⟩ ⟨le_rfl,(hab W).le⟩
      · exact Set.disjoint_left.mp hdis ⟨le_rfl,(hab V).le⟩ ⟨hl,hv.le⟩
  letI : Countable P := hPc.to_subtype
  let g : M → P := fun V => ⟨(a V,b V),⟨V,rfl⟩⟩
  have hg : Function.Injective g := by
    intro V W h
    have h' : (a V,b V) = (a W,b W) := congrArg Subtype.val h
    apply Subtype.ext
    have ha' : a V = a W := congrArg Prod.fst h'
    have hb' : b V = b W := congrArg Prod.snd h'
    calc
      V.val = Icc (a V) (b V) := he V
      _ = Icc (a W) (b W) := congrArg₂ Icc ha' hb'
      _ = W.val := (he W).symm
  letI : Countable M := hg.countable
  let D := range b
  let E := range a
  have hDA : D⊆A := by rintro x ⟨V,rfl⟩; exact hb V
  have hEA : E⊆A := by rintro x ⟨V,rfl⟩; exact ha V
  have hright : ∃ R⊆A, R.Countable ∧ ∀ x∈A, ∃ y∈R, x≤y := by
    by_cases hmax : ∃ x∈A, ∀ y∈A, y≤x
    · obtain ⟨x,hx,hmax⟩ := hmax
      exact ⟨{x},singleton_subset_iff.mpr hx,Set.countable_singleton _,fun y hy => ⟨x,rfl,hmax y hy⟩⟩
    · refine ⟨D,hDA,Set.countable_range _,?_⟩
      intro x hx
      apply Classical.byContradiction
      intro h
      have hex : ∃ y∈A, x<y := by
        apply Classical.byContradiction
        intro hn
        exact hmax ⟨x,hx,fun z hz => le_of_not_gt (fun h' => hn ⟨z,hz,h'⟩)⟩
      obtain ⟨y,hy,hxy⟩ := hex
      obtain ⟨V,hV,hnd⟩ := hm (Icc x y) ⟨x,hx,y,hy,hxy,rfl⟩
      let t : M := ⟨V,hV⟩
      have ht : b t<x := lt_of_not_ge (fun h' => h ⟨b t,⟨t,rfl⟩,h'⟩)
      apply hnd
      rw [show V=Icc (a t) (b t) from he t]
      exact Set.disjoint_left.mpr (fun z hz hz' =>
        (not_lt_of_ge (hz.1.trans hz'.2)) ht)
  have hleft : ∃ R⊆A, R.Countable ∧ ∀ x∈A, ∃ y∈R, y≤x := by
    by_cases hmin : ∃ x∈A, ∀ y∈A, x≤y
    · obtain ⟨x,hx,hmin⟩ := hmin
      exact ⟨{x},singleton_subset_iff.mpr hx,Set.countable_singleton _,fun y hy => ⟨x,rfl,hmin y hy⟩⟩
    · refine ⟨E,hEA,Set.countable_range _,?_⟩
      intro x hx
      apply Classical.byContradiction
      intro h
      have hex : ∃ y∈A, y<x := by
        apply Classical.byContradiction
        intro hn
        exact hmin ⟨x,hx,fun z hz => le_of_not_gt (fun h' => hn ⟨z,hz,h'⟩)⟩
      obtain ⟨y,hy,hyx⟩ := hex
      obtain ⟨V,hV,hnd⟩ := hm (Icc y x) ⟨y,hy,x,hx,hyx,rfl⟩
      let t : M := ⟨V,hV⟩
      have ht : x<a t := lt_of_not_ge (fun h' => h ⟨a t,⟨t,rfl⟩,h'⟩)
      apply hnd
      rw [show V=Icc (a t) (b t) from he t]
      exact Set.disjoint_left.mpr (fun z hz hz' =>
        (not_lt_of_ge (hz'.1.trans hz.2)) ht)
  obtain ⟨R,hRA,hRc,hR⟩ := hright
  obtain ⟨Q,hQA,hQc,hQ⟩ := hleft
  exact ⟨R,Q,hRA,hQA,hRc,hQc,hR,hQ⟩

def LowerHull (V : Set X) : Set X := {x | ∃ y∈V, x≤y}

/-- Every pair separated by a countable convex cover admits a
separating *ray* certificate from one fixed countable family. -/
theorem countable_ray_certificates (hGO : ConvexLocal X)
    (hL : LindelofTrace (univ : Set X)) (hS : SmallDiag X)
    (U : Set (Set X)) (hU : ConvexCover U) (hUc : U.Countable) :
    ∃ B : Set (X×X), B.Countable ∧ (∀ q∈B, q.1<q.2) ∧
      ∀ p : X×X, p.1<p.2 → Separated U p →
      ∃ q∈B, p.1≤q.1 ∧ q.2≤p.2 := by
  classical
  have hD (V : U) := countable_cut_probes hGO hL hS (LowerHull V.val)
  have hE (V : U) := countable_cut_probes hGO hL hS (LowerHull V.val)ᶜ
  choose D D' hDA hD'A hDc hD'c hDco hD'co using hD
  choose E' E hE'A hEA hE'c hEc hE'co hEco using hE
  let B := ⋃ V : U, (D V ×ˢ E V)
  letI : Countable U := hUc.to_subtype
  have hBc : B.Countable := Set.countable_iUnion (fun V => (hDc V).prod (hEc V))
  refine ⟨B,hBc,?_,?_⟩
  · intro q hq
    obtain ⟨V,hq⟩ := mem_iUnion.mp hq
    have h1 := hDA V hq.1
    have h2 := hEA V hq.2
    obtain ⟨z,hz,hqz⟩ := h1
    exact lt_of_not_ge (fun h => h2 ⟨z,hz,h.trans hqz⟩)
  · intro p hp hsep
    obtain ⟨V,hV,hpV⟩ := hU.2 p.1
    let v : U := ⟨V,hV⟩
    have hx : p.1∈LowerHull V := ⟨p.1,hpV,le_rfl⟩
    have hy : p.2∈(LowerHull V)ᶜ := by
      rintro ⟨z,hz,hpz⟩
      exact hsep V hV ⟨hpV,(hU.1 V hV).2.out hpV hz ⟨hp.le,hpz⟩⟩
    obtain ⟨d,hd,hpd⟩ := hDco v p.1 hx
    obtain ⟨e,he,hep⟩ := hEco v p.2 hy
    exact ⟨(d,e),mem_iUnion.mpr ⟨v,hd,he⟩,hpd,hep⟩

theorem uncountable_ray_crossing (hGO : ConvexLocal X)
    (hL : LindelofTrace (univ : Set X)) (hS : SmallDiag X)
    (P : Set (X×X)) (hP : ∀ p∈P, p.1<p.2) (hn : ¬ P.Countable) :
    ∃ a b : X, a<b ∧ ¬ {p∈P | p.1≤a ∧ b≤p.2}.Countable := by
  classical
  obtain ⟨U,hU,hUc,hbad⟩ := countable_separation hGO hL hS P
    (fun p hp => (hP p hp).ne) hn
  obtain ⟨B,hBc,hB,hcert⟩ := countable_ray_certificates hGO hL hS U hU hUc
  by_contra hn'
  letI : Countable B := hBc.to_subtype
  have hc (q : B) : {p∈P | p.1≤q.val.1 ∧ q.val.2≤p.2}.Countable := by
    by_contra h
    exact hn' ⟨q.val.1,q.val.2,hB _ q.property,h⟩
  apply hbad
  apply (Set.countable_iUnion hc).mono
  rintro p ⟨hp,hsep⟩
  obtain ⟨q,hq,hpq⟩ := hcert p (hP p hp) hsep
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,hp,hpq⟩

/-- An order-only consequence of small diagonal plus Lindelof.
It holds in any topology making the strict rays open. -/
theorem ray_crossing_smallDiag (hR : ∀ x : X, IsOpen (Ioi x) ∧ IsOpen (Iio x))
    (h : ∀ P : Set (X×X), (∀ p∈P, p.1<p.2) → ¬ P.Countable →
      ∃ a b : X, a<b ∧ ¬ {p∈P | p.1≤a ∧ b≤p.2}.Countable) :
    SmallDiag X := by
  classical
  intro P hP hn
  let A := {p∈P | p.1<p.2}
  let B := {p∈P | p.2<p.1}
  have hcov : P⊆A∪B := fun p hp => (lt_or_gt_of_ne (hP p hp)).elim
    (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
  have hW (a b : X) (hab : a<b) :
      ∃ W : Set (X×X), IsOpen W ∧ (∀ x : X, (x,x)∈W) ∧
        ∀ p : X×X, (p.1≤a ∧ b≤p.2) ∨ (p.2≤a ∧ b≤p.1) → p∉W := by
    let W := (Iio b ×ˢ Iio b) ∪ (Ioi a ×ˢ Ioi a)
    refine ⟨W,((hR b).2.prod (hR b).2).union ((hR a).1.prod (hR a).1),?_,?_⟩
    · intro x
      rcases lt_or_ge x b with h | h
      · exact Or.inl ⟨h,h⟩
      · exact Or.inr ⟨hab.trans_le h,hab.trans_le h⟩
    · intro p hp hw
      rcases hp with hp | hp <;> rcases hw with hw | hw
      · exact not_lt_of_ge hp.2 hw.2
      · exact not_lt_of_ge hp.1 hw.1
      · exact not_lt_of_ge hp.2 hw.1
      · exact not_lt_of_ge hp.1 hw.2
  by_cases hA : A.Countable
  · have hB : ¬ B.Countable := fun hb => hn ((hA.union hb).mono hcov)
    let C := Prod.swap '' B
    have hC : ¬ C.Countable := by
      intro hc
      apply hB
      apply (hc.image Prod.swap).mono
      intro p hp
      exact ⟨p.swap,⟨p,hp,rfl⟩,by cases p; rfl⟩
    obtain ⟨a,b,hab,hc⟩ := h C (by rintro _ ⟨p,hp,rfl⟩; exact hp.2) hC
    obtain ⟨W,hWo,hWd,hsep⟩ := hW a b hab
    refine ⟨W,hWo,hWd,?_⟩
    intro hp
    apply hc
    apply (hp.image Prod.swap).mono
    rintro q ⟨⟨p,hp,rfl⟩,hq⟩
    exact ⟨p,⟨hp.1,hsep p (Or.inr hq)⟩,rfl⟩
  · obtain ⟨a,b,hab,hc⟩ := h A (fun p hp => hp.2) hA
    obtain ⟨W,hWo,hWd,hsep⟩ := hW a b hab
    refine ⟨W,hWo,hWd,?_⟩
    intro hp
    apply hc
    apply hp.mono
    intro p hmem
    exact ⟨hmem.1.1,hsep p (Or.inl hmem.2)⟩

omit [TopologicalSpace X] in
/-- P27 bridge: small diagonal descends to the coarser order
topology under Lindelof, without assuming CCC of the GO topology. -/
theorem P27_order_topology [tGO : TopologicalSpace X]
    (hGO : @ConvexLocal X _ tGO)
    (hL : @LindelofTrace X tGO univ) (hS : @SmallDiag X tGO) :
    @SmallDiag X (Preorder.topology X) ∧
      @LindelofTrace X (Preorder.topology X) univ := by
  have hcross := @uncountable_ray_crossing X _ tGO hGO hL hS
  let t : TopologicalSpace X := Preorder.topology X
  have ht : ∀ V : Set X, @IsOpen X t V → @IsOpen X tGO V := by
    intro V hv
    change TopologicalSpace.GenerateOpen _ V at hv
    induction hv with
    | basic U hU =>
      rcases hU with ⟨a,rfl | rfl⟩
      · exact (hGO.1 a).1
      · exact (hGO.1 a).2
    | univ => exact @isOpen_univ X tGO
    | inter U W hU hW ihU ihW => exact @IsOpen.inter X tGO U W ihU ihW
    | sUnion S hS ih => exact @isOpen_sUnion X tGO S ih
  constructor
  · letI : TopologicalSpace X := t
    letI : OrderTopology X := ⟨rfl⟩
    exact @ray_crossing_smallDiag X _ t (fun x => ⟨isOpen_Ioi,isOpen_Iio⟩) hcross
  · intro U hU hcov
    exact hL U (fun V hV => ht V (hU V hV)) hcov

#print axioms countable_separation
#print axioms separated_intervals_countable
#print axioms countable_cut_probes
#print axioms countable_ray_certificates
#print axioms uncountable_ray_crossing
#print axioms ray_crossing_smallDiag
#print axioms P27_order_topology
end DiagonalRepair


namespace CoordinateCompression

open Set
noncomputable section
universe u v
variable {I : Type u}

abbrev Pattern (I : Type u) := Finset (I × ℕ)

def Supported (J : Set I) (p : Pattern I) : Prop :=
  ∀ t ∈ p, t.1 ∈ J

def support (p : Pattern I) : Finset I := by
  classical
  exact p.image Prod.fst

theorem mem_support {p : Pattern I} {i : I} :
    i ∈ support p ↔ ∃ k : ℕ, (i,k) ∈ p := by
  classical
  simp only [support,Finset.mem_image]
  constructor
  · rintro ⟨⟨j,k⟩,h,rfl⟩
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨(i,k),h,rfl⟩

def restrict (J : Set I) (p : Pattern I) : Pattern I := by
  classical
  exact p.filter (fun t => t.1 ∈ J)

theorem mem_restrict {J : Set I} {p : Pattern I} {t : I × ℕ} :
    t ∈ restrict J p ↔ t ∈ p ∧ t.1 ∈ J := by
  classical
  simp [restrict]

def petal (r p : Pattern I) : Finset I := by
  classical
  exact support p \ support r

theorem mem_petal {r p : Pattern I} {i : I} :
    i ∈ petal r p ↔ i ∈ support p ∧ i ∉ support r := by
  classical
  simp [petal]

def Extends (r p : Pattern I) : Prop :=
  restrict (↑(support r) : Set I) p = r

theorem restrict_extends (J : Set I) (p : Pattern I) :
    Extends (restrict J p) p := by
  classical
  ext t
  rw [mem_restrict,mem_restrict]
  constructor
  · rintro ⟨ht,hs⟩
    obtain ⟨k,hk⟩ := mem_support.mp hs
    exact ⟨ht,(mem_restrict.mp hk).2⟩
  · rintro ⟨ht,hj⟩
    exact ⟨ht,mem_support.mpr ⟨t.2,mem_restrict.mpr ⟨ht,hj⟩⟩⟩

theorem root_subset {r p : Pattern I} (h : Extends r p) : r ⊆ p := by
  intro t ht
  have ht' : t ∈ restrict (↑(support r) : Set I) p := h.symm ▸ ht
  exact (mem_restrict.mp ht').1

theorem root_member {r p : Pattern I} (h : Extends r p) {t : I × ℕ}
    (ht : t ∈ p) (hi : t.1 ∈ support r) : t ∈ r :=
  h ▸ mem_restrict.mpr ⟨ht,hi⟩

theorem countable_patterns (J : Set I) (hJ : J.Countable) :
    {p : Pattern I | Supported J p}.Countable := by
  classical
  letI : Countable J := hJ.to_subtype
  let f : J × ℕ → I × ℕ := fun t => (t.1.val,t.2)
  apply (Set.countable_range (fun p : Finset (J × ℕ) => p.image f)).mono
  intro p hp
  let g : p → J × ℕ := fun t => (⟨t.val.1,hp t.val t.property⟩,t.val.2)
  refine ⟨p.attach.image g,?_⟩
  ext t
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z,⟨w,_,rfl⟩,rfl⟩
    exact w.property
  · intro ht
    exact ⟨g ⟨t,ht⟩,⟨⟨t,ht⟩,Finset.mem_attach p ⟨t,ht⟩,rfl⟩,rfl⟩

def Blocker (U : Set (Pattern I)) (r : Pattern I) (H : Finset I) : Prop :=
  ∀ p ∈ U, Extends r p → ¬ Disjoint (petal r p) H

def stages (H : Pattern I → Finset I) : ℕ → Set I
  | 0 => ∅
  | n+1 => stages H n ∪ ⋃ r : {p : Pattern I // Supported (stages H n) p},
      (↑(H r.val) : Set I)

theorem stages_mono (H : Pattern I → Finset I) : Monotone (stages H) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

theorem stages_countable (H : Pattern I → Finset I) (n : ℕ) :
    (stages H n).Countable := by
  induction n with
  | zero => exact Set.countable_empty
  | succ n ih =>
    letI : Countable {p : Pattern I // Supported (stages H n) p} :=
      (countable_patterns _ ih).to_subtype
    exact ih.union (Set.countable_iUnion (fun r => (H r.val).finite_toSet.countable))

theorem finite_stage (H : Pattern I → Finset I) (p : Pattern I)
    (hp : Supported (⋃ n, stages H n) p) :
    ∃ n, Supported (stages H n) p := by
  classical
  induction p using Finset.induction_on with
  | empty => exact ⟨0,by simp [Supported]⟩
  | insert t p _ ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hp t (Finset.mem_insert_self _ _))
    obtain ⟨m,hm⟩ := ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))
    refine ⟨max n m,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact stages_mono H (le_max_left _ _) hn
    · exact stages_mono H (le_max_right _ _) (hm z hz)

theorem countable_roots (U : Set (Pattern I)) :
    ∃ J : Set I, J.Countable ∧
      ∀ p ∈ U, ∀ F : Finset I, ∃ q ∈ U,
        Extends (restrict J p) q ∧ Disjoint (petal (restrict J p) q) F := by
  classical
  let H : Pattern I → Finset I := fun r =>
    if h : ∃ F, Blocker U r F then Classical.choose h else ∅
  let J := ⋃ n, stages H n
  refine ⟨J,Set.countable_iUnion (stages_countable H),?_⟩
  intro p hp F
  let r := restrict J p
  have hr : Supported J r := fun t ht => (mem_restrict.mp ht).2
  obtain ⟨n,hn⟩ := finite_stage H r hr
  have hH : (↑(H r) : Set I) ⊆ J := by
    intro i hi
    exact mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion.mpr ⟨⟨r,hn⟩,hi⟩)⟩
  have hd : Disjoint (petal r p) (H r) := by
    apply Finset.disjoint_left.mpr
    intro i hi hih
    obtain ⟨k,hk⟩ := mem_support.mp (mem_petal.mp hi).1
    exact (mem_petal.mp hi).2 (mem_support.mpr ⟨k,mem_restrict.mpr ⟨hk,hH hih⟩⟩)
  by_contra hn'
  have hB : ∃ F, Blocker U r F := ⟨F,fun q hq he hd' => hn' ⟨q,hq,he,hd'⟩⟩
  have hHr : Blocker U r (H r) := by
    dsimp [H]
    rw [dif_pos hB]
    exact Classical.choose_spec hB
  exact hHr p hp (restrict_extends J p) hd

def avoidStages (r : Pattern I) (pick : Finset I → Pattern I) : ℕ → Finset I
  | 0 => ∅
  | n+1 => by
      classical
      exact avoidStages r pick n ∪ petal r (pick (avoidStages r pick n))

theorem disjoint_sequence (U : Set (Pattern I)) (r : Pattern I)
    (h : ∀ F : Finset I, ∃ q ∈ U, Extends r q ∧ Disjoint (petal r q) F) :
    ∃ p : ℕ → Pattern I, (∀ n, p n ∈ U ∧ Extends r (p n)) ∧
      Pairwise (fun n m => Disjoint (petal r (p n)) (petal r (p m))) := by
  classical
  choose pick hp he hd using h
  let F := avoidStages r pick
  let p := fun n => pick (F n)
  have hm : Monotone F := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
  refine ⟨p,fun n => ⟨hp (F n),he (F n)⟩,?_⟩
  have hlt (n m : ℕ) (hnm : n < m) :
      Disjoint (petal r (p n)) (petal r (p m)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' : i ∈ F (n+1) := Finset.mem_union_right _ hi
    exact Finset.disjoint_left.mp (hd (F m)) hj (hm hnm hi')
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h' | h'
  · exact hlt n m h'
  · exact (hlt m n h').symm

theorem avoid_finite (S : ℕ → Finset I) (hS : Pairwise (fun n m => Disjoint (S n) (S m)))
    (F : Finset I) : ∃ n, Disjoint (S n) F := by
  classical
  let k : I → ℕ := fun i => if h : ∃ n, i ∈ S n then Classical.choose h else 0
  refine ⟨F.sup k + 1,Finset.disjoint_left.mpr ?_⟩
  intro i hi hF
  have he : ∃ n, i ∈ S n := ⟨_,hi⟩
  have hk : i ∈ S (k i) := by
    dsimp [k]
    rw [dif_pos he]
    exact Classical.choose_spec he
  have hEq : k i = F.sup k + 1 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hS hne) hk hi
  have hle : k i ≤ F.sup k := Finset.le_sup hF
  omega

variable {Y : I → Type v}

def Cyl (B : ∀ i, ℕ → Set (Y i)) (p : Pattern I) : Set (∀ i, Y i) :=
  {x | ∀ t ∈ p, x t.1 ∈ B t.1 t.2}

def FullTrace (X : Set (∀ i, Y i)) : Prop :=
  ∀ J : Set I, J.Countable → ∀ a : (∀ i, Y i),
    ∃ x ∈ X, ∀ i ∈ J, x i = a i

theorem cyl_mono (B : ∀ i, ℕ → Set (Y i)) {p q : Pattern I} (h : p ⊆ q) :
    Cyl B q ⊆ Cyl B p := fun _ hx t ht => hx t (h ht)

theorem trace_cyl (B : ∀ i, ℕ → Set (Y i)) {X : Set (∀ i, Y i)}
    (hX : FullTrace X) {p : Pattern I} {a : ∀ i, Y i} (ha : a ∈ Cyl B p) :
    ∃ x ∈ X, x ∈ Cyl B p := by
  obtain ⟨x,hx,he⟩ := hX (↑(support p) : Set I) (support p).finite_toSet.countable a
  exact ⟨x,hx,fun t ht => (he t.1 (mem_support.mpr ⟨t.2,ht⟩)) ▸ ha t ht⟩

theorem realize_petals (B : ∀ i, ℕ → Set (Y i)) {X : Set (∀ i, Y i)}
    (hX : FullTrace X) (r : Pattern I) (p : ℕ → Pattern I)
    (he : ∀ n, Extends r (p n)) (hne : ∀ n, (Cyl B (p n)).Nonempty)
    (hd : Pairwise (fun n m => Disjoint (petal r (p n)) (petal r (p m)))) :
    ∃ x ∈ X, ∀ n, x ∈ Cyl B (p n) := by
  classical
  choose w hw using hne
  let k : I → ℕ := fun i => if h : ∃ n, i ∈ petal r (p n) then Classical.choose h else 0
  let a : ∀ i, Y i := fun i => w (k i) i
  have ha (n : ℕ) : a ∈ Cyl B (p n) := by
    intro t ht
    have hs : t.1 ∈ support (p n) := mem_support.mpr ⟨t.2,ht⟩
    by_cases hr : t.1 ∈ support r
    · have ht' := root_member (he n) ht hr
      exact hw (k t.1) t (root_subset (he _) ht')
    · have hp := mem_petal.mpr ⟨hs,hr⟩
      have hex : ∃ m, t.1 ∈ petal r (p m) := ⟨n,hp⟩
      have hk : t.1 ∈ petal r (p (k t.1)) := by
        dsimp [k]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      have hEq : k t.1 = n := by
        by_contra hne'
        exact Finset.disjoint_left.mp (hd hne') hk hp
      change w (k t.1) t.1 ∈ B t.1 t.2
      rw [hEq]
      exact hw n t ht
  let J : Set I := ⋃ n, (↑(support (p n)) : Set I)
  obtain ⟨x,hx,hagree⟩ := hX J (Set.countable_iUnion (fun n => (support (p n)).finite_toSet.countable)) a
  refine ⟨x,hx,fun n t ht => ?_⟩
  rw [hagree t.1 (mem_iUnion.mpr ⟨n,mem_support.mpr ⟨t.2,ht⟩⟩)]
  exact ha n t ht

theorem compatible_petals (B : ∀ i, ℕ → Set (Y i)) {X : Set (∀ i, Y i)}
    (hX : FullTrace X) (r p q : Pattern I) (he : Extends r p)
    (hd : Disjoint (petal r p) (support q))
    {a w : ∀ i, Y i} (ha : a ∈ Cyl B r) (hq : a ∈ Cyl B q) (hw : w ∈ Cyl B p) :
    ∃ z ∈ X, z ∈ Cyl B p ∧ z ∈ Cyl B q := by
  classical
  let b : ∀ i, Y i := fun i => if i ∈ petal r p then w i else a i
  have hp' : b ∈ Cyl B p := by
    intro t ht
    by_cases hr : t.1 ∈ support r
    · have hh : t.1 ∉ petal r p := fun h => (mem_petal.mp h).2 hr
      simpa [b,hh] using ha t (root_member he ht hr)
    · have hh : t.1 ∈ petal r p := mem_petal.mpr ⟨mem_support.mpr ⟨t.2,ht⟩,hr⟩
      simpa [b,hh] using hw t ht
  have hq' : b ∈ Cyl B q := by
    intro t ht
    have hh : t.1 ∉ petal r p := fun h => Finset.disjoint_left.mp hd h (mem_support.mpr ⟨t.2,ht⟩)
    simpa [b,hh] using hq t ht
  let J : Set I := ↑(support p ∪ support q)
  obtain ⟨z,hz,hagree⟩ := hX J (support p ∪ support q).finite_toSet.countable b
  refine ⟨z,hz,?_,?_⟩
  · intro t ht
    rw [hagree t.1 (Finset.mem_union_left _ (mem_support.mpr ⟨t.2,ht⟩))]
    exact hp' t ht
  · intro t ht
    rw [hagree t.1 (Finset.mem_union_right _ (mem_support.mpr ⟨t.2,ht⟩))]
    exact hq' t ht

#print axioms countable_roots
#print axioms disjoint_sequence
#print axioms avoid_finite
#print axioms realize_petals
#print axioms compatible_petals

end
end CoordinateCompression


namespace CoordinateCompression
open Set RelationalCertificates
noncomputable section
universe u v w
variable {I : Type u} {Y : I → Type v}

theorem root_center (B : ∀ i, ℕ → Set (Y i)) {X : Set (∀ i, Y i)}
    (hX : FullTrace X) (U : Set (Pattern I)) (hU : ∀ p ∈ U, (Cyl B p).Nonempty)
    (r : Pattern I)
    (h : ∀ F : Finset I, ∃ q ∈ U, Extends r q ∧ Disjoint (petal r q) F) :
    ∃ x : X, ∀ q ∈ U, ∀ a ∈ Cyl B r ∩ Cyl B q,
      ∃ z : X, z.val ∈ Cyl B q ∧
        ∃ p ∈ U, z.val ∈ Cyl B p ∧ x.val ∈ Cyl B p := by
  obtain ⟨p,hp,hd⟩ := disjoint_sequence U r h
  obtain ⟨x,hx,hall⟩ := realize_petals B hX r p (fun n => (hp n).2)
    (fun n => hU _ (hp n).1) hd
  refine ⟨⟨x,hx⟩,?_⟩
  intro q _ a ha
  obtain ⟨n,hn⟩ := avoid_finite (fun n => petal r (p n)) hd (support q)
  obtain ⟨z,hz,hzp,hzq⟩ := compatible_petals B hX r (p n) q (hp n).2 hn ha.1 ha.2 (hall n)
  exact ⟨⟨z,hz⟩,hzq,p n,(hp n).1,hzp,hall n⟩

variable [∀ i, TopologicalSpace (Y i)]

theorem cyl_open (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    (p : Pattern I) : IsOpen (Cyl B p) := by
  classical
  induction p using Finset.induction_on with
  | empty =>
    have he : Cyl B (∅ : Pattern I) = univ := by ext x; simp [Cyl]
    rw [he]
    exact isOpen_univ
  | insert t p _ ih =>
    have he : Cyl B (insert t p) = (fun x : ∀ i, Y i => x t.1) ⁻¹' B t.1 t.2 ∩ Cyl B p := by
      ext x
      constructor
      · intro hx
        exact ⟨hx t (Finset.mem_insert_self _ _),fun s hs => hx s (Finset.mem_insert_of_mem hs)⟩
      · rintro ⟨ht,hp⟩ s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ht
        · exact hp s hs
    rw [he]
    exact ((hB _ _).preimage (continuous_apply _)).inter ih

theorem finite_cylinder_stars (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    [CompactSpace (∀ i, Y i)] {X : Set (∀ i, Y i)} (hX : FullTrace X)
    (U : Set (Pattern I)) (hU : ∀ p ∈ U, (Cyl B p).Nonempty)
    (hcov : ∀ x ∈ X, ∃ p ∈ U, x ∈ Cyl B p) :
    ∃ F : Finset X, ∀ x : X, ∃ y ∈ F, ∃ z : X,
      (∃ q ∈ U, x.val ∈ Cyl B q ∧ z.val ∈ Cyl B q) ∧
      (∃ p ∈ U, z.val ∈ Cyl B p ∧ y.val ∈ Cyl B p) := by
  classical
  obtain ⟨J,hJ,hroot⟩ := countable_roots U
  let R := restrict J '' U
  have hR (r : R) : ∃ x : X, ∀ q ∈ U, ∀ a ∈ Cyl B r.val ∩ Cyl B q,
      ∃ z : X, z.val ∈ Cyl B q ∧
        ∃ p ∈ U, z.val ∈ Cyl B p ∧ x.val ∈ Cyl B p := by
    obtain ⟨p,hp,he⟩ := r.property
    apply root_center B hX U hU
    rw [← he]
    exact hroot p hp
  choose center hc using hR
  have hcover : (univ : Set (∀ i, Y i)) ⊆ ⋃ r : R, Cyl B r.val := by
    intro a _
    obtain ⟨x,hx,hagree⟩ := hX J hJ a
    obtain ⟨p,hp,hxp⟩ := hcov x hx
    refine mem_iUnion.mpr ⟨⟨restrict J p,p,hp,rfl⟩,?_⟩
    intro t ht
    obtain ⟨htp,htj⟩ := mem_restrict.mp ht
    rw [← hagree t.1 htj]
    exact hxp t htp
  obtain ⟨G,hG⟩ := isCompact_univ.elim_finite_subcover (fun r : R => Cyl B r.val)
    (fun r => cyl_open B hB r.val) hcover
  refine ⟨G.image center,?_⟩
  intro x
  obtain ⟨r,hr⟩ := mem_iUnion.mp (hG (mem_univ x.val))
  obtain ⟨hrG,hxr⟩ := mem_iUnion.mp hr
  obtain ⟨q,hq,hxq⟩ := hcov x.val x.property
  obtain ⟨z,hzq,p,hp,hzp,hy⟩ := hc r q hq x.val ⟨hxr,hxq⟩
  exact ⟨center r,Finset.mem_image.mpr ⟨r,hrG,rfl⟩,z,⟨q,hq,hxq,hzq⟩,⟨p,hp,hzp,hy⟩⟩

def TwoStar (Z : Type w) [TopologicalSpace Z] : Prop :=
  ∀ U : Set (Set Z), OpenCover U → FiniteDom (Comp (CoverRel U) (CoverRel U))

theorem twoStar_of_trace (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    [CompactSpace (∀ i, Y i)] {X : Set (∀ i, Y i)} (hX : FullTrace X)
    (hbase : ∀ x : (∀ i, Y i), ∀ O : Set (∀ i, Y i), IsOpen O → x ∈ O →
      ∃ p : Pattern I, x ∈ Cyl B p ∧ Cyl B p ⊆ O) : TwoStar X := by
  classical
  intro U hU
  let V : Set (Pattern I) := {p | (Cyl B p).Nonempty ∧
    ∃ O ∈ U, (Subtype.val ⁻¹' Cyl B p : Set X) ⊆ O}
  have hv : ∀ x ∈ X, ∃ p ∈ V, x ∈ Cyl B p := by
    intro x hx
    obtain ⟨O,hO,hxO⟩ := hU.2 ⟨x,hx⟩
    obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp (hU.1 O hO)
    have hxW : x ∈ W := by
      change (⟨x,hx⟩ : X) ∈ Subtype.val ⁻¹' W
      rw [he]
      exact hxO
    obtain ⟨p,hp,hsub⟩ := hbase x W hW hxW
    refine ⟨p,⟨⟨x,hp⟩,O,hO,?_⟩,hp⟩
    intro y hy
    rw [← he]
    exact hsub hy
  obtain ⟨F,hF⟩ := finite_cylinder_stars B hB hX V (fun p hp => hp.1) hv
  refine ⟨F,?_⟩
  intro x
  obtain ⟨y,hy,z,⟨q,hq,hxq,hzq⟩,⟨p,hp,hzp,hyp⟩⟩ := hF x
  obtain ⟨O,hO,hsub⟩ := hq.2
  obtain ⟨W,hW,hsub'⟩ := hp.2
  exact ⟨y,hy,z,⟨O,hO,hsub hxq,hsub hzq⟩,⟨W,hW,hsub' hzp,hsub' hyp⟩⟩

theorem twoStar_continuous_image {A : Type u} {Z : Type w}
    [TopologicalSpace A] [TopologicalSpace Z] (f : A → Z) (hf : Continuous f)
    (hs : Function.Surjective f) (hA : TwoStar A) : TwoStar Z := by
  classical
  intro U hU
  let V : Set (Set A) := (fun O : Set Z => f ⁻¹' O) '' U
  have hV : OpenCover V := by
    constructor
    · rintro W ⟨O,hO,rfl⟩
      exact (hU.1 O hO).preimage hf
    · intro x
      obtain ⟨O,hO,hx⟩ := hU.2 (f x)
      exact ⟨f ⁻¹' O,⟨O,hO,rfl⟩,hx⟩
  apply dom_transfer _ _ f hs _ (hA V hV)
  rintro x y ⟨z,⟨O,⟨P,hP,rfl⟩,hx,hz⟩,⟨W,⟨Q,hQ,rfl⟩,hz',hy⟩⟩
  exact ⟨f z,⟨P,hP,hx,hz⟩,⟨Q,hQ,hz',hy⟩⟩

#print axioms root_center
#print axioms finite_cylinder_stars
#print axioms twoStar_of_trace
#print axioms twoStar_continuous_image
end
end CoordinateCompression


namespace CoordinateCompression
open Set
noncomputable section
universe u v w
variable {I : Type u} {Y : I → Type v} [∀ i, TopologicalSpace (Y i)]
variable [CompactSpace (∀ i, Y i)] [∀ i, T1Space (Y i)]

def GdeltaDense {Z : Type w} [TopologicalSpace Z] (G : Set Z) : Prop :=
  ∀ C : Set Z, IsGδ C → C.Nonempty → (C ∩ G).Nonempty

def coordinateFiber (J : Set I) (a : ∀ i, Y i) : Set (∀ i, Y i) :=
  {x | ∀ i ∈ J, x i = a i}

omit [CompactSpace (∀ i, Y i)] in
theorem fiber_closed (J : Set I) (a : ∀ i, Y i) : IsClosed (coordinateFiber J a) := by
  have he : coordinateFiber J a = ⋂ i : J, (fun x : ∀ i, Y i => x i.val) ⁻¹' {a i.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun i => hx i.val i.property)
    · intro hx i hi
      exact mem_iInter.mp hx ⟨i,hi⟩
  rw [he]
  exact isClosed_iInter (fun i => isClosed_singleton.preimage (continuous_apply i.val))

omit [CompactSpace (∀ i, Y i)] [∀ i, T1Space (Y i)] in
theorem fiber_gdelta (hpoint : ∀ i (y : Y i), IsGδ ({y} : Set (Y i)))
    (J : Set I) (hJ : J.Countable) (a : ∀ i, Y i) : IsGδ (coordinateFiber J a) := by
  letI : Countable J := hJ.to_subtype
  have he : coordinateFiber J a = ⋂ i : J, (fun x : ∀ i, Y i => x i.val) ⁻¹' {a i.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun i => hx i.val i.property)
    · intro hx i hi
      exact mem_iInter.mp hx ⟨i,hi⟩
  rw [he]
  exact IsGδ.iInter (fun i => CategoryWitness.gdelta_preimage (fun x : ∀ i, Y i => x i.val) (continuous_apply i.val) (hpoint i.val (a i.val)))

theorem trace_of_gdelta_image {Z : Type w} [TopologicalSpace Z] (f : (∀ i, Y i) → Z)
    (G : Set Z) (hG : GdeltaDense G)
    (hpoint : ∀ i (y : Y i), IsGδ ({y} : Set (Y i)))
    (hmap : ∀ C : Set (∀ i, Y i), IsCompact C → IsGδ C → IsGδ (f '' C)) :
    FullTrace (f ⁻¹' G) := by
  intro J hJ a
  let C := coordinateFiber J a
  have ha : a ∈ C := fun _ _ => rfl
  obtain ⟨b,hb,hbG⟩ := hG (f '' C)
    (hmap C (fiber_closed J a).isCompact (fiber_gdelta hpoint J hJ a)) ⟨f a,a,ha,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hb
  exact ⟨x,hbG,hx⟩

theorem twoStar_of_gdelta_image {Z : Type w} [TopologicalSpace Z]
    (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    (hbase : ∀ x : (∀ i, Y i), ∀ O : Set (∀ i, Y i), IsOpen O → x ∈ O →
      ∃ p : Pattern I, x ∈ Cyl B p ∧ Cyl B p ⊆ O)
    (f : (∀ i, Y i) → Z) (hf : Continuous f) (hs : Function.Surjective f)
    (G : Set Z) (hG : GdeltaDense G)
    (hpoint : ∀ i (y : Y i), IsGδ ({y} : Set (Y i)))
    (hmap : ∀ C : Set (∀ i, Y i), IsCompact C → IsGδ C → IsGδ (f '' C)) :
    TwoStar G := by
  let g : (f ⁻¹' G : Set (∀ i, Y i)) → G := fun x => ⟨f x.val,x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := hs z.val
    have hxG : x ∈ f ⁻¹' G := by
      change f x ∈ G
      rw [hx]
      exact z.property
    exact ⟨⟨x,hxG⟩,Subtype.ext hx⟩
  exact twoStar_continuous_image g hg hgs
    (twoStar_of_trace B hB (trace_of_gdelta_image f G hG hpoint hmap) hbase)

#print axioms fiber_closed
#print axioms fiber_gdelta
#print axioms trace_of_gdelta_image
#print axioms twoStar_of_gdelta_image
end
end CoordinateCompression


namespace CoordinateCompression
open Set Topology RelationalCertificates
noncomputable section
universe u v w
variable {Z : Type w} [TopologicalSpace Z]

/-- Dense feebly compact traces meet every nonempty G-delta of
a regular ambient space. The proof uses only the tail-cluster
certificate already established for feeble compactness. -/
theorem gdeltaDense_of_feeble [RegularSpace Z] (G : Set Z)
    (hG : Dense G) (hf : Feeble G) : GdeltaDense G := by
  classical
  intro C hC hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨T,hT,hTc,hEq⟩ := hC
  have haT : a ∈ ⋂₀ T := hEq ▸ ha
  let A : Set (Set Z) := insert univ T
  have hAc : A.Countable := hTc.insert _
  letI : Countable A := hAc.to_subtype
  letI : Nonempty A := ⟨⟨univ,Or.inl rfl⟩⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat A
  have hw (n : ℕ) : ∃ W : Set Z, IsOpen W ∧ a∈W ∧ closure W ⊆ (s n).val := by
    have hO : IsOpen (s n).val := by
      rcases (s n).property with h | h
      · rw [h]
        exact isOpen_univ
      · exact hT _ h
    have haO : a∈(s n).val := by
      rcases (s n).property with h | h
      · rw [h]
        exact mem_univ _
      · exact mem_sInter.mp haT _ h
    obtain ⟨W,hW,hsub⟩ := (hasBasis_opens_closure a).mem_iff.mp (hO.mem_nhds haO)
    exact ⟨W,hW.2,hW.1,hsub⟩
  choose W hW haW hsub using hw
  let V (n : ℕ) : Set G := Subtype.val ⁻¹' (⋂ i : Fin (n+1), W i.val)
  have hVo (n : ℕ) : IsOpen (V n) :=
    (isOpen_iInter_of_finite (fun i : Fin (n+1) => hW i.val)).preimage continuous_subtype_val
  have hVn (n : ℕ) : (V n).Nonempty := by
    have hO : IsOpen (⋂ i : Fin (n+1), W i.val) :=
      isOpen_iInter_of_finite (fun i => hW i.val)
    obtain ⟨y,hy,hyG⟩ := mem_closure_iff.mp (hG a) _ hO (mem_iInter.mpr (fun i => haW i.val))
    exact ⟨⟨y,hyG⟩,hy⟩
  obtain ⟨x,hx⟩ := openTailCluster_of_feeble hf V hVo hVn
  refine ⟨x.val,?_,x.property⟩
  rw [hEq]
  apply mem_sInter.mpr
  intro O hO
  obtain ⟨k,hk⟩ := hs ⟨O,Or.inr hO⟩
  have hxcl : x.val∈closure (W k) := by
    by_contra hbad
    let U : Set G := Subtype.val ⁻¹' (closure (W k))ᶜ
    obtain ⟨n,hn,⟨y,hy,hyn⟩⟩ := hx U
      (isClosed_closure.isOpen_compl.preimage continuous_subtype_val) hbad k
    have hmem : y.val∈W k :=
      mem_iInter.mp (show y.val∈⋂ i : Fin (n+1), W i.val from hyn) ⟨k,by omega⟩
    exact hy (subset_closure hmem)
  have hm := hsub k hxcl
  rw [hk] at hm
  exact hm

variable {I : Type u} {Y : I → Type v} [∀ i, TopologicalSpace (Y i)]

/-- The precise fiber condition for universal lifting of G-delta
dense sets. It is weaker than requiring the entire fiber image
to be G-delta, and it is both necessary and sufficient. -/
def FiberInterior (f : (∀ i, Y i) → Z) : Prop :=
  ∀ J : Set I, J.Countable → ∀ a : (∀ i, Y i),
    ∃ C : Set Z, IsGδ C ∧ C.Nonempty ∧ C ⊆ f '' coordinateFiber J a

omit [∀ i, TopologicalSpace (Y i)] in
theorem fullTrace_iff_fiberInterior (f : (∀ i, Y i) → Z) :
    (∀ G : Set Z, GdeltaDense G → FullTrace (f ⁻¹' G)) ↔ FiberInterior f := by
  constructor
  · intro h J hJ a
    classical
    apply Classical.byContradiction
    intro hn
    let B := (f '' coordinateFiber J a)ᶜ
    have hB : GdeltaDense B := by
      intro C hC hne
      apply Classical.byContradiction
      intro hbad
      apply hn
      refine ⟨C,hC,hne,?_⟩
      intro x hx
      apply Classical.byContradiction
      intro hnot
      exact hbad ⟨x,hx,hnot⟩
    obtain ⟨x,hx,hagree⟩ := h B hB J hJ a
    exact hx ⟨x,hagree,rfl⟩
  · intro h G hG J hJ a
    obtain ⟨C,hC,hne,hsub⟩ := h J hJ a
    obtain ⟨z,hz,hzG⟩ := hG C hC hne
    obtain ⟨x,hx,rfl⟩ := hsub hz
    exact ⟨x,hzG,hx⟩

theorem twoStar_of_fiberInterior
    [CompactSpace (∀ i, Y i)]
    (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    (hbase : ∀ x : (∀ i, Y i), ∀ O : Set (∀ i, Y i), IsOpen O → x ∈ O →
      ∃ p : Pattern I, x ∈ Cyl B p ∧ Cyl B p ⊆ O)
    (f : (∀ i, Y i) → Z) (hf : Continuous f) (hs : Function.Surjective f)
    (hF : FiberInterior f) (G : Set Z) (hG : GdeltaDense G) : TwoStar G := by
  let g : (f ⁻¹' G : Set (∀ i, Y i)) → G := fun x => ⟨f x.val,x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := hs z.val
    have hxG : x ∈ f ⁻¹' G := by
      change f x ∈ G
      rw [hx]
      exact z.property
    exact ⟨⟨x,hxG⟩,Subtype.ext hx⟩
  exact twoStar_continuous_image g hg hgs
    (twoStar_of_trace B hB ((fullTrace_iff_fiberInterior f).mpr hF G hG) hbase)

/-- P34 exclusion theorem: no cellularity assumption is necessary
for dense feebly compact subspaces of a compactification with
the indicated countable-coordinate fiber witnesses. -/
theorem P34_fiber_compactification [RegularSpace Z]
    [CompactSpace (∀ i, Y i)]
    (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    (hbase : ∀ x : (∀ i, Y i), ∀ O : Set (∀ i, Y i), IsOpen O → x ∈ O →
      ∃ p : Pattern I, x ∈ Cyl B p ∧ Cyl B p ⊆ O)
    (f : (∀ i, Y i) → Z) (hf : Continuous f) (hs : Function.Surjective f)
    (hF : FiberInterior f) (G : Set Z) (hG : Dense G) (hp : Feeble G) :
    TwoStar G :=
  twoStar_of_fiberInterior B hB hbase f hf hs hF G (gdeltaDense_of_feeble G hG hp)

#print axioms gdeltaDense_of_feeble
#print axioms fullTrace_iff_fiberInterior
#print axioms twoStar_of_fiberInterior
#print axioms P34_fiber_compactification
end
end CoordinateCompression

namespace CoordinateCompression.GatedCube
open Set
variable {I : Type*}

/-- A distinguished coordinate switches an entire cube to zero. -/
def gate (x : Option I → Bool) (i : I) : Bool := x none && x (some i)

theorem gate_continuous : Continuous (gate : (Option I → Bool) → I → Bool) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
  have h₁ : Continuous (fun x : Option I → Bool => x none) := continuous_apply _
  have h₂ : Continuous (fun x : Option I → Bool => x (some i)) := continuous_apply _
  exact h.comp (h₁.prodMk h₂)

theorem gate_surjective : Function.Surjective (gate : (Option I → Bool) → I → Bool) := by
  intro y
  exact ⟨fun j => j.elim true y, funext (fun _ => rfl)⟩

def coSigma (I : Type*) : Set (I → Bool) := {x | {i | x i = false}.Countable}

theorem target_fullTrace : FullTrace (coSigma I) := by
  classical
  intro J hJ a
  refine ⟨fun i => if i ∈ J then a i else true, hJ.mono ?_, ?_⟩
  · intro i hi
    by_contra hn
    simp [hn] at hi
  · intro i hi
    simp [hi]

theorem preimage_not_fullTrace (hI : ¬ (univ : Set I).Countable) :
    ¬ FullTrace (gate ⁻¹' coSigma I) := by
  intro h
  obtain ⟨x,hx,he⟩ := h {none} (countable_singleton _) (fun _ => false)
  have hn : x none = false := he none (mem_singleton _)
  apply hI
  change Set.Countable {i | gate x i = false} at hx
  simpa [gate, hn] using hx

#print axioms gate_continuous
#print axioms gate_surjective
#print axioms target_fullTrace
#print axioms preimage_not_fullTrace
end CoordinateCompression.GatedCube

namespace CoordinateCompression.BlockGates
open Set
variable {I : Type*}
abbrev Input (I : Type*) := Sum ℕ (ℕ × I)
def block : Input I → ℕ := Sum.elim id Prod.fst
def gate (x : Input I → Bool) (i : ℕ × I) : Bool :=
  x (.inl i.1) && x (.inr i)
def punctured (I : Type*) : Set (ℕ × I → Bool) := {x | ∃ i, x i = true}

theorem gate_continuous : Continuous (gate : (Input I → Bool) → ℕ × I → Bool) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
  have h₁ : Continuous (fun x : Input I → Bool => x (.inl i.1)) := continuous_apply _
  have h₂ : Continuous (fun x : Input I → Bool => x (.inr i)) := continuous_apply _
  exact h.comp (h₁.prodMk h₂)

theorem gate_surjective : Function.Surjective (gate : (Input I → Bool) → ℕ × I → Bool) := by
  intro y
  exact ⟨Sum.elim (fun _ => true) y, funext (fun _ => rfl)⟩

theorem finite_traces (i : I) (J : Finset (Input I)) (a : Input I → Bool) :
    ∃ x ∈ gate ⁻¹' punctured I, ∀ j ∈ J, x j = a j := by
  classical
  let n := (J.image block).sup id + 1
  have hlt (j : Input I) (hj : j ∈ J) : block j < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  have h1 : Sum.inl n ∉ J := fun h => (Nat.lt_irrefl n) (hlt _ h)
  have h2 : Sum.inr (n,i) ∉ J := fun h => (Nat.lt_irrefl n) (hlt _ h)
  refine ⟨fun j => if j ∈ J then a j else true, ⟨(n,i),?_⟩, ?_⟩
  · simp [gate, h1, h2]
  · intro j hj
    simp [hj]

theorem missing_countable_trace : ¬ FullTrace (gate ⁻¹' punctured I) := by
  intro h
  obtain ⟨x,hx,he⟩ := h (range (Sum.inl : ℕ → Input I)) (countable_range _) (fun _ => false)
  obtain ⟨i,hi⟩ := hx
  have hz := he _ (mem_range_self i.1)
  simp [gate,hz] at hi

#print axioms gate_continuous
#print axioms gate_surjective
#print axioms finite_traces
#print axioms missing_countable_trace
end CoordinateCompression.BlockGates


namespace CoordinateCompression.CompactLifting
open Set Topology RelationalCertificates
set_option autoImplicit false
set_option warningAsError true
universe u v w

section General
variable {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L]

/-- Common countable closed-set certificate for compact presentations.
The target condition is weaker than countable compactness when
only the specified sequence of closed sets must intersect G. -/
def ClosedSequenceMeet (G : Set L) : Prop :=
  ∀ F : ℕ → Set L, Antitone F → (∀ n, IsClosed (F n)) →
    (∀ n, (F n ∩ G).Nonempty) → ((⋂ n, F n) ∩ G).Nonempty

theorem feeble_interior_sequence (G : Set L) (hG : Dense G) (hp : Feeble G)
    (F : ℕ → Set L) (hm : Antitone F) (hc : ∀ n, IsClosed (F n))
    (hn : ∀ n, (interior (F n)).Nonempty) :
    ((⋂ n, F n) ∩ G).Nonempty := by
  let V (n : ℕ) : Set G := Subtype.val ⁻¹' interior (F n)
  have ho (n : ℕ) : IsOpen (V n) := isOpen_interior.preimage continuous_subtype_val
  have hv (n : ℕ) : (V n).Nonempty := by
    obtain ⟨a,ha⟩ := hn n
    obtain ⟨z,hz,hzG⟩ := mem_closure_iff.mp (hG a) _ isOpen_interior ha
    exact ⟨⟨z,hzG⟩,hz⟩
  obtain ⟨x,hx⟩ := openTailCluster_of_feeble hp V ho hv
  refine ⟨x.val,mem_iInter.mpr (fun k => ?_),x.property⟩
  by_contra hbad
  let U : Set G := Subtype.val ⁻¹' (F k)ᶜ
  obtain ⟨n,hle,y,hy,hyn⟩ := hx U ((hc k).isOpen_compl.preimage continuous_subtype_val) hbad k
  exact hy (hm hle (interior_subset hyn))

variable [CompactSpace K] [RegularSpace K] [T2Space L]

omit [CompactSpace K] in
/-- A nonempty Gδ set contains the intersection of a nested
sequence of nonempty closed neighborhoods of a chosen point. -/
theorem gdelta_shrink (C : Set K) (hC : IsGδ C) (hn : C.Nonempty) :
    ∃ U : ℕ → Set K, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧
      Antitone U ∧ (⋂ n, closure (U n)) ⊆ C := by
  classical
  obtain ⟨a,ha⟩ := hn
  obtain ⟨T,hT,hTc,hEq⟩ := hC
  have haT : a ∈ ⋂₀ T := hEq ▸ ha
  let A : Set (Set K) := insert univ T
  letI : Countable A := (hTc.insert univ).to_subtype
  letI : Nonempty A := ⟨⟨univ,Or.inl rfl⟩⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat A
  have hw (n : ℕ) : ∃ W : Set K, IsOpen W ∧ a∈W ∧ closure W ⊆ (s n).val := by
    have hO : IsOpen (s n).val := by
      rcases (s n).property with h | h
      · rw [h]
        exact isOpen_univ
      · exact hT _ h
    have haO : a∈(s n).val := by
      rcases (s n).property with h | h
      · rw [h]
        exact mem_univ _
      · exact mem_sInter.mp haT _ h
    obtain ⟨W,hW,hsub⟩ := (hasBasis_opens_closure a).mem_iff.mp (hO.mem_nhds haO)
    exact ⟨W,hW.2,hW.1,hsub⟩
  choose W hW haW hsub using hw
  let U (n : ℕ) : Set K := ⋂ i : Fin (n+1), W i.val
  have hmono : Antitone U := by
    intro m n hmn x hx
    apply mem_iInter.mpr
    intro i
    exact mem_iInter.mp hx ⟨i.val,by have := i.isLt; omega⟩
  refine ⟨U,fun n => isOpen_iInter_of_finite (fun i : Fin (n+1) => hW i.val),
    fun n => ⟨a,mem_iInter.mpr (fun i => haW i.val)⟩,hmono,?_⟩
  intro x hx
  rw [hEq]
  apply mem_sInter.mpr
  intro O hO
  obtain ⟨k,hk⟩ := hs ⟨O,Or.inr hO⟩
  have hUW : U k ⊆ W k := fun z hz => mem_iInter.mp hz ⟨k,Nat.lt_succ_self k⟩
  have hmem := hsub k (closure_mono hUW (mem_iInter.mp hx k))
  rw [hk] at hmem
  exact hmem

omit [RegularSpace K] in
/-- A compact fiber realizes the limit of a nested sequence of
closed-image witnesses. -/
theorem image_inter_sequence (f : K → L) (hf : Continuous f)
    (U : ℕ → Set K) (hm : Antitone U) (hc : ∀ n, IsClosed (U n))
    {z : L} (hz : ∀ n, z ∈ f '' U n) :
    ∃ x ∈ ⋂ n, U n, f x=z := by
  let T (n : ℕ) : Set K := U n ∩ f ⁻¹' {z}
  have hT (n : ℕ) : IsClosed (T n) := (hc n).inter (isClosed_singleton.preimage hf)
  have hne (n : ℕ) : (T n).Nonempty := by
    obtain ⟨x,hx,he⟩ := hz n
    exact ⟨x,hx,he⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n _ h => ⟨hm (Nat.le_succ n) h.1,h.2⟩) hne (hT 0).isCompact hT
  exact ⟨x,mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1),(mem_iInter.mp hx 0).2⟩

/-- The countable-compactness direction of the universal
presentation characterization, in decreasing closed-set form. -/
theorem dense_preimage_of_closedSequenceMeet (f : K → L) (hf : Continuous f)
    (G : Set L) (hG : ClosedSequenceMeet G) (hd : Dense (f ⁻¹' G)) :
    GdeltaDense (f ⁻¹' G) := by
  intro C hC hn
  obtain ⟨U,ho,hne,hm,hsub⟩ := gdelta_shrink C hC hn
  let F (n : ℕ) := f '' closure (U n)
  have hc (n : ℕ) : IsClosed (F n) := (isClosed_closure.isCompact.image hf).isClosed
  have hF : Antitone F := fun _ _ h => image_mono (closure_mono (hm h))
  have hN (n : ℕ) : (F n ∩ G).Nonempty := by
    obtain ⟨a,ha⟩ := hne n
    obtain ⟨x,hx,hxG⟩ := mem_closure_iff.mp (hd a) _ (ho n) ha
    exact ⟨f x,⟨x,subset_closure hx,rfl⟩,hxG⟩
  obtain ⟨z,hz,hzG⟩ := hG F hF hc hN
  obtain ⟨x,hx,he⟩ := image_inter_sequence f hf (fun n => closure (U n))
    (fun _ _ h => closure_mono (hm h)) (fun _ => isClosed_closure) (fun n => mem_iInter.mp hz n)
  refine ⟨x,hsub hx,?_⟩
  change f x∈G
  rw [he]
  exact hzG

/-- Skeletal maps preserve the needed countable trace certificates
over dense feebly compact targets. No CCC or openness assumption. -/
theorem skeletal_gdelta_lift (f : K → L) (hf : Continuous f)
    (hsk : ∀ U : Set K, IsOpen U → U.Nonempty → (interior (closure (f '' U))).Nonempty)
    (G : Set L) (hG : Dense G) (hp : Feeble G) :
    GdeltaDense (f ⁻¹' G) := by
  intro C hC hn
  obtain ⟨U,ho,hne,hm,hsub⟩ := gdelta_shrink C hC hn
  let F (n : ℕ) := f '' closure (U n)
  have hc (n : ℕ) : IsClosed (F n) := (isClosed_closure.isCompact.image hf).isClosed
  have hF : Antitone F := fun _ _ h => image_mono (closure_mono (hm h))
  have hN (n : ℕ) : (interior (F n)).Nonempty := by
    apply (hsk (U n) (ho n) (hne n)).mono
    apply interior_mono
    exact closure_minimal (image_mono subset_closure) (hc n)
  obtain ⟨z,hz,hzG⟩ := feeble_interior_sequence G hG hp F hF hc hN
  obtain ⟨x,hx,he⟩ := image_inter_sequence f hf (fun n => closure (U n))
    (fun _ _ h => closure_mono (hm h)) (fun _ => isClosed_closure) (fun n => mem_iInter.mp hz n)
  refine ⟨x,hsub hx,?_⟩
  change f x∈G
  rw [he]
  exact hzG
end General

section Product
variable {I : Type u} {Y : I → Type v} {L : Type w}
variable [∀ i, TopologicalSpace (Y i)] [TopologicalSpace L] [T2Space L]
variable [CompactSpace (∀ i, Y i)] [RegularSpace (∀ i, Y i)]

theorem P34_skeletal_compactification
    (B : ∀ i, ℕ → Set (Y i)) (hB : ∀ i k, IsOpen (B i k))
    (hbase : ∀ x : (∀ i, Y i), ∀ O : Set (∀ i, Y i), IsOpen O → x ∈ O →
      ∃ p : Pattern I, x ∈ Cyl B p ∧ Cyl B p ⊆ O)
    (hpoint : ∀ i (y : Y i), IsGδ ({y} : Set (Y i)))
    (f : (∀ i, Y i) → L) (hf : Continuous f) (hs : Function.Surjective f)
    (hsk : ∀ U : Set (∀ i, Y i), IsOpen U → U.Nonempty →
      (interior (closure (f '' U))).Nonempty)
    (G : Set L) (hG : Dense G) (hp : Feeble G) : TwoStar G := by
  have hgd := skeletal_gdelta_lift f hf hsk G hG hp
  have ht : FullTrace (f ⁻¹' G) := by
    intro J hJ a
    obtain ⟨x,hx,hxG⟩ := hgd (coordinateFiber J a) (fiber_gdelta hpoint J hJ a)
      ⟨a,fun _ _ => rfl⟩
    exact ⟨x,hxG,hx⟩
  let g : (f ⁻¹' G : Set (∀ i, Y i)) → G := fun x => ⟨f x.val,x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := hs z.val
    have hxG : x ∈ f ⁻¹' G := by
      change f x ∈ G
      rw [hx]
      exact z.property
    exact ⟨⟨x,hxG⟩,Subtype.ext hx⟩
  exact twoStar_continuous_image g hg hgs (twoStar_of_trace B hB ht hbase)
end Product

#print axioms feeble_interior_sequence
#print axioms gdelta_shrink
#print axioms image_inter_sequence
#print axioms dense_preimage_of_closedSequenceMeet
#print axioms skeletal_gdelta_lift
#print axioms P34_skeletal_compactification
end CoordinateCompression.CompactLifting


namespace CoordinateCompression.CompactLifting
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe v
variable {L : Type v} [TopologicalSpace L]

/-- A compact tower encoded by independent switches, rather than by
the ordinal omega+1. All switches on gives a continuous section. -/
def Tower (F : ℕ → Set L) : Set ((ℕ → Bool) × L) :=
  {p | ∀ n, p.1 n=false → p.2∈F n}

abbrev TowerSpace (F : ℕ → Set L) := ↥(Tower F)

theorem tower_closed (F : ℕ → Set L) (hc : ∀ n, IsClosed (F n)) :
    IsClosed (Tower F) := by
  have he : Tower F = ⋂ n : ℕ,
      (((fun p : (ℕ → Bool) × L => p.1 n) ⁻¹' {true}) ∪ Prod.snd ⁻¹' F n) := by
    ext p
    constructor
    · intro hp
      apply mem_iInter.mpr
      intro n
      cases h : p.1 n
      · exact Or.inr (hp n h)
      · exact Or.inl h
    · intro hp n hn
      rcases mem_iInter.mp hp n with h | h
      · have he' : p.1 n=true := h
        simp [hn] at he'
      · exact h
  rw [he]
  exact isClosed_iInter (fun n =>
    ((isClosed_discrete ({true} : Set Bool)).preimage
      ((continuous_apply n).comp continuous_fst)).union ((hc n).preimage continuous_snd))

def towerMap (F : ℕ → Set L) (p : TowerSpace F) : L := p.val.2

def towerSection (F : ℕ → Set L) (y : L) : TowerSpace F :=
  ⟨(fun _ => true,y),fun n h => by cases h⟩

theorem towerMap_continuous (F : ℕ → Set L) : Continuous (towerMap F) :=
  continuous_snd.comp continuous_subtype_val

theorem towerSection_continuous (F : ℕ → Set L) : Continuous (towerSection F) := by
  apply Continuous.subtype_mk
  exact continuous_const.prodMk continuous_id

omit [TopologicalSpace L] in
theorem tower_split (F : ℕ → Set L) :
    Function.RightInverse (towerSection F) (towerMap F) := fun _ => rfl

/-- Finite restrictions only force finitely many closed constraints.
The maximal active constraint is enough to extend the pattern
to a point over G. -/
theorem tower_dense (G : Set L) (hG : Dense G) (F : ℕ → Set L)
    (hm : Antitone F) (hd : ∀ n, F n ⊆ closure (F n ∩ G)) :
    Dense (towerMap F ⁻¹' G) := by
  classical
  intro p
  apply mem_closure_iff.mpr
  intro O hO hp
  obtain ⟨W,hW,hEq⟩ := isOpen_induced_iff.mp hO
  have hpW : p.val∈W := by
    change p∈Subtype.val ⁻¹' W
    rw [hEq]
    exact hp
  obtain ⟨V,hV,Q,hQ,hsub⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hpW)
  obtain ⟨V',hV'V,hVo,hpV⟩ := mem_nhds_iff.mp hV
  obtain ⟨Q',hQ'Q,hQo,hpQ⟩ := mem_nhds_iff.mp hQ
  obtain ⟨J,A,hA,hJV⟩ := isOpen_pi_iff.mp hVo p.val.1 hpV
  let D := J.filter (fun n => p.val.1 n=false)
  have hz : ∃ z∈Q', z∈G ∧ ∀ n∈D, z∈F n := by
    by_cases hD : D.Nonempty
    · let k := D.max' hD
      have hk : k∈D := Finset.max'_mem D hD
      have hpF : p.val.2∈F k := p.property k (Finset.mem_filter.mp hk).2
      obtain ⟨z,hzQ,hzF,hzG⟩ := mem_closure_iff.mp (hd k hpF) Q' hQo hpQ
      exact ⟨z,hzQ,hzG,fun n hn => hm (Finset.le_max' D n hn) hzF⟩
    · obtain ⟨z,hzQ,hzG⟩ := mem_closure_iff.mp (hG p.val.2) Q' hQo hpQ
      exact ⟨z,hzQ,hzG,fun n hn => False.elim (hD ⟨n,hn⟩)⟩
  obtain ⟨z,hzQ,hzG,hzF⟩ := hz
  let t : ℕ → Bool := fun n => if n∈J then p.val.1 n else true
  have ht : (t,z)∈Tower F := by
    intro n hn
    by_cases hj : n∈J
    · have h0 : p.val.1 n=false := by simpa [t,hj] using hn
      exact hzF n (Finset.mem_filter.mpr ⟨hj,h0⟩)
    · simp [t,hj] at hn
  let q : TowerSpace F := ⟨(t,z),ht⟩
  refine ⟨q,?_,hzG⟩
  rw [← hEq]
  apply hsub
  refine ⟨hV'V (hJV ?_),hQ'Q hzQ⟩
  intro n hn
  change t n ∈ A n
  have hj : n∈J := hn
  simpa [t,hj] using (hA n hj).2

def towerZero (F : ℕ → Set L) : Set (TowerSpace F) :=
  {p | ∀ n, p.val.1 n=false}

theorem towerZero_closed (F : ℕ → Set L) : IsClosed (towerZero F) := by
  have he : towerZero F = ⋂ n : ℕ, (fun p : TowerSpace F => p.val.1 n) ⁻¹' {false} := by
    ext p
    exact ⟨fun h => mem_iInter.mpr h,fun h n => mem_iInter.mp h n⟩
  rw [he]
  exact isClosed_iInter (fun n =>
    (isClosed_discrete ({false} : Set Bool)).preimage
      ((continuous_apply n).comp (continuous_fst.comp continuous_subtype_val)))

theorem towerZero_gdelta (F : ℕ → Set L) : IsGδ (towerZero F) := by
  have he : towerZero F = ⋂ n : ℕ, (fun p : TowerSpace F => p.val.1 n) ⁻¹' {false} := by
    ext p
    exact ⟨fun h => mem_iInter.mpr h,fun h n => mem_iInter.mp h n⟩
  rw [he]
  exact IsGδ.iInter (fun n =>
    ((isOpen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply n).comp (continuous_fst.comp continuous_subtype_val))).isGδ)

theorem towerZero_nonempty [CompactSpace L] (F : ℕ → Set L)
    (hm : Antitone F) (hc : ∀ n, IsClosed (F n)) (hn : ∀ n, (F n).Nonempty) :
    (towerZero F).Nonempty := by
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n => hm (Nat.le_succ n)) hn (hc 0).isCompact hc
  exact ⟨⟨(fun _ => false,z),fun n _ => mem_iInter.mp hz n⟩,fun _ => rfl⟩

/-- The universal lifting property for split maps has an exact
closed-sequence characterization. It suffices to test maps from
compact Hausdorff spaces in the same universe as L. -/
theorem universal_split_iff_closedSequenceMeet [CompactSpace L] [T2Space L]
    (G : Set L) (hG : Dense G) :
    ClosedSequenceMeet G ↔
      ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K],
        ∀ (f : K → L), Continuous f →
          (∃ s : L → K, Continuous s ∧ Function.RightInverse s f) →
          Dense (f ⁻¹' G) → ∀ C : Set K, IsClosed C → IsGδ C →
            C.Nonempty → (C ∩ f ⁻¹' G).Nonempty := by
  constructor
  · intro hm K _ _ _ f hf _ hd C _ hC hn
    exact dense_preimage_of_closedSequenceMeet f hf G hm hd C hC hn
  · intro h A hm hc hn
    let F (n : ℕ) := closure (A n ∩ G)
    have hF : Antitone F := fun _ _ hle => closure_mono (inter_subset_inter (hm hle) Subset.rfl)
    have hFc (n : ℕ) : IsClosed (F n) := isClosed_closure
    have hFn (n : ℕ) : (F n).Nonempty := (hn n).mono subset_closure
    have hFA (n : ℕ) : F n ⊆ A n := closure_minimal inter_subset_left (hc n)
    have hD (n : ℕ) : F n ⊆ closure (F n ∩ G) :=
      closure_mono (fun _ hx => ⟨subset_closure hx,hx.2⟩)
    letI : CompactSpace (TowerSpace F) := isCompact_iff_compactSpace.mp (tower_closed F hFc).isCompact
    obtain ⟨p,hp,hpG⟩ := h (TowerSpace F) (towerMap F) (towerMap_continuous F)
      ⟨towerSection F,towerSection_continuous F,tower_split F⟩
      (tower_dense G hG F hF hD) (towerZero F) (towerZero_closed F)
      (towerZero_gdelta F) (towerZero_nonempty F hF hFc hFn)
    exact ⟨p.val.2,mem_iInter.mpr (fun n => hFA n (p.property n (hp n))),hpG⟩

#print axioms tower_closed
#print axioms tower_dense
#print axioms towerZero_nonempty
#print axioms universal_split_iff_closedSequenceMeet
end CoordinateCompression.CompactLifting


namespace CoordinateCompression.CompactLifting
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe v
variable {L : Type v} [TopologicalSpace L]

/-- Standard countable open cover definition for a relative subspace.
The pinned Mathlib release does not yet define IsCountablyCompact. -/
def CountablyCompactTrace (G : Set L) : Prop :=
  ∀ U : ℕ → Set L, (∀ n, IsOpen (U n)) → G ⊆ ⋃ n, U n →
    ∃ F : Finset ℕ, G ⊆ ⋃ n∈F, U n

/-- The closed sequence criterion is exactly countable compactness. -/
theorem closedSequenceMeet_iff_countablyCompact (G : Set L) :
    ClosedSequenceMeet G ↔ CountablyCompactTrace G := by
  classical
  constructor
  · intro h U ho hcov
    apply Classical.byContradiction
    intro hn
    let F (n : ℕ) : Set L := ⋂ i : Fin (n+1), (U i.val)ᶜ
    have hm : Antitone F := by
      intro m n hmn x hx
      apply mem_iInter.mpr
      intro i
      exact mem_iInter.mp hx ⟨i.val,by have := i.isLt; omega⟩
    have hc (n : ℕ) : IsClosed (F n) :=
      isClosed_iInter (fun i : Fin (n+1) => (ho i.val).isClosed_compl)
    have hne (n : ℕ) : (F n ∩ G).Nonempty := by
      apply Classical.byContradiction
      intro hbad
      apply hn
      refine ⟨Finset.range (n+1),?_⟩
      intro x hx
      apply Classical.byContradiction
      intro hnot
      have hxF : x∈F n := mem_iInter.mpr (fun i hxi =>
        hnot (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨Finset.mem_range.mpr i.isLt,hxi⟩⟩))
      exact hbad ⟨x,hxF,hx⟩
    obtain ⟨x,hx,hxG⟩ := h F hm hc hne
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcov hxG)
    exact (mem_iInter.mp (mem_iInter.mp hx k) ⟨k,Nat.lt_succ_self k⟩) hk
  · intro h F hm hc hne
    apply Classical.byContradiction
    intro hn
    have hcov : G ⊆ ⋃ n : ℕ, (F n)ᶜ := by
      intro x hx
      apply Classical.byContradiction
      intro hnot
      apply hn
      exact ⟨x,mem_iInter.mpr (fun n => Classical.byContradiction (fun hbad =>
        hnot (mem_iUnion.mpr ⟨n,hbad⟩))),hx⟩
    obtain ⟨J,hJ⟩ := h (fun n => (F n)ᶜ) (fun n => (hc n).isOpen_compl) hcov
    obtain ⟨x,hx,hxG⟩ := hne (J.sup id)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hJ hxG)
    obtain ⟨hkJ,hkx⟩ := mem_iUnion.mp hk
    exact hkx (hm (Finset.le_sup (f:=id) hkJ) hx)

theorem countablyCompact_iff_split_lifting [CompactSpace L] [T2Space L]
    (G : Set L) (hG : Dense G) :
    CountablyCompactTrace G ↔
      ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K],
        ∀ (f : K → L), Continuous f →
          (∃ s : L → K, Continuous s ∧ Function.RightInverse s f) →
          Dense (f ⁻¹' G) → ∀ C : Set K, IsClosed C → IsGδ C →
            C.Nonempty → (C ∩ f ⁻¹' G).Nonempty :=
  (closedSequenceMeet_iff_countablyCompact G).symm.trans
    (universal_split_iff_closedSequenceMeet G hG)

#print axioms closedSequenceMeet_iff_countablyCompact
#print axioms countablyCompact_iff_split_lifting
end CoordinateCompression.CompactLifting

namespace BranchCategory.FiniteCuts
open Set
variable {A : Set ℝ}

/-- A finite order with at least three points admits a binary convex cut
whose two levels both avoid a copy of the whole order. -/
theorem three_point_cut [Finite A] (a b c : A) (hab : a < b) (hbc : b < c) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  classical
  let q : A → Fin 2 := fun x => if x ≤ a then 0 else 1
  have ha : q a = 0 := by simp [q]
  have hb : q b = 1 := by simp [q, not_le.mpr hab]
  apply ConvexQuotient.P28_convex_quotient q ⟨a.val,a.property⟩
  · intro j
    fin_cases j
    · exact ⟨a,ha⟩
    · exact ⟨b,hb⟩
  · intro x y hxy
    by_cases hy : y ≤ a
    · simp [q,hy,hxy.trans hy]
    · simp [q,hy]
      split <;> decide
  · rintro ⟨f,_,ho⟩
    have h₁ := (ho a b).mp hab
    have h₂ := (ho b c).mp hbc
    omega
  · intro j
    rintro ⟨f,hf,hj,_⟩
    have hs := (Finite.injective_iff_surjective).mp hf
    obtain ⟨u,hu⟩ := hs a
    obtain ⟨v,hv⟩ := hs b
    have hh := (hj u).trans (hj v).symm
    rw [hu,hv,ha,hb] at hh
    contradiction

/-- Two branches force two ordered sibling nodes, violating avoidance
of the two-point order itself. -/
theorem two_point_obstruction (a b : A) (hab : a < b)
    (hall : ∀ x : A, x = a ∨ x = b) {I : Type} [PartialOrder I]
    (L : I → I → Prop) (hr : OrderedRepresentation A I L) : ¬ NoSiblingCopy A L := by
  classical
  obtain ⟨T,f,ho⟩ := hr
  obtain ⟨u,_,v,_,hs,hl⟩ := (ho a b).mp hab
  have hne := hs.1
  have hne' := hne.symm
  have hba := ne_of_gt hab
  have hab' : a.val < b.val := hab
  have hn := T.asymm _ _ hl
  have hu : ¬ L u u := fun h => T.asymm _ _ h h
  have hv : ¬ L v v := fun h => T.asymm _ _ h h
  have hrev : Sibling v u := ⟨hne.symm,fun t => (hs.2 t).symm⟩
  let g : A → I := fun x => if x=a then u else v
  intro h
  apply h
  refine ⟨g,?_,?_,?_⟩
  · intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp_all [g]
  · intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp_all [g]
  · intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp_all [g,not_lt_of_gt hab']

#print axioms three_point_cut
#print axioms two_point_obstruction
end BranchCategory.FiniteCuts

namespace RelationalCertificates.DenseExtension
open Set
variable {Y : Type*} [TopologicalSpace Y]

def traceCover (S : Set Y) (U : Set (Set Y)) : Set (Set S) :=
  (fun V : Set Y => Subtype.val ⁻¹' V) '' U

omit [TopologicalSpace Y] in
theorem trace_relation (S : Set Y) (U : Set (Set Y)) (x z : S) :
    CoverRel (traceCover S U) x z ↔ CoverRel U x.val z.val := by
  constructor
  · rintro ⟨_,⟨V,hV,rfl⟩,hx,hz⟩
    exact ⟨V,hV,hx,hz⟩
  · rintro ⟨V,hV,hx,hz⟩
    exact ⟨_,⟨V,hV,rfl⟩,hx,hz⟩

/-- Density recovers the intermediate point of a double star whenever
the two endpoints already belong to the subspace. -/
theorem trace_double (S : Set Y) (hd : Dense S) (U : Set (Set Y))
    (hU : OpenCover U) (x z : S) :
    Comp (CoverRel (traceCover S U)) (CoverRel (traceCover S U)) x z ↔
      Comp (CoverRel U) (CoverRel U) x.val z.val := by
  constructor
  · rintro ⟨w,hx,hz⟩
    exact ⟨w.val,(trace_relation _ _ _ _).mp hx,(trace_relation _ _ _ _).mp hz⟩
  · rintro ⟨w,⟨V,hV,hx,hw⟩,W,hW,hw',hz⟩
    obtain ⟨v,hv,hs⟩ := mem_closure_iff.mp (hd w) (V ∩ W)
      ((hU.1 _ hV).inter (hU.1 _ hW)) ⟨hw,hw'⟩
    let p : S := ⟨v,hs⟩
    exact ⟨p,(trace_relation _ _ _ _).mpr ⟨V,hV,hx,hv.1⟩,
      (trace_relation _ _ _ _).mpr ⟨W,hW,hv.2,hz⟩⟩

/-- A finite transversal in the old space for all cover members at
each new center lets one pull finite double-star domination back. -/
theorem reflect_double_dom (S : Set Y) (hd : Dense S) (U : Set (Set Y))
    (hU : OpenCover U)
    (ht : ∀ y : Y, y ∉ S → ∃ F : Finset S, ∀ V ∈ U, y ∈ V → ∃ z ∈ F, z.val ∈ V)
    (h : FiniteDom (Comp (CoverRel U) (CoverRel U))) :
    FiniteDom (Comp (CoverRel (traceCover S U)) (CoverRel (traceCover S U))) := by
  classical
  have hall (y : Y) : ∃ F : Finset S, ∀ V ∈ U, y ∈ V → ∃ z ∈ F, z.val ∈ V := by
    by_cases hy : y ∈ S
    · exact ⟨{⟨y,hy⟩},fun V _ hV => ⟨⟨y,hy⟩,Finset.mem_singleton_self _,hV⟩⟩
    · exact ht y hy
  choose F hF using hall
  obtain ⟨D,hD⟩ := h
  refine ⟨D.biUnion F,?_⟩
  intro x
  obtain ⟨y,hy,w,hw,V,hV,hwy,hyy⟩ := hD x.val
  obtain ⟨z,hz,hzV⟩ := hF y V hV hyy
  exact ⟨z,Finset.mem_biUnion.mpr ⟨y,hy,hz⟩,
    (trace_double S hd U hU x z).mpr ⟨w,hw,V,hV,hwy,hzV⟩⟩

#print axioms trace_relation
#print axioms trace_double
#print axioms reflect_double_dom
end RelationalCertificates.DenseExtension

namespace BranchCategory.MixedCuts
open Set
variable {A : Set ℝ} {J : Type} [LinearOrder J]

/-- One orientation of the order is well-founded. -/
def OneSided (B : Type) [LinearOrder B] : Prop :=
  WellFounded ((· < ·) : B → B → Prop) ∨ WellFounded ((· > ·) : B → B → Prop)

theorem no_mixed_embedding (up down : ℕ → A) (hu : StrictMono up) (hd : StrictAnti down)
    {B : Type} [LinearOrder B] (hw : OneSided B) (f : A → B) (hf : StrictMono f) :
    False := by
  rcases hw with hw | hw
  · exact (WellFounded.wellFounded_iff_no_descending_seq.mp hw).elim
      ⟨f ∘ down,fun n => hf (hd (Nat.lt_succ_self n))⟩
  · exact (WellFounded.wellFounded_iff_no_descending_seq.mp hw).elim
      ⟨f ∘ up,fun n => hf (hu (Nat.lt_succ_self n))⟩

/-- Covers infinite mixed orders such as omega + omega-star: the
quotient and individual convex blocks may use different orientations. -/
theorem P28_mixed_cut (up down : ℕ → A) (hu : StrictMono up) (hd : StrictAnti down)
    (q : A → J) (hs : Function.Surjective q) (hm : Monotone q)
    (hJ : OneSided J) (hF : ∀ j, OneSided {x : A // q x = j}) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  apply ConvexQuotient.P28_convex_quotient q ⟨(up 0).val,(up 0).property⟩ hs hm
  · rintro ⟨f,_,ho⟩
    exact no_mixed_embedding up down hu hd hJ f (fun {x y} h => (ho x y).mp h)
  · intro j
    rintro ⟨f,_,hj,ho⟩
    exact no_mixed_embedding up down hu hd (hF j) (fun x => ⟨f x,hj x⟩)
      (fun {x y} h => (ho x y).mp h)

#print axioms no_mixed_embedding
#print axioms P28_mixed_cut
end BranchCategory.MixedCuts

namespace RelationalCertificates.DenseExtension
open Set
variable {Y : Type*} [TopologicalSpace Y]

/-- The countable-center analogue of a P34 witness is impossible in a CCC space. -/
theorem ccc_double_cover (hc : ConePruning.CCC Y) (U : Set (Set Y)) (hU : OpenCover U) :
    ∃ D : Set Y, D.Countable ∧ ∀ x, ∃ d ∈ D, Comp (CoverRel U) (CoverRel U) x d := by
  classical
  let V := {O ∈ U | O.Nonempty}
  obtain ⟨M,hM,hd,hmax⟩ := OrderedCategory.maximal_disjoint V (fun _ h => h.2)
  have hm : M.Countable := hc M (fun O h => ⟨hU.1 _ (hM h).1,(hM h).2⟩) hd
  letI : Countable M := hm.to_subtype
  let pick (O : M) : Y := (hM O.property).2.choose
  refine ⟨range pick,countable_range _,?_⟩
  intro x
  obtain ⟨O,hO,hx⟩ := hU.2 x
  obtain ⟨P,hP,hi⟩ := hmax O ⟨hO,x,hx⟩
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp hi
  let p : M := ⟨P,hP⟩
  exact ⟨pick p,mem_range_self p,z,⟨O,hO,hx,hz⟩,P,(hM hP).1,hz',(hM hP).2.choose_spec⟩

#print axioms ccc_double_cover
end RelationalCertificates.DenseExtension


namespace BranchCategory.Extremal
open Set
variable {I : Type} [PartialOrder I]

def SamePred (a b : I) : Prop := ∀ t, t<a ↔ t<b

def Rightmost (L : I → I → Prop) (a : I) : Prop :=
  ∀ b, SamePred a b → ¬ L a b

def Good (L : I → I → Prop) (a : I) : Prop :=
  ∀ b ≤ a, Rightmost L b

theorem min_below (wf : WellFounded ((· < ·) : I → I → Prop))
    (P : I → Prop) (a : I) (ha : P a) :
    ∃ b ≤ a, P b ∧ ∀ c < b, ¬ P c := by
  induction a using wf.induction with
  | h a ih =>
    by_cases h : ∃ c < a, P c
    · obtain ⟨c,hc,hp⟩ := h
      obtain ⟨b,hbc,hb,hm⟩ := ih c hc hp
      exact ⟨b,hbc.trans hc.le,hb,hm⟩
    · exact ⟨a,le_rfl,ha,fun c hc hp => h ⟨c,hc,hp⟩⟩

theorem good_chain (L : I → I → Prop) (hT : OrderedTree I L)
    {a b : I} (ha : Good L a) (hb : Good L b) : Compatible a b := by
  by_contra hn
  obtain ⟨c,hca,hcb,hc⟩ := min_below hT.wf (fun x => ¬ x≤b) a (fun h => hn (Or.inl h))
  obtain ⟨d,hdb,hda,hd⟩ := min_below hT.wf (fun x => ¬ x≤a) b (fun h => hn (Or.inr h))
  have hs : Sibling c d := by
    refine ⟨fun h => hcb (h ▸ hdb),?_⟩
    intro t
    constructor
    · intro ht
      have htb : t≤b := not_not.mp (hc t ht)
      rcases hT.tree b t d htb hdb with h | h
      · exact lt_of_le_of_ne h (fun he => hda (he ▸ ht.le.trans hca))
      · exact False.elim (hda (h.trans (ht.le.trans hca)))
    · intro ht
      have hta : t≤a := not_not.mp (hd t ht)
      rcases hT.tree a t c hta hca with h | h
      · exact lt_of_le_of_ne h (fun he => hcb (he ▸ ht.le.trans hdb))
      · exact False.elim (hcb (h.trans (ht.le.trans hdb)))
  rcases hT.sibling_total c d hs with h | h
  · exact ha c hca d hs.2 h
  · exact hb d hdb c (fun t => (hs.2 t).symm) h

/-- Choosing a rightmost member of every sibling class creates a
maximal branch that has no lexicographically greater branch. -/
theorem rightmost_branch (L : I → I → Prop) (hT : OrderedTree I L)
    (hmax : ∀ a, ∃ b, SamePred a b ∧ Rightmost L b) :
    ∃ M : Set I, MaxChain M ∧ ∀ N : Set I, ¬ BranchLex L M N := by
  classical
  let M : Set I := {x | Good L x}
  refine ⟨M,⟨fun a ha b hb => good_chain L hT ha hb,?_⟩,?_⟩
  · intro a
    by_cases ha : Good L a
    · exact Or.inl ha
    · apply Or.inr
      obtain ⟨c,hca,hc,hm⟩ := min_below hT.wf (fun x => ¬ Good L x) a ha
      obtain ⟨b,hs,hb⟩ := hmax c
      have hgood : Good L b := by
        intro d hd
        by_cases he : d=b
        · simpa [he] using hb
        · have hdc : d<c := (hs d).mpr (lt_of_le_of_ne hd he)
          exact (not_not.mp (hm d hdc) : Good L d) d le_rfl
      have hne : c≠b := fun he => hc (he ▸ hgood)
      have hsb : Sibling c b := ⟨hne,hs⟩
      refine ⟨b,hgood,?_⟩
      rintro (hab | hba)
      · exact sibling_incompatible hsb (Or.inl (hca.trans hab))
      · exact sibling_incompatible hsb (hT.tree a c b hca hba)
  · rintro N ⟨a,ha,b,_,hs,hab⟩
    exact (show Good L a from ha) a le_rfl b hs.2 hab

theorem branch_rep_has_max (A : Set ℝ) (L : I → I → Prop)
    (h : OrderedRepresentation A I L)
    (hmax : ∀ a, ∃ b, SamePred a b ∧ Rightmost L b) :
    ∃ x : A, ∀ y : A, y.val ≤ x.val := by
  obtain ⟨hT,f,hord⟩ := h
  obtain ⟨M,hM,hno⟩ := rightmost_branch L hT hmax
  let x := f.symm ⟨M,hM⟩
  refine ⟨x,fun y => le_of_not_gt (fun hxy => ?_)⟩
  have hlex := (hord x y).mp hxy
  have he : f x=⟨M,hM⟩ := f.apply_symm_apply _
  rw [he] at hlex
  exact hno _ hlex

#print axioms min_below
#print axioms good_chain
#print axioms rightmost_branch
#print axioms branch_rep_has_max
end BranchCategory.Extremal


namespace BranchCategory.Extremal
open Set
variable {I : Type} [PartialOrder I]

/-- If A has order type omega, the no-sibling-copy constraint forces
a rightmost member in every sibling class. -/
theorem omega_forces_rightmost (A : Set ℝ) (L : I → I → Prop)
    (hT : OrderedTree I L) (hNo : NoSiblingCopy A L)
    (e : A ≃ ℕ) (he : ∀ x y : A, x.val<y.val ↔ e x<e y) :
    ∀ a : I, ∃ b, SamePred a b ∧ Rightmost L b := by
  classical
  intro a
  by_contra h
  let C := {b : I // SamePred a b}
  have hstep (b : C) : ∃ c : C, L b.val c.val := by
    by_contra hn
    apply h
    refine ⟨b.val,b.property,?_⟩
    intro c hc hl
    exact hn ⟨⟨c,fun t => (b.property t).trans (hc t)⟩,hl⟩
  choose next hn using hstep
  let g : ℕ → C := Nat.rec ⟨a,fun _ => Iff.rfl⟩ (fun _ b => next b)
  have hsucc (n : ℕ) : L (g n).val (g (n+1)).val := hn (g n)
  have hlt : ∀ n m : ℕ, n < m → L (g n).val (g m).val := by
    intro n m hnm
    induction m generalizing n with
    | zero => omega
    | succ m ih =>
      by_cases heq : n = m
      · subst n
        exact hsucc m
      · exact hT.trans _ _ _ (ih n (by omega)) (hsucc m)
  have hirr (x : I) : ¬ L x x := fun h => hT.asymm x x h h
  have hginj : Function.Injective (fun n => (g n).val) := by
    intro n m hnm
    rcases lt_trichotomy n m with h | h | h
    · have hh := hlt n m h
      change (g n).val = (g m).val at hnm
      rw [hnm] at hh
      exact False.elim (hirr _ hh)
    · exact h
    · have hh := hlt m n h
      change (g n).val = (g m).val at hnm
      rw [hnm] at hh
      exact False.elim (hirr _ hh)
  apply hNo
  let F (x : A) : I := (g (e x)).val
  refine ⟨F,hginj.comp e.injective,?_,?_⟩
  · intro x y hxy
    exact ⟨(hginj.comp e.injective).ne hxy,fun t =>
      ((g (e x)).property t).symm.trans ((g (e y)).property t)⟩
  · intro x y
    rw [he x y]
    constructor
    · exact hlt _ _
    · intro hl
      rcases lt_trichotomy (e x) (e y) with hr | hr | hr
      · exact hr
      · exfalso
        change L (g (e x)).val (g (e y)).val at hl
        rw [hr] at hl
        exact hirr _ hl
      · exact False.elim (hT.asymm _ _ hl (hlt _ _ hr))

theorem P28_omega_obstruction (A : Set ℝ) (L : I → I → Prop)
    (h : OrderedRepresentation A I L) (hNo : NoSiblingCopy A L)
    (e : A ≃ ℕ) (he : ∀ x y : A, x.val<y.val ↔ e x<e y) : False := by
  obtain ⟨x,hx⟩ := branch_rep_has_max A L h (omega_forces_rightmost A L h.1 hNo e he)
  let y := e.symm (e x+1)
  have hy : x.val<y.val := (he x y).mpr (by simp [y])
  exact not_lt_of_ge (hx y) hy

#print axioms omega_forces_rightmost
#print axioms P28_omega_obstruction
end BranchCategory.Extremal


namespace BranchCategory.Extremal
open Set
variable {I : Type} [PartialOrder I]

def Reverse (L : I → I → Prop) : I → I → Prop := fun a b => L b a

theorem reverse_tree (L : I → I → Prop) (hT : OrderedTree I L) :
    OrderedTree I (Reverse L) := by
  refine ⟨hT.wf,hT.tree,?_,?_,?_⟩
  · intro a b h
    exact hT.asymm b a h
  · intro a b h
    exact (hT.sibling_total a b h).symm
  · intro a b c hab hbc
    exact hT.trans c b a hbc hab

theorem reverse_lex (L : I → I → Prop) (M N : Set I) :
    BranchLex (Reverse L) M N ↔ BranchLex L N M := by
  constructor <;> rintro ⟨a,ha,b,hb,hs,hab⟩ <;>
    exact ⟨b,hb,a,ha,⟨hs.1.symm,fun t => (hs.2 t).symm⟩,hab⟩

/-- The nondegenerate ordered-tree representation is invariant under
reversing the represented order and all sibling orders simultaneously. -/
theorem reverse_rep (A B : Set ℝ) (L : I → I → Prop)
    (e : A ≃ B) (he : ∀ x y : A, x.val<y.val ↔ (e y).val<(e x).val)
    (h : OrderedRepresentation A I L) (hNo : NoSiblingCopy A L) :
    OrderedRepresentation B I (Reverse L) ∧ NoSiblingCopy B (Reverse L) := by
  obtain ⟨hT,f,hf⟩ := h
  constructor
  · refine ⟨reverse_tree L hT,e.symm.trans f,?_⟩
    intro x y
    change x.val<y.val ↔ BranchLex (Reverse L) (f (e.symm x)).val (f (e.symm y)).val
    rw [reverse_lex,← hf]
    simpa using (he (e.symm y) (e.symm x)).symm
  · rintro ⟨g,hg,hs,ho⟩
    apply hNo
    refine ⟨g ∘ e,hg.comp e.injective,fun x y hxy => hs (e x) (e y) (e.injective.ne hxy),?_⟩
    intro x y
    exact (he x y).trans (ho (e y) (e x))

noncomputable def negEquiv (A : Set ℝ) : A ≃ ((fun x : ℝ => -x) '' A) :=
  Equiv.ofBijective (fun x : A => ⟨-x.val,⟨x.val,x.property,rfl⟩⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      have he : -x.val = -y.val := congrArg Subtype.val h
      linarith
    · rintro ⟨b,a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩)

theorem P28_omegaStar_obstruction (A : Set ℝ) (L : I → I → Prop)
    (h : OrderedRepresentation A I L) (hNo : NoSiblingCopy A L)
    (e : A ≃ ℕ) (he : ∀ x y : A, x.val<y.val ↔ e y<e x) : False := by
  let B := (fun x : ℝ => -x) '' A
  let k : A ≃ B := negEquiv A
  have hk : ∀ x y : A, x.val<y.val ↔ (k y).val<(k x).val := by
    intro x y
    change x.val<y.val ↔ -y.val < -x.val
    exact neg_lt_neg_iff.symm
  obtain ⟨hB,hBn⟩ := reverse_rep A B L k hk h hNo
  let j := k.symm.trans e
  apply P28_omega_obstruction B (Reverse L) hB hBn j
  intro x y
  change x.val<y.val ↔ e (k.symm x)<e (k.symm y)
  rw [← he (k.symm y) (k.symm x)]
  simpa using (hk (k.symm y) (k.symm x)).symm

#print axioms reverse_tree
#print axioms reverse_lex
#print axioms reverse_rep
#print axioms P28_omegaStar_obstruction
end BranchCategory.Extremal


namespace FunctionCertificates
open Set
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Compact-family witnesses are upward closed on opens and compact
with respect to unions; consonance asks for a compact generator locally. -/
def CompactFamily (H : Set (Set X)) : Prop :=
  (∀ U ∈ H, IsOpen U) ∧
  (∀ U ∈ H, ∀ V, IsOpen V → U ⊆ V → V ∈ H) ∧
  ∀ C : Set (Set X), (∀ V ∈ C, IsOpen V) → ⋃₀ C ∈ H →
    ∃ F : Finset (Set X), (∀ V ∈ F, V ∈ C) ∧ ⋃₀ (↑F : Set (Set X)) ∈ H

def Consonant (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ U ∈ H,
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ V : Set X, IsOpen V → K ⊆ V → V ∈ H

/-- Local finite compact-open compression of each Isbell subbasic test. -/
def Compresses (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ W : Set Z, IsOpen W →
    ∀ f : X → Z, Continuous f → f ⁻¹' W ∈ H →
    ∃ F : Finset (Set X × Set Z),
      (∀ t ∈ F, IsCompact t.1 ∧ IsOpen t.2 ∧ MapsTo f t.1 t.2) ∧
      ∀ g : X → Z, Continuous g → (∀ t ∈ F, MapsTo g t.1 t.2) → g ⁻¹' W ∈ H

theorem consonant_compresses (h : Consonant X) : Compresses X Z := by
  classical
  intro H hH W hW f hf hmem
  obtain ⟨K,hK,hsub,hgen⟩ := h H hH _ hmem
  refine ⟨{(K,W)},?_,?_⟩
  · intro t ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨hK,hW,hsub⟩
  · intro g hg h
    exact hgen _ (hW.preimage hg) (h (K,W) (Finset.mem_singleton_self _))

noncomputable def indicator (p q : Z) (U : Set X) (x : X) : Z := by
  classical
  exact if x ∈ U then p else q

theorem indicator_cont (p q : Z) (hs : ∀ W : Set Z, IsOpen W → q∈W → p∈W)
    (U : Set X) (hU : IsOpen U) : Continuous (indicator p q U) := by
  classical
  apply continuous_def.mpr
  intro W hW
  by_cases hp : p∈W
  · by_cases hq : q∈W
    · have he : indicator p q U ⁻¹' W = univ := by
        ext x; by_cases hx : x∈U <;> simp [indicator,hx,hp,hq]
      rw [he]; exact isOpen_univ
    · have he : indicator p q U ⁻¹' W = U := by
        ext x; by_cases hx : x∈U <;> simp [indicator,hx,hp,hq]
      rw [he]; exact hU
  · have hq : q∉W := fun h => hp (hs W hW h)
    have he : indicator p q U ⁻¹' W = ∅ := by
      ext x; by_cases hx : x∈U <;> simp [indicator,hx,hp,hq]
    rw [he]; exact isOpen_empty

/-- Merge the compact witnesses of all tests that distinguish p from q.
The remaining tests are either automatic or constrain the compact set to empty. -/
theorem merge_indicator_tests (p q : Z) (hs : ∀ W : Set Z, IsOpen W → q∈W → p∈W)
    (U : Set X) (F : Finset (Set X × Set Z))
    (hF : ∀ t∈F, IsCompact t.1 ∧ IsOpen t.2 ∧ MapsTo (indicator p q U) t.1 t.2) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ V : Set X, K ⊆ V → ∀ t∈F, MapsTo (indicator p q V) t.1 t.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,isCompact_empty,empty_subset _,by simp⟩
  | @insert t F ht ih =>
    obtain ⟨K,hK,hKU,hKV⟩ := ih (fun s h => hF s (Finset.mem_insert_of_mem h))
    obtain ⟨hc,ho,hm⟩ := hF t (Finset.mem_insert_self _ _)
    by_cases hq : q∈t.2
    · refine ⟨K,hK,hKU,?_⟩
      intro V hV s hst
      rcases Finset.mem_insert.mp hst with he | hst
      · subst s
        intro x _
        by_cases hx : x∈V <;> simp [indicator,hx,hq,hs t.2 ho hq]
      · exact hKV V hV s hst
    · have htu : t.1 ⊆ U := by
        intro x hx
        apply Classical.byContradiction
        intro hn
        exact hq (by simpa [indicator,hn] using hm hx)
      refine ⟨K∪t.1,hK.union hc,union_subset hKU htu,?_⟩
      intro V hV s hst
      rcases Finset.mem_insert.mp hst with he | hst
      · subst s
        intro x hx
        have hxu := htu hx
        have hxv := hV (Or.inr hx)
        have hp : p∈t.2 := by simpa [indicator,hxu] using hm hx
        simpa [indicator,hxv] using hp
      · exact hKV V (fun x hx => hV (Or.inl hx)) s hst

/-- A target containing a Sierpinski subspace detects consonance.
This is an exact local-test equivalence, with no separation axioms on X. -/
theorem consonance_detector (p q : Z)
    (hs : ∀ W : Set Z, IsOpen W → q∈W → p∈W)
    (W : Set Z) (hW : IsOpen W) (hp : p∈W) (hq : q∉W) :
    Compresses X Z ↔ Consonant X := by
  classical
  have he (U : Set X) : indicator p q U ⁻¹' W = U := by
    ext x
    by_cases hx : x∈U <;> simp [indicator,hx,hp,hq]
  constructor
  · intro h H hH U hU
    have ho := hH.1 U hU
    obtain ⟨F,hF,hcomp⟩ := h H hH W hW (indicator p q U)
      (indicator_cont p q hs U ho) (by rwa [he])
    obtain ⟨K,hK,hKU,hall⟩ := merge_indicator_tests p q hs U F hF
    refine ⟨K,hK,hKU,?_⟩
    intro V hV hKV
    have hh := hcomp (indicator p q V) (indicator_cont p q hs V hV) (hall V hKV)
    rwa [he] at hh
  · exact consonant_compresses

#print axioms consonant_compresses
#print axioms indicator_cont
#print axioms merge_indicator_tests
#print axioms consonance_detector
end FunctionCertificates


namespace FunctionCertificates
open Set TopologicalSpace
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def coTest (K : Set X) (W : Set Z) : Set C(X,Z) :=
  {f | MapsTo f K W}

def isTest (H : Set (Set X)) (W : Set Z) : Set C(X,Z) :=
  {f | f ⁻¹' W ∈ H}

def coSubbase (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] :
    Set (Set C(X,Z)) :=
  {A | ∃ K W, IsCompact K ∧ IsOpen W ∧ A=coTest K W}

def isSubbase (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] :
    Set (Set C(X,Z)) :=
  {A | ∃ H W, CompactFamily H ∧ IsOpen W ∧ A=isTest H W}

def coTopology (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] :
    TopologicalSpace C(X,Z) := generateFrom (coSubbase X Z)

def isTopology (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] :
    TopologicalSpace C(X,Z) := generateFrom (isSubbase X Z)

def compactGenerator (K : Set X) : Set (Set X) :=
  {V | IsOpen V ∧ K ⊆ V}

theorem generator_compact (K : Set X) (hK : IsCompact K) :
    CompactFamily (compactGenerator K) := by
  classical
  refine ⟨fun V hV => hV.1,fun U hU V hV hUV => ⟨hV,hU.2.trans hUV⟩,?_⟩
  intro A hA hKA
  have hcov : K ⊆ ⋃ a : A, a.val := by
    intro x hx
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp (hKA.2 hx)
    exact mem_iUnion.mpr ⟨⟨V,hV⟩,hxV⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun a : A => a.val)
    (fun a => hA a.val a.property) hcov
  let T := F.image Subtype.val
  refine ⟨T,?_,?_,?_⟩
  · intro V hV
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hV
    exact a.property
  · apply isOpen_sUnion
    intro V hV
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hV
    exact hA a.val a.property
  · intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨haF,hxa⟩ := mem_iUnion.mp ha
    exact mem_sUnion.mpr ⟨a.val,Finset.mem_image.mpr ⟨a,haF,rfl⟩,hxa⟩

theorem is_finer_co : isTopology X Z ≤ coTopology X Z := by
  apply generateFrom_anti
  rintro A ⟨K,W,hK,hW,rfl⟩
  refine ⟨compactGenerator K,W,generator_compact K hK,hW,?_⟩
  ext f
  exact ⟨fun h => ⟨hW.preimage f.continuous,h⟩,fun h => h.2⟩

/-- Every open in the generated compact-open topology has a finite
certificate at each member. This is the missing topology bridge. -/
theorem co_open_certificate (A : Set C(X,Z)) (hA : @IsOpen _ (coTopology X Z) A)
    (f : C(X,Z)) (hf : f∈A) :
    ∃ F : Finset (Set X × Set Z),
      (∀ t∈F, IsCompact t.1 ∧ IsOpen t.2 ∧ MapsTo f t.1 t.2) ∧
      ∀ g : C(X,Z), (∀ t∈F, MapsTo g t.1 t.2) → g∈A := by
  classical
  change GenerateOpen (coSubbase X Z) A at hA
  induction hA with
  | basic A h =>
    obtain ⟨K,W,hK,hW,rfl⟩ := h
    refine ⟨{(K,W)},?_,?_⟩
    · intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      exact ⟨hK,hW,hf⟩
    · intro g hg
      exact hg (K,W) (Finset.mem_singleton_self _)
  | univ => exact ⟨∅,by simp,fun _ _ => mem_univ _⟩
  | inter U V hU hV ihU ihV =>
    obtain ⟨F,hF,hsubF⟩ := ihU hf.1
    obtain ⟨G,hG,hsubG⟩ := ihV hf.2
    refine ⟨F∪G,?_,?_⟩
    · intro t ht
      exact (Finset.mem_union.mp ht).elim (hF t) (hG t)
    · intro g hg
      exact ⟨hsubF g (fun t ht => hg t (Finset.mem_union.mpr (Or.inl ht))),
        hsubG g (fun t ht => hg t (Finset.mem_union.mpr (Or.inr ht)))⟩
  | sUnion B hB ih =>
    obtain ⟨U,hUB,hfU⟩ := mem_sUnion.mp hf
    obtain ⟨F,hF,hsub⟩ := ih U hUB hfU
    exact ⟨F,hF,fun g hg => mem_sUnion.mpr ⟨U,hUB,hsub g hg⟩⟩

theorem compresses_iff_topologies :
    Compresses X Z ↔ coTopology X Z = isTopology X Z := by
  classical
  constructor
  · intro h
    apply le_antisymm _ is_finer_co
    apply le_generateFrom_iff_subset_isOpen.mpr
    rintro A ⟨H,W,hH,hW,rfl⟩
    letI : TopologicalSpace C(X,Z) := coTopology X Z
    change IsOpen (isTest H W)
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    obtain ⟨F,hF,hsub⟩ := h H hH W hW f f.continuous hf
    let V : Set C(X,Z) := ⋂ t : F, coTest t.val.1 t.val.2
    have hV : IsOpen V := isOpen_iInter_of_finite (fun t : F =>
      isOpen_generateFrom_of_mem ⟨t.val.1,t.val.2,(hF t.val t.property).1,
        (hF t.val t.property).2.1,rfl⟩)
    have hfV : f∈V := mem_iInter.mpr (fun t : F => (hF t.val t.property).2.2)
    apply Filter.mem_of_superset (hV.mem_nhds hfV)
    intro g hg
    exact hsub g g.continuous (fun t ht => mem_iInter.mp hg ⟨t,ht⟩)
  · intro h H hH W hW f hf hmem
    let A : Set C(X,Z) := isTest H W
    have hA : @IsOpen _ (coTopology X Z) A := by
      rw [h]
      exact isOpen_generateFrom_of_mem ⟨H,W,hH,hW,rfl⟩
    obtain ⟨F,hF,hsub⟩ := co_open_certificate A hA ⟨f,hf⟩ hmem
    exact ⟨F,hF,fun g hg htest => hsub ⟨g,hg⟩ htest⟩

/-- Exact printed topology equality, not merely an auxiliary predicate. -/
theorem sierpinski_topology_detector (p q : Z)
    (hs : ∀ W : Set Z, IsOpen W → q∈W → p∈W)
    (W : Set Z) (hW : IsOpen W) (hp : p∈W) (hq : q∉W) :
    coTopology X Z = isTopology X Z ↔ Consonant X :=
  compresses_iff_topologies.symm.trans (consonance_detector p q hs W hW hp hq)

theorem consonance_all_targets (h : Consonant X) :
    coTopology X Z = isTopology X Z :=
  compresses_iff_topologies.mp (consonant_compresses h)

#print axioms generator_compact
#print axioms is_finer_co
#print axioms co_open_certificate
#print axioms compresses_iff_topologies
#print axioms sierpinski_topology_detector
#print axioms consonance_all_targets
end FunctionCertificates


namespace FunctionCertificates
open Set Topology TopologicalSpace

/-- Consonance is invariant in the required direction under passage
to an open embedded subspace. -/
theorem consonant_open_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (hY : Consonant Y) : Consonant X := by
  classical
  intro H hH U hU
  let L : Set (Set Y) := {V | IsOpen V ∧ j ⁻¹' V ∈ H}
  have hL : CompactFamily L := by
    refine ⟨fun V h => h.1,?_,?_⟩
    · intro V hV W hW hVW
      exact ⟨hW,hH.2.1 _ hV.2 _ (hW.preimage hj.continuous) (preimage_mono hVW)⟩
    · intro A hA hLA
      let B : Set (Set X) := (fun V : Set Y => j ⁻¹' V) '' A
      have hB : ∀ W∈B, IsOpen W := by
        rintro W ⟨V,hV,rfl⟩
        exact (hA V hV).preimage hj.continuous
      have he : ⋃₀ B = j ⁻¹' ⋃₀ A := by
        ext x
        constructor
        · rintro ⟨W,⟨V,hV,rfl⟩,hx⟩
          exact mem_sUnion.mpr ⟨V,hV,hx⟩
        · intro hx
          obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨j ⁻¹' V,⟨V,hV,rfl⟩,hxV⟩
      obtain ⟨F,hF,hFH⟩ := hH.2.2 B hB (he ▸ hLA.2)
      have hr (W : F) : ∃ V ∈ A, j ⁻¹' V = W.val := hF W.val W.property
      choose r hrA hre using hr
      let T : Finset (Set Y) := F.attach.image r
      refine ⟨T,?_,?_,?_⟩
      · intro V hV
        obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
        exact hrA W
      · apply isOpen_sUnion
        intro V hV
        obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
        exact hA _ (hrA W)
      · have he' : j ⁻¹' ⋃₀ (↑T : Set (Set Y)) = ⋃₀ (↑F : Set (Set X)) := by
          ext x
          constructor
          · intro hx
            obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
            obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
            exact mem_sUnion.mpr ⟨W.val,W.property,by rwa [← hre W]⟩
          · intro hx
            obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
            let w : F := ⟨W,hW⟩
            exact mem_sUnion.mpr ⟨r w,Finset.mem_image.mpr ⟨w,Finset.mem_attach _ _,rfl⟩,
              by change x∈j ⁻¹' r w; rw [hre w]; exact hxW⟩
        rw [he']
        exact hFH
  have hU' : j '' U ∈ L := by
    refine ⟨hj.isOpenMap _ (hH.1 U hU),?_⟩
    rwa [preimage_image_eq _ hj.injective]
  obtain ⟨K,hK,hKU,hgen⟩ := hY L hL _ hU'
  have hKr : K ⊆ range j := hKU.trans (image_subset_range _ _)
  refine ⟨j ⁻¹' K,hj.isInducing.isCompact_preimage' hK hKr,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hKU hx
    exact (hj.injective he) ▸ hy
  · intro V hV hKV
    have hsub : K ⊆ j '' V := by
      intro y hy
      obtain ⟨x,rfl⟩ := hKr hy
      exact ⟨x,hKV hy,rfl⟩
    have hmem := hgen _ (hj.isOpenMap _ hV) hsub
    have hpre := hmem.2
    rwa [preimage_image_eq _ hj.injective] at hpre

def SierpinskiPair (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∃ p q : Z, (∀ W : Set Z, IsOpen W → q∈W → p∈W) ∧
    ∃ W : Set Z, IsOpen W ∧ p∈W ∧ q∉W

/-- A space with a point whose sole open neighborhood is the whole
space cannot distinguish images into a target with symmetric specialization. -/
theorem generic_domain_compresses {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (b : X) (hb : ∀ U : Set X, IsOpen U → b∈U → U=univ)
    (hZ : ¬ SierpinskiPair Z) : Compresses X Z := by
  classical
  have hconstant (f : X → Z) (hf : Continuous f) (W : Set Z) (hW : IsOpen W) :
      ∀ x, f x∈W ↔ f b∈W := by
    intro x
    have hs : ∀ V : Set Z, IsOpen V → f b∈V → f x∈V := by
      intro V hV hv
      have he := hb (f ⁻¹' V) (hV.preimage hf) hv
      change x∈f ⁻¹' V
      rw [he]
      exact mem_univ x
    constructor
    · intro hx
      by_cases hn : f b∈W
      · exact hn
      · exact False.elim (hZ ⟨f x,f b,hs,W,hW,hx,hn⟩)
    · exact hs W hW
  intro H hH W hW f hf hmem
  by_cases h : f b∈W
  · refine ⟨{({b},W)},?_,?_⟩
    · intro t ht
      rcases Finset.mem_singleton.mp ht with rfl
      exact ⟨isCompact_singleton,hW,fun x hx => by simpa using
        (mem_singleton_iff.mp hx) ▸ h⟩
    · intro g hg hgtest
      have hgb : g b∈W := hgtest ({b},W) (Finset.mem_singleton_self _) (mem_singleton b)
      have he (k : X → Z) (hk : Continuous k) (hkb : k b∈W) : k ⁻¹' W = univ :=
        eq_univ_of_forall (fun x => (hconstant k hk W hW x).2 hkb)
      rw [he g hg hgb,← he f hf h]
      exact hmem
  · have he : f ⁻¹' W = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (h ((hconstant f hf W hW x).1 hx))
      · intro hx
        exact False.elim hx
    refine ⟨∅,by simp,?_⟩
    intro g hg _
    apply hH.2.1 ∅ (he ▸ hmem) _ (hW.preimage hg) (empty_subset _)

namespace GenericExtension
def Space (X : Type*) := Option X

def add {X : Type*} (x : X) : Space X := some x
def point {X : Type*} : Space X := none

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem add_inj : Function.Injective (@add X) := by
  intro x y h
  exact Option.some.inj h

instance : TopologicalSpace (Space X) where
  IsOpen U := IsOpen (add ⁻¹' U) ∧ (point∈U → U=univ)
  isOpen_univ := ⟨isOpen_univ,fun _ => rfl⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1,fun h => by rw [hU.2 h.1,hV.2 h.2,inter_self]⟩
  isOpen_sUnion A hA := by
    refine ⟨?_,?_⟩
    · have he : add ⁻¹' ⋃₀ A = ⋃ U : A, add ⁻¹' U.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
          exact mem_iUnion.mpr ⟨⟨U,hU⟩,hxU⟩
        · intro hx
          obtain ⟨U,hU⟩ := mem_iUnion.mp hx
          exact mem_sUnion.mpr ⟨U.val,U.property,hU⟩
      rw [he]
      exact isOpen_iUnion (fun U : A => (hA U.val U.property).1)
    · intro h
      obtain ⟨U,hU,hp⟩ := mem_sUnion.mp h
      have he := (hA U hU).2 hp
      exact eq_univ_of_forall (fun x => mem_sUnion.mpr ⟨U,hU,he ▸ mem_univ x⟩)

theorem generic (U : Set (Space X)) (hU : IsOpen U) (hp : point∈U) :
    U=univ := hU.2 hp

theorem add_embedding : IsOpenEmbedding (@add X) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr (fun U hU => hU.1)
  · exact add_inj
  · intro U hU
    refine ⟨?_,?_⟩
    · rwa [preimage_image_eq _ add_inj]
    · rintro ⟨x,_,hx⟩
      exact False.elim (Option.noConfusion hx)

end GenericExtension

universe detectorU

/-- Universal target detection is exactly existence of a Sierpinski pair,
provided one nonconsonant space is available (e.g. the classical Q example).
The negative direction uses no separation assumption on the domain. -/
theorem universal_detector_characterization {Z : Type*} [TopologicalSpace Z]
    {X : Type detectorU} [TopologicalSpace X] (hx : ¬ Consonant X) :
    (∀ (Y : Type detectorU) [TopologicalSpace Y],
      coTopology Y Z = isTopology Y Z → Consonant Y) ↔ SierpinskiPair Z := by
  classical
  constructor
  · intro h
    by_contra hn
    let Y := GenericExtension.Space X
    have hco : coTopology Y Z = isTopology Y Z :=
      compresses_iff_topologies.mp (generic_domain_compresses GenericExtension.point
        GenericExtension.generic hn)
    exact hx (consonant_open_embedding GenericExtension.add GenericExtension.add_embedding (h Y hco))
  · rintro ⟨p,q,hpq,W,hW,hp,hq⟩ Y _ hY
    exact (sierpinski_topology_detector p q hpq W hW hp hq).mp hY

#print axioms consonant_open_embedding
#print axioms generic_domain_compresses
#print axioms GenericExtension.add_embedding
#print axioms universal_detector_characterization
end FunctionCertificates


namespace BranchCategory.ConvexQuotient
open Set

/-- Order embeddings of a well-order into itself cannot move any point
strictly to the left. The induction uses the original well-founded order. -/
theorem monotone_self_ge {L : Type} [LinearOrder L]
    (hw : WellFounded ((· < ·) : L → L → Prop))
    (g : L → L) (hg : StrictMono g) : ∀ x, x ≤ g x := by
  intro x
  induction x using hw.induction with
  | h x ih =>
    by_contra hn
    have hlt : g x < x := lt_of_not_ge hn
    exact (not_lt_of_ge (ih (g x) hlt)) (hg hlt)

/-- All real well-orders of successor type with at least three points
admit the required nondegenerate representation: split off the last point.
This applies to infinite successor ordinals as well as finite orders. -/
theorem P28_wellorder_max (A : Set ℝ) (hw : WellFounded ((· < ·) : A → A → Prop))
    (m : A) (hm : ∀ x : A, x ≤ m)
    (a b c : A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  classical
  let q : A → Bool := fun x => decide (x=m)
  have hother : ∃ x : A, x≠m := by
    by_cases ha : a=m
    · exact ⟨b,fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a,ha⟩
  obtain ⟨d,hd⟩ := hother
  have hsurj : Function.Surjective q := by
    intro j
    cases j
    · exact ⟨d,by simp [q,hd]⟩
    · exact ⟨m,by simp [q]⟩
  have hmono : Monotone q := by
    intro x y hxy
    by_cases hx : x=m
    · have hy : y = m := le_antisymm (hm y) (by simpa only [hx] using hxy)
      simp [q,hx,hy]
    · simp [q,hx]
  apply P28_convex_quotient q ⟨m.val,m.property⟩ hsurj hmono
  · rintro ⟨g,hg,_⟩
    cases ha : g a <;> cases hb : g b <;> cases hc : g c <;>
      first
      | exact hab (hg (ha.trans hb.symm))
      | exact hac (hg (ha.trans hc.symm))
      | exact hbc (hg (hb.trans hc.symm))
  · intro j
    rintro ⟨g,hg,hq,ho⟩
    have hs : StrictMono g := fun x y h => (ho x y).mp h
    cases j
    · have hgm : g m=m := le_antisymm (hm (g m)) (monotone_self_ge hw g hs m)
      have hh := hq m
      simp [q,hgm] at hh
    · have hga : g a=m := by simpa [q] using hq a
      have hgb : g b=m := by simpa [q] using hq b
      exact hab (hg (hga.trans hgb.symm))

#print axioms monotone_self_ge
#print axioms P28_wellorder_max
end BranchCategory.ConvexQuotient


namespace BranchCategory.ConvexQuotient
open Set
set_option autoImplicit false
set_option warningAsError true

/-- Every bounded block of a well-order without a last point avoids
an order copy of the whole. Strict monotonicity, not proper inclusion,
is what supplies the obstruction. -/
theorem no_bounded_self_copy {A : Set ℝ}
    (hw : WellFounded ((· < ·) : A → A → Prop))
    (b x : A) (hx : b < x) :
    ¬ ∃ g : A → A, StrictMono g ∧ ∀ a, g a ≤ b := by
  rintro ⟨g,hg,hb⟩
  exact (not_lt_of_ge ((monotone_self_ge hw g hg x).trans (hb x))) hx

/-- A strict cofinal omega sequence gives an onto convex quotient.
If omega itself cannot contain A, the two-level certificate realizes A.
No tree-rank argument or assumption of termination is used. -/
theorem P28_cofinal_wellorder (A : Set ℝ)
    (hw : WellFounded ((· < ·) : A → A → Prop))
    (e : ℕ → A) (he : StrictMono e)
    (hco : ∀ x : A, ∃ n, x ≤ e n)
    (hNat : ¬ ∃ g : A → ℕ, Function.Injective g ∧
      ∀ x y, x.val < y.val ↔ g x < g y) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  classical
  let q : A → ℕ := fun x => Nat.find (hco x)
  have hq (x : A) : x ≤ e (q x) := Nat.find_spec (hco x)
  have hleast (x : A) (n : ℕ) (hn : x ≤ e n) : q x ≤ n :=
    Nat.find_min' (hco x) hn
  have hsurj : Function.Surjective q := by
    intro n
    refine ⟨e n,le_antisymm (hleast (e n) n le_rfl) ?_⟩
    by_contra hn
    exact (not_lt_of_ge (hq (e n))) (he (lt_of_not_ge hn))
  have hmono : Monotone q := by
    intro x y hxy
    exact hleast x (q y) (hxy.trans (hq y))
  apply P28_convex_quotient q ⟨(e 0).val,(e 0).property⟩ hsurj hmono hNat
  intro n
  rintro ⟨g,_,hg,ho⟩
  apply no_bounded_self_copy hw (e n) (e (n+1)) (he (Nat.lt_succ_self n))
  refine ⟨g,fun x y h => (ho x y).mp h,?_⟩
  intro x
  simpa only [hg x] using hq (g x)

/-- Countable orders without a maximum admit a strict cofinal sequence;
the enumeration is not assumed monotone. -/
theorem cofinal_sequence_of_enumeration {A : Set ℝ}
    (u : ℕ → A) (hu : Function.Surjective u)
    (hn : ∀ x : A, ∃ y : A, x < y) :
    ∃ e : ℕ → A, StrictMono e ∧ ∀ x : A, ∃ n, x ≤ e n := by
  classical
  let next (n : ℕ) (x : A) := Classical.choose (hn (max x (u n)))
  have hnext (n : ℕ) (x : A) : max x (u n) < next n x :=
    Classical.choose_spec (hn (max x (u n)))
  let e : ℕ → A := Nat.rec (u 0) (fun n x => next n x)
  refine ⟨e,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
  · change e n < next n (e n)
    exact lt_of_le_of_lt (le_max_left _ _) (hnext n (e n))
  · intro x
    obtain ⟨n,rfl⟩ := hu x
    refine ⟨n+1,?_⟩
    change u n ≤ next n (e n)
    exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hnext n (e n)))

theorem P28_enumerated_wellorder_no_max (A : Set ℝ)
    (hw : WellFounded ((· < ·) : A → A → Prop))
    (u : ℕ → A) (hu : Function.Surjective u)
    (hn : ∀ x : A, ∃ y : A, x < y)
    (hNat : ¬ ∃ g : A → ℕ, Function.Injective g ∧
      ∀ x y, x.val < y.val ↔ g x < g y) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L := by
  obtain ⟨e,he,hco⟩ := cofinal_sequence_of_enumeration u hu hn
  exact P28_cofinal_wellorder A hw e he hco hNat

#print axioms no_bounded_self_copy
#print axioms P28_cofinal_wellorder
#print axioms cofinal_sequence_of_enumeration
#print axioms P28_enumerated_wellorder_no_max
end BranchCategory.ConvexQuotient

namespace CommonQuotient
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {X : Type u} {Y : Type v} {K : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- Exact descent of saturated Gdelta observations by closed surjections.
Universally quantified fiber tests, not existential images of opens. -/
theorem closed_surjective_gdelta_iff (p : X → K) (hp : Continuous p)
    (hc : IsClosedMap p) (hs : Function.Surjective p) (D : Set K) :
    IsGδ (p ⁻¹' D) ↔ IsGδ D := by
  constructor
  · intro h
    obtain ⟨U,hU,hEq⟩ := CategoryWitness.gdelta_sequence (p ⁻¹' D) h
    let V (n : ℕ) : Set K := (p '' (U n)ᶜ)ᶜ
    have hV (n : ℕ) : IsOpen (V n) := (hc _ (hU n).isClosed_compl).isOpen_compl
    have hDV : D = ⋂ n, V n := by
      ext y
      constructor
      · intro hy
        apply mem_iInter.mpr
        intro n
        rintro ⟨x,hx,hxy⟩
        have hxD : x ∈ p ⁻¹' D := by simpa only [mem_preimage,hxy] using hy
        have hxU : x ∈ U n := mem_iInter.mp (hEq ▸ hxD) n
        exact hx hxU
      · intro hy
        obtain ⟨x,rfl⟩ := hs y
        have hx : x ∈ ⋂ n, U n := by
          apply mem_iInter.mpr
          intro n
          by_contra hnot
          exact (mem_iInter.mp hy n) ⟨x,hnot,rfl⟩
        change x ∈ p ⁻¹' D
        rw [hEq]
        exact hx
    rw [hDV]
    exact IsGδ.iInter (fun n => (hV n).isGδ)
  · exact CategoryWitness.gdelta_preimage p hp

/-- If two compact factors have a common Hausdorff quotient K, perfection
of their product forces a Gdelta diagonal on K. -/
theorem common_quotient_diagonal [CompactSpace X] [CompactSpace Y] [T2Space K]
    (f : X → K) (g : Y → K) (hf : Continuous f) (hg : Continuous g)
    (hsf : Function.Surjective f) (hsg : Function.Surjective g)
    (h : HereditaryCompression.Perfect (X × Y)) :
    IsGδ {z : K × K | z.1 = z.2} := by
  let p : X × Y → K × K := fun z => (f z.1,g z.2)
  have hp : Continuous p := (hf.comp continuous_fst).prodMk (hg.comp continuous_snd)
  have hc : IsClosedMap p := fun C hC => (hC.isCompact.image hp).isClosed
  have hs : Function.Surjective p := by
    intro z
    obtain ⟨x,hx⟩ := hsf z.1
    obtain ⟨y,hy⟩ := hsg z.2
    exact ⟨(x,y),Prod.ext hx hy⟩
  let D : Set (K × K) := {z | z.1=z.2}
  have hD : IsClosed (p ⁻¹' D) :=
    isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
  exact (closed_surjective_gdelta_iff p hp hc hs D).mp (h _ hD)

#print axioms closed_surjective_gdelta_iff
#print axioms common_quotient_diagonal
end CommonQuotient


namespace BranchCategory.WellOrderClassification
open Set
set_option autoImplicit false
set_option warningAsError true

def Representable (A : Set ℝ) : Prop :=
  ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
    OrderedRepresentation A I L ∧ NoSiblingCopy A L

def Two (A : Set ℝ) : Prop :=
  ∃ a b : A, a < b ∧ ∀ x : A, x = a ∨ x = b

def Omega (A : Set ℝ) : Prop :=
  ∃ e : A ≃ ℕ, ∀ x y : A, x.val < y.val ↔ e x < e y

def OmegaStar (A : Set ℝ) : Prop :=
  ∃ e : A ≃ ℕ, ∀ x y : A, x.val < y.val ↔ e y < e x

/-- Countability follows from disjoint rational successor gaps. -/
theorem countable_no_max (A : Set ℝ)
    (hw : WellFounded ((· < ·) : A → A → Prop))
    (hn : ∀ x : A, ∃ y : A, x < y) : Countable A := by
  classical
  let S (x : A) : Set A := {y | x < y}
  have hS (x : A) : (S x).Nonempty := hn x
  let s (x : A) : A := hw.min (S x) (hS x)
  have hlt (x : A) : x < s x := hw.min_mem (S x) (hS x)
  have hle (x y : A) (h : x < y) : s x ≤ y :=
    hw.min_le (show y ∈ S x from h)
  have hgap (x : A) : ∃ r : ℚ, x.val < (r : ℝ) ∧ (r : ℝ) < (s x).val :=
    exists_rat_btwn (show x.val < (s x).val from hlt x)
  choose r hr hr' using hgap
  have hinj : Function.Injective r := by
    intro x y h
    rcases lt_trichotomy x y with hxy | he | hyx
    · exfalso
      have hh : (s x).val ≤ y.val := hle x y hxy
      have h' := hr' x
      rw [h] at h'
      exact (not_lt_of_ge (hh.trans (hr y).le)) h'
    · exact he
    · exfalso
      have hh : (s y).val ≤ x.val := hle y x hyx
      have h' := hr' y
      rw [← h] at h'
      exact (not_lt_of_ge (hh.trans (hr x).le)) h'
  exact hinj.countable

/-- Any nonempty linear order without maximum which embeds into N has
order type omega; well-foundedness is not needed for this implication. -/
theorem omega_of_nat_embedding (A : Set ℝ) (ha : A.Nonempty)
    (hn : ∀ x : A, ∃ y : A, x < y)
    (g : A → ℕ) (hg : Function.Injective g)
    (ho : ∀ x y : A, x.val < y.val ↔ g x < g y) : Omega A := by
  classical
  letI : Nonempty A := ha.to_subtype
  let next (x : A) : A := Classical.choose (hn x)
  have hnext (x : A) : x < next x := Classical.choose_spec (hn x)
  let seq : ℕ → A := Nat.rec (Classical.choice inferInstance) (fun _ x => next x)
  have hseq : StrictMono seq := strictMono_nat_of_lt_succ (fun n => hnext (seq n))
  letI : Infinite A := Infinite.of_injective seq hseq.injective
  let k : A ≃ range g := Equiv.ofInjective g hg
  letI : Infinite (range g) := Infinite.of_injective k k.injective
  let j := Nat.Subtype.orderIsoOfNat (range g)
  let e : A ≃ ℕ := k.trans j.symm.toEquiv
  refine ⟨e,fun x y => ?_⟩
  change x.val < y.val ↔ j.symm (k x) < j.symm (k y)
  rw [j.symm.lt_iff_lt]
  exact ho x y

/-- The one-point case is represented by the empty tree, whose only
maximal chain is empty. For a nonempty tree this case is impossible. -/
theorem singleton_rep (A : Set ℝ) (a : A) (ha : ∀ x : A, x = a) :
    Representable A := by
  classical
  letI : PartialOrder Empty :=
    { le := fun _ _ => False
      le_refl := fun x => nomatch x
      le_trans := fun x => nomatch x
      le_antisymm := fun x => nomatch x }
  let L : Empty → Empty → Prop := fun _ _ => False
  have hT : OrderedTree Empty L := by
    refine ⟨⟨fun x => nomatch x⟩,?_,?_,?_,?_⟩
    · intro t; exact nomatch t
    · intro t; exact nomatch t
    · intro t; exact nomatch t
    · intro t; exact nomatch t
  have hm : MaxChain (∅ : Set Empty) := by
    constructor
    · intro t; exact nomatch t
    · intro t; exact nomatch t
  let m : {M : Set Empty // MaxChain M} := ⟨∅,hm⟩
  have hall (b : {M : Set Empty // MaxChain M}) : b = m := by
    apply Subtype.ext
    ext t
    exact nomatch t
  let f : A ≃ {M : Set Empty // MaxChain M} :=
    { toFun := fun _ => m, invFun := fun _ => a,
      left_inv := fun x => (ha x).symm, right_inv := fun b => (hall b).symm }
  refine ⟨Empty,inferInstance,L,⟨hT,f,?_⟩,?_⟩
  · intro x y
    constructor
    · intro h
      have hxy : x < y := h
      rw [ha x,ha y] at hxy
      exact (lt_irrefl a hxy).elim
    · rintro ⟨t,_,_⟩
      exact nomatch t
  · rintro ⟨g,_,_,_⟩
    exact nomatch g a

theorem singleton_no_nonempty_tree (A : Set ℝ) (a : A)
    (ha : ∀ x : A, x = a) {I : Type} [PartialOrder I] [Nonempty I]
    (L : I → I → Prop) (hT : OrderedTree I L) : ¬ NoSiblingCopy A L := by
  classical
  let i : I := Classical.choice inferInstance
  intro h
  apply h
  refine ⟨fun _ => i,fun x y _ => (ha x).trans (ha y).symm,?_,?_⟩
  · intro x y hn
    exact False.elim (hn ((ha x).trans (ha y).symm))
  · intro x y
    rw [ha x,ha y]
    exact ⟨fun hh => False.elim ((lt_irrefl a.val) hh),
      fun hh => False.elim (hT.asymm i i hh hh)⟩

theorem wellorder_classification (A : Set ℝ) (ha : A.Nonempty)
    (hw : WellFounded ((· < ·) : A → A → Prop)) :
    Representable A ↔ ¬ Two A ∧ ¬ Omega A := by
  classical
  constructor
  · rintro ⟨I,hI,L,hR,hN⟩
    letI := hI
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,hab,hall⟩
      exact FiniteCuts.two_point_obstruction a b hab hall L hR hN
    · rintro ⟨e,he⟩
      exact Extremal.P28_omega_obstruction A L hR hN e he
  · rintro ⟨hTwo,hOm⟩
    by_cases hm : ∃ m : A, ∀ x : A, x ≤ m
    · obtain ⟨m,hm⟩ := hm
      by_cases hsingle : ∀ x : A, x=m
      · exact singleton_rep A m hsingle
      · push_neg at hsingle
        obtain ⟨a,ha'⟩ := hsingle
        have ham : a < m := lt_of_le_of_ne (hm a) ha'
        have hthird : ∃ c : A, c ≠ a ∧ c ≠ m := by
          by_contra h
          push_neg at h
          exact hTwo ⟨a,m,ham,fun x => by
            by_cases hx : x=a
            · exact Or.inl hx
            · exact Or.inr (h x hx)⟩
        obtain ⟨c,hca,hcm⟩ := hthird
        exact ConvexQuotient.P28_wellorder_max A hw m hm a m c ha' hca.symm hcm.symm
    · push_neg at hm
      have hn : ∀ x : A, ∃ y : A, x < y := fun x => by
        obtain ⟨y,hy⟩ := hm x
        exact ⟨y,hy⟩
      letI : Countable A := countable_no_max A hw hn
      letI : Nonempty A := ha.to_subtype
      obtain ⟨u,hu⟩ := exists_surjective_nat A
      apply ConvexQuotient.P28_enumerated_wellorder_no_max A hw u hu hn
      rintro ⟨g,hg,ho⟩
      exact hOm (omega_of_nat_embedding A ha hn g hg ho)

/-- Representation and the two-point obstruction transport both ways
under order reversal. -/
theorem reverse_classification (A B : Set ℝ) (k : A ≃ B)
    (hk : ∀ x y : A, x.val < y.val ↔ (k y).val < (k x).val) :
    (Representable A ↔ Representable B) ∧
    (Two A ↔ Two B) ∧ (Omega A ↔ OmegaStar B) := by
  have hi (x y : B) : x.val < y.val ↔ (k.symm y).val < (k.symm x).val := by
    simpa using (hk (k.symm y) (k.symm x)).symm
  have transfer (X Y : Set ℝ) (e : X ≃ Y)
      (he : ∀ x y : X, x.val < y.val ↔ (e y).val < (e x).val) :
      Representable X → Representable Y := by
    rintro ⟨I,hI,L,hR,hN⟩
    letI := hI
    exact ⟨I,hI,Extremal.Reverse L,Extremal.reverse_rep X Y L e he hR hN⟩
  have two_transfer (X Y : Set ℝ) (e : X ≃ Y)
      (he : ∀ x y : X, x.val < y.val ↔ (e y).val < (e x).val) :
      Two X → Two Y := by
    rintro ⟨a,b,hab,hall⟩
    refine ⟨e b,e a,(he a b).mp hab,fun y => ?_⟩
    rcases hall (e.symm y) with h | h
    · exact Or.inr (by simpa using congrArg e h)
    · exact Or.inl (by simpa using congrArg e h)
  refine ⟨⟨transfer A B k hk,transfer B A k.symm hi⟩,
    ⟨two_transfer A B k hk,two_transfer B A k.symm hi⟩,?_⟩
  constructor
  · rintro ⟨e,he⟩
    exact ⟨k.symm.trans e,fun x y => (hi x y).trans (he (k.symm y) (k.symm x))⟩
  · rintro ⟨e,he⟩
    exact ⟨k.trans e,fun x y => (hk x y).trans (he (k y) (k x))⟩

theorem dual_wellorder_classification (A : Set ℝ) (ha : A.Nonempty)
    (hw : WellFounded ((· > ·) : A → A → Prop)) :
    Representable A ↔ ¬ Two A ∧ ¬ OmegaStar A := by
  let B := (fun x : ℝ => -x) '' A
  let k := Extremal.negEquiv A
  have hk (x y : A) : x.val < y.val ↔ (k y).val < (k x).val := by
    change x.val < y.val ↔ -y.val < -x.val
    exact neg_lt_neg_iff.symm
  have hi (x y : B) : x.val < y.val ↔ (k.symm y).val < (k.symm x).val := by
    simpa using (hk (k.symm y) (k.symm x)).symm
  have hb : B.Nonempty := ha.image _
  have hwb : WellFounded ((· < ·) : B → B → Prop) :=
    (InvImage.wf k.symm hw).mono (fun x y h => (hi x y).mp h)
  obtain ⟨hR,hT,hO⟩ := reverse_classification B A k.symm hi
  exact hR.symm.trans ((wellorder_classification B hb hwb).trans
    (and_congr (not_congr hT) (not_congr hO)))

#print axioms countable_no_max
#print axioms omega_of_nat_embedding
#print axioms singleton_rep
#print axioms singleton_no_nonempty_tree
#print axioms wellorder_classification
#print axioms reverse_classification
#print axioms dual_wellorder_classification
end BranchCategory.WellOrderClassification


namespace FunctionCertificates
open Set Topology
set_option autoImplicit false
set_option warningAsError true
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A basis of clopen sets, with no separation axiom required. -/
def ClopenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U,
    ∃ V : Set X, IsOpen V ∧ IsClosed V ∧ x ∈ V ∧ V ⊆ U

theorem finite_clopen_union (F : Finset (Set X))
    (hF : ∀ V∈F, IsOpen V ∧ IsClosed V) :
    IsOpen (⋃₀ (↑F : Set (Set X))) ∧ IsClosed (⋃₀ (↑F : Set (Set X))) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert V F hVF ih =>
    obtain ⟨ho,hc⟩ := ih (fun U h => hF U (Finset.mem_insert_of_mem h))
    obtain ⟨hVo,hVc⟩ := hF V (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert,sUnion_insert]
    exact ⟨hVo.union ho,hVc.union hc⟩

theorem clopen_family_member (hb : ClopenBasis X) (H : Set (Set X))
    (hH : CompactFamily H) (U : Set X) (hU : U∈H) :
    ∃ V : Set X, IsOpen V ∧ IsClosed V ∧ V ⊆ U ∧ V∈H := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ IsClosed V ∧ V⊆U}
  have he : ⋃₀ C = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      exact hV.2.2 hxV
    · intro x hx
      obtain ⟨V,ho,hc,hxV,hsub⟩ := hb U (hH.1 U hU) x hx
      exact mem_sUnion.mpr ⟨V,⟨ho,hc,hsub⟩,hxV⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 C (fun V hV => hV.1) (he.symm ▸ hU)
  obtain ⟨ho,hc⟩ := finite_clopen_union F (fun V hV => ⟨(hF V hV).1,(hF V hV).2.1⟩)
  refine ⟨⋃₀ (↑F : Set (Set X)),ho,hc,?_,hFH⟩
  intro x hx
  obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
  exact (hF V hV).2.2 hxV

theorem compact_clopen_neighborhood (hb : ClopenBasis X)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hsub : K⊆U) :
    ∃ V : Set X, IsOpen V ∧ IsClosed V ∧ K⊆V ∧ V⊆U := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ IsClosed V ∧ V⊆U}
  have hcov : K ⊆ ⋃ v : C, v.val := by
    intro x hx
    obtain ⟨V,ho,hc,hxV,hVU⟩ := hb U hU x (hsub hx)
    exact mem_iUnion.mpr ⟨⟨V,ho,hc,hVU⟩,hxV⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun v : C => v.val)
    (fun v => v.property.1) hcov
  let T : Finset (Set X) := F.image Subtype.val
  have hT (V : Set X) (hV : V∈T) : V∈C := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
    exact v.property
  obtain ⟨ho,hc⟩ := finite_clopen_union T (fun V hV => ⟨(hT V hV).1,(hT V hV).2.1⟩)
  refine ⟨⋃₀ (↑T : Set (Set X)),ho,hc,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hvF,hxv⟩ := mem_iUnion.mp hv
    exact mem_sUnion.mpr ⟨v.val,Finset.mem_image.mpr ⟨v,hvF,rfl⟩,hxv⟩
  · intro x hx
    obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
    exact (hT V hV).2.2 hxV

theorem clopen_indicator_cont (p q : Z) (V : Set X)
    (ho : IsOpen V) (hc : IsClosed V) : Continuous (indicator p q V) := by
  classical
  apply continuous_def.mpr
  intro W _
  by_cases hp : p∈W <;> by_cases hq : q∈W
  · have he : indicator p q V ⁻¹' W = univ := by
      ext x; by_cases hx : x∈V <;> simp [indicator,hx,hp,hq]
    rw [he]; exact isOpen_univ
  · have he : indicator p q V ⁻¹' W = V := by
      ext x; by_cases hx : x∈V <;> simp [indicator,hx,hp,hq]
    rwa [he]
  · have he : indicator p q V ⁻¹' W = Vᶜ := by
      ext x; by_cases hx : x∈V <;> simp [indicator,hx,hp,hq]
    rw [he]; exact hc.isOpen_compl
  · have he : indicator p q V ⁻¹' W = ∅ := by
      ext x; by_cases hx : x∈V <;> simp [indicator,hx,hp,hq]
    rw [he]; exact isOpen_empty

omit [TopologicalSpace Z] in
/-- Merge only the parts inside a closed V; any intermediate set D
between K and V agrees with V on every original compact test. -/
theorem clopen_merge (V : Set X) (hc : IsClosed V)
    (F : Finset (Set X × Set Z)) (hF : ∀ t∈F, IsCompact t.1) :
    ∃ K : Set X, IsCompact K ∧ K⊆V ∧
      ∀ t∈F, t.1∩V ⊆ K := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,isCompact_empty,empty_subset _,by simp⟩
  | @insert t F ht ih =>
    obtain ⟨K,hK,hKV,hall⟩ := ih (fun s hs => hF s (Finset.mem_insert_of_mem hs))
    refine ⟨K ∪ (t.1∩V),hK.union ((hF t (Finset.mem_insert_self _ _)).inter_right hc),
      union_subset hKV inter_subset_right,?_⟩
    intro s hs x hx
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Or.inr hx
    · exact Or.inl (hall s hs hx)

/-- P76: every target with an open distinguishing two points detects
consonance on domains with a clopen basis. No specialization condition. -/
theorem clopen_domain_detector (hb : ClopenBasis X) (p q : Z)
    (W : Set Z) (hW : IsOpen W) (hp : p∈W) (hq : q∉W) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  classical
  constructor
  · intro h
    have hcomp := compresses_iff_topologies.mpr h
    intro H hH U hU
    obtain ⟨V,hVo,hVc,hVU,hVH⟩ := clopen_family_member hb H hH U hU
    have he (D : Set X) : indicator p q D ⁻¹' W = D := by
      ext x; by_cases hx : x∈D <;> simp [indicator,hx,hp,hq]
    obtain ⟨F,hF,hall⟩ := hcomp H hH W hW (indicator p q V)
      (clopen_indicator_cont p q V hVo hVc) (by rwa [he])
    obtain ⟨K,hK,hKV,hmerge⟩ := clopen_merge V hVc F (fun t ht => (hF t ht).1)
    refine ⟨K,hK,hKV.trans hVU,?_⟩
    intro O hO hKO
    obtain ⟨D,hDo,hDc,hKD,hDsub⟩ := compact_clopen_neighborhood hb K (O∩V)
      hK (hO.inter hVo) (subset_inter hKO hKV)
    have htest : ∀ t∈F, MapsTo (indicator p q D) t.1 t.2 := by
      intro t ht x hx
      have h := (hF t ht).2.2 hx
      by_cases hxV : x∈V
      · have hxD : x∈D := hKD (hmerge t ht ⟨hx,hxV⟩)
        simpa [indicator,hxD,hxV] using h
      · have hxD : x∉D := fun hm => hxV (hDsub hm).2
        simpa [indicator,hxD,hxV] using h
    have hDH := hall (indicator p q D) (clopen_indicator_cont p q D hDo hDc) htest
    rw [he] at hDH
    exact hH.2.1 D hDH O hO (hDsub.trans inter_subset_left)
  · exact consonance_all_targets

#print axioms finite_clopen_union
#print axioms clopen_family_member
#print axioms compact_clopen_neighborhood
#print axioms clopen_indicator_cont
#print axioms clopen_merge
#print axioms clopen_domain_detector
end FunctionCertificates


namespace FunctionCertificates
open Set
set_option autoImplicit false
set_option warningAsError true
universe clopenU
variable {Z : Type*} [TopologicalSpace Z]

def DistinguishablePair (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∃ (p q : Z) (W : Set Z), IsOpen W ∧ p∈W ∧ q∉W

theorem no_pair_indiscrete (h : ¬ DistinguishablePair Z) :
    ∀ W : Set Z, IsOpen W → W=∅ ∨ W=univ := by
  classical
  intro W hW
  by_cases h0 : W=∅
  · exact Or.inl h0
  · right
    apply eq_univ_of_forall
    intro q
    by_contra hq
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h0
    exact h ⟨p,q,W,hW,hp,hq⟩

theorem indiscrete_compresses {X : Type*} [TopologicalSpace X]
    (h : ∀ W : Set Z, IsOpen W → W=∅ ∨ W=univ) : Compresses X Z := by
  intro H hH W hW f hf hmem
  refine ⟨∅,by simp,?_⟩
  intro g hg hgtest
  rcases h W hW with rfl | rfl
  · simpa only [preimage_empty] using hmem
  · simpa only [preimage_univ] using hmem

/-- Sharp universal classification over clopen-basis domains.
A known dissonant clopen-basis space (e.g. Q) witnesses necessity. -/
theorem clopen_universal_detector {X : Type clopenU} [TopologicalSpace X]
    (hb : ClopenBasis X) (hx : ¬ Consonant X) :
    (∀ (Y : Type clopenU) [TopologicalSpace Y], ClopenBasis Y →
      coTopology Y Z = isTopology Y Z → Consonant Y) ↔ DistinguishablePair Z := by
  classical
  constructor
  · intro h
    by_contra hn
    exact hx (h X hb (compresses_iff_topologies.mp
      (indiscrete_compresses (no_pair_indiscrete hn))))
  · rintro ⟨p,q,W,hW,hp,hq⟩ Y _ hY hEq
    exact (clopen_domain_detector hY p q W hW hp hq).mp hEq

#print axioms no_pair_indiscrete
#print axioms indiscrete_compresses
#print axioms clopen_universal_detector
end FunctionCertificates


namespace BranchCategory.FiniteMixedSums
open Set MixedCuts WellOrderClassification
set_option autoImplicit false
set_option warningAsError true

theorem mixed_sequences (A : Set ℝ) (h : ¬ OneSided A) :
    ∃ up down : ℕ → A, StrictMono up ∧ StrictAnti down := by
  classical
  have hlt : ¬ WellFounded ((· < ·) : A → A → Prop) := fun hw => h (Or.inl hw)
  have hgt : ¬ WellFounded ((· > ·) : A → A → Prop) := fun hw => h (Or.inr hw)
  rw [WellFounded.wellFounded_iff_no_descending_seq] at hlt hgt
  obtain ⟨⟨down,hd⟩⟩ := not_isEmpty_iff.mp hlt
  obtain ⟨⟨up,hu⟩⟩ := not_isEmpty_iff.mp hgt
  exact ⟨up,down,strictMono_nat_of_lt_succ hu,strictAnti_nat_of_succ_lt hd⟩

theorem mixed_quotient_obstructions (A : Set ℝ) (h : ¬ OneSided A)
    {J : Type} [LinearOrder J] (q : A → J) (hJ : OneSided J)
    (hF : ∀ j, OneSided {x : A // q x = j}) :
    ¬ ConvexQuotient.EmbedsIndex A J ∧
      ∀ j, ¬ ConvexQuotient.EmbedsFiber q j := by
  obtain ⟨up,down,hu,hd⟩ := mixed_sequences A h
  constructor
  · rintro ⟨g,_,hg⟩
    exact no_mixed_embedding up down hu hd hJ g (fun {x y} hxy => (hg x y).mp hxy)
  · intro j
    rintro ⟨g,_,hq,hg⟩
    exact no_mixed_embedding up down hu hd (hF j) (fun x => ⟨g x,hq x⟩)
      (fun {x y} hxy => (hg x y).mp hxy)

theorem P28_mixed_onesided_sum (A : Set ℝ) (ha : A.Nonempty)
    (h : ¬ OneSided A) {J : Type} [LinearOrder J]
    (q : A → J) (hs : Function.Surjective q) (hm : Monotone q)
    (hJ : OneSided J) (hF : ∀ j, OneSided {x : A // q x = j}) :
    Representable A := by
  obtain ⟨hindex,hfiber⟩ := mixed_quotient_obstructions A h q hJ hF
  exact ConvexQuotient.P28_convex_quotient q ha hs hm hindex hfiber

theorem P28_finite_onesided_classification (A : Set ℝ) (ha : A.Nonempty)
    (n : ℕ) (q : A → Fin (n+1)) (hs : Function.Surjective q) (hm : Monotone q)
    (hF : ∀ j, OneSided {x : A // q x = j}) :
    Representable A ↔ ¬ Two A ∧ ¬ Omega A ∧ ¬ OmegaStar A := by
  classical
  constructor
  · rintro ⟨I,hI,L,hR,hN⟩
    letI := hI
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b,hab,hall⟩
      exact FiniteCuts.two_point_obstruction a b hab hall L hR hN
    · rintro ⟨e,he⟩
      exact Extremal.P28_omega_obstruction A L hR hN e he
    · rintro ⟨e,he⟩
      exact Extremal.P28_omegaStar_obstruction A L hR hN e he
  · rintro ⟨hTwo,hOm,hOms⟩
    by_cases h : OneSided A
    · rcases h with hw | hw
      · exact (wellorder_classification A ha hw).mpr ⟨hTwo,hOm⟩
      · exact (dual_wellorder_classification A ha hw).mpr ⟨hTwo,hOms⟩
    · exact P28_mixed_onesided_sum A ha h q hs hm (Or.inl (InvImage.wf Fin.val Nat.lt_wfRel.wf)) hF

theorem P28_two_opposite_blocks (A : Set ℝ) (q : A → Fin 2)
    (hs : Function.Surjective q) (hm : Monotone q)
    (h0 : WellFounded ((· < ·) : {x : A // q x = 0} → {x : A // q x = 0} → Prop))
    (h1 : WellFounded ((· > ·) : {x : A // q x = 1} → {x : A // q x = 1} → Prop))
    (h : ¬ OneSided A) : Representable A := by
  obtain ⟨a,_⟩ := hs 0
  apply P28_mixed_onesided_sum A ⟨a.val,a.property⟩ h q hs hm
    (Or.inl (InvImage.wf Fin.val Nat.lt_wfRel.wf))
  intro j
  fin_cases j
  · exact Or.inl h0
  · exact Or.inr h1

#print axioms mixed_sequences
#print axioms mixed_quotient_obstructions
#print axioms P28_mixed_onesided_sum
#print axioms P28_finite_onesided_classification
#print axioms P28_two_opposite_blocks
end BranchCategory.FiniteMixedSums


namespace BranchCategory.FiniteMixedSums
open Set MixedCuts WellOrderClassification
set_option autoImplicit false
set_option warningAsError true

/-- Every tree element lies in a maximal chain. The choice is made
independently of any ordering of sibling nodes. -/
theorem chain_through {I : Type} [PartialOrder I] (t : I) :
    ∃ M : Set I, MaxChain M ∧ t ∈ M := by
  classical
  let T : Set (Set I) := {M | t∈M ∧ ∀ a∈M, ∀ b∈M, Compatible a b}
  have hc : ∀ C ⊆ T, IsChain (fun a b : Set I => a ⊆ b) C →
      ∃ B∈T, ∀ A∈C, A⊆B := by
    intro C hC hchain
    by_cases hne : C.Nonempty
    · obtain ⟨M,hM⟩ := hne
      refine ⟨⋃₀ C,⟨mem_sUnion.mpr ⟨M,hM,(hC hM).1⟩,?_⟩,
        fun A hA => subset_sUnion_of_mem hA⟩
      intro a ha b hb
      obtain ⟨P,hP,haP⟩ := mem_sUnion.mp ha
      obtain ⟨Q,hQ,hbQ⟩ := mem_sUnion.mp hb
      by_cases he : P=Q
      · exact (hC hP).2 a haP b (he.symm ▸ hbQ)
      · rcases hchain hP hQ he with hp | hq
        · exact (hC hQ).2 a (hp haP) b hbQ
        · exact (hC hP).2 a haP b (hq hbQ)
    · refine ⟨{t},⟨mem_singleton _,?_⟩,?_⟩
      · intro a ha b hb
        rw [mem_singleton_iff.mp ha,mem_singleton_iff.mp hb]
        exact Or.inl le_rfl
      · intro A hA
        exact False.elim (hne ⟨A,hA⟩)
  obtain ⟨M,hM⟩ := zorn_subset T hc
  refine ⟨M,⟨hM.1.2,?_⟩,hM.1.1⟩
  intro a
  by_cases ha : a∈M
  · exact Or.inl ha
  · right
    by_contra hn
    push_neg at hn
    have hI : insert a M ∈ T := by
      refine ⟨mem_insert_of_mem _ hM.1.1,?_⟩
      intro b hb c hc
      rcases mem_insert_iff.mp hb with he | hb'
      · rcases mem_insert_iff.mp hc with he' | hc'
        · rw [he,he']; exact Or.inl le_rfl
        · rw [he]; exact hn c hc'
      · rcases mem_insert_iff.mp hc with he' | hc'
        · rw [he']; exact (hn b hb').symm
        · exact hM.1.2 b hb' c hc'
    exact ha (hM.2 hI (subset_insert _ _) (mem_insert _ _))

/-- A sibling copy of the mixed whole in any local representation
would give a strictly monotone map into its branch order. -/
theorem local_nodes_avoid_mixed (A : Set ℝ) (h : ¬ OneSided A)
    {B : Type} [LinearOrder B] (hb : OneSided B)
    {I : Type} [PartialOrder I] (L : I → I → Prop)
    (f : B ≃ {M : Set I // MaxChain M})
    (ho : ∀ x y : B, x<y ↔ BranchLex L (f x).val (f y).val) :
    NoSiblingCopy A L := by
  classical
  rintro ⟨g,_,hs,hg⟩
  choose M hM hmem using fun x : A => chain_through (g x)
  let k (x : A) : B := f.symm ⟨M x,hM x⟩
  have hk : StrictMono k := by
    intro x y hxy
    apply (ho _ _).mpr
    have he (z : A) : f (k z) = ⟨M z,hM z⟩ := f.apply_symm_apply _
    rw [he x,he y]
    exact ⟨g x,hmem x,g y,hmem y,hs x y (ne_of_lt hxy),(hg x y).mp hxy⟩
  obtain ⟨up,down,hu,hd⟩ := mixed_sequences A h
  exact no_mixed_embedding up down hu hd hb k hk

/-- Grafting is valid even if the local representation is degenerate
relative to its own block (e.g. omega or a two-element block).
The forbidden order is always the entire mixed order A. -/
theorem P28_mixed_graft (A : Set ℝ) (ha : A.Nonempty) (h : ¬ OneSided A)
    {J : Type} [LinearOrder J] (q : A → J) (hm : Monotone q)
    (hJ : OneSided J) (hF : ∀ j, OneSided {x : A // q x = j})
    {K : J → Type} [∀ j, PartialOrder (K j)]
    (L : ∀ j, K j → K j → Prop)
    (hT : ∀ j, OrderedTree (K j) (L j))
    (f : ∀ j, Graft.Fiber q j ≃ {M : Set (K j) // MaxChain M})
    (hord : ∀ j (x y : Graft.Fiber q j), x.val.val<y.val.val ↔
      BranchLex (L j) (f j x).val (f j y).val) : Representable A := by
  obtain ⟨hi,_⟩ := mixed_quotient_obstructions A h q hJ hF
  apply Graft.P28_graft q ha hm L hT f hord hi
  intro j
  exact local_nodes_avoid_mixed A h (hF j) (L j) (f j) (hord j)

#print axioms chain_through
#print axioms local_nodes_avoid_mixed
#print axioms P28_mixed_graft
end BranchCategory.FiniteMixedSums

namespace ClopenObservation
open Set Topology TopologicalSpace FunctionCertificates
set_option autoImplicit false
set_option warningAsError true
universe u
variable (X : Type u) [TopologicalSpace X]

def Clopens := {U : Set X // IsOpen U ∧ IsClosed U}

noncomputable def code (x : X) (U : Clopens X) : Bool := indicator true false U.val x

theorem code_cont : Continuous (code X) :=
  continuous_pi (fun U => clopen_indicator_cont true false U.val U.property.1 U.property.2)

def Image := range (code X)

noncomputable def projection (x : X) : Image X := ⟨code X x,mem_range_self x⟩

theorem projection_cont : Continuous (projection X) :=
  (code_cont X).subtype_mk _

theorem projection_onto : Function.Surjective (projection X) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

/-- A compact second-countable space has only countably many clopens.
Each is a finite union of members of one countable basis. -/
theorem clopens_countable [CompactSpace X] [SecondCountableTopology X] :
    Countable (Clopens X) := by
  classical
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis X
  letI : Countable B := hB.to_subtype
  let F (T : Finset B) : Set X := ⋃ b∈T, (b : Set X)
  have hcover (U : Clopens X) : U.val ∈ range F := by
    let C := {b : B | b.val⊆U.val}
    have hcov : U.val⊆⋃ b : C, b.val.val := by
      intro x hx
      obtain ⟨V,hVB,hxV,hVU⟩ := hb.exists_subset_of_mem_open hx U.property.1
      exact mem_iUnion.mpr ⟨⟨⟨V,hVB⟩,hVU⟩,hxV⟩
    obtain ⟨T,hT⟩ := U.property.2.isCompact.elim_finite_subcover
      (fun b : C => b.val.val) (fun b => hb.isOpen b.val.property) hcov
    refine ⟨T.image Subtype.val,?_⟩
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b,hb'⟩ := mem_iUnion.mp hx
      obtain ⟨hbT,hxb⟩ := mem_iUnion.mp hb'
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hbT
      exact c.property hxb
    · intro x hx
      obtain ⟨b,hb'⟩ := mem_iUnion.mp (hT hx)
      obtain ⟨hbT,hxb⟩ := mem_iUnion.mp hb'
      exact mem_iUnion.mpr ⟨b.val,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨b,hbT,rfl⟩,hxb⟩⟩
  letI : Countable (range F) := (Set.countable_range F).to_subtype
  exact (show Function.Injective (fun U : Clopens X => (⟨U.val,hcover U⟩ : range F)) from
    fun U V h => Subtype.ext (congrArg (fun z : range F => z.val) h)).countable

/-- The binary observation image has precisely the original clopens
as pullbacks of its coordinate clopens. -/
theorem coordinate_clopen (U : Clopens X) :
    ∃ V : Clopens (Image X), projection X ⁻¹' V.val=U.val := by
  classical
  let g : Image X → Bool := fun y => y.val U
  have hg : Continuous g := (continuous_apply U).comp continuous_subtype_val
  let V : Set (Image X) := g ⁻¹' {true}
  refine ⟨⟨V,(isOpen_discrete _).preimage hg,(isClosed_discrete _).preimage hg⟩,?_⟩
  ext x
  change indicator true false U.val x ∈ ({true} : Set Bool) ↔ x∈U.val
  by_cases hx : x∈U.val <;> simp [FunctionCertificates.indicator,hx]

/-- Exact P374 witness reformulation at the observation-image level.
Second countability of the image is equivalent to countability of clopens. -/
theorem clopens_iff_image_secondCountable [CompactSpace X] :
    Countable (Clopens X) ↔ SecondCountableTopology (Image X) := by
  classical
  constructor
  · intro h
    letI : Countable (Clopens X) := h
    infer_instance
  · intro h
    letI : SecondCountableTopology (Image X) := h
    letI : CompactSpace (Image X) :=
      isCompact_iff_compactSpace.mp (isCompact_range (code_cont X))
    letI : Countable (Clopens (Image X)) := clopens_countable (Image X)
    choose V hV using coordinate_clopen X
    have hi : Function.Injective V := by
      intro U W he
      apply Subtype.ext
      rw [← hV U,← hV W,he]
    exact hi.countable

#print axioms code_cont
#print axioms projection_onto
#print axioms clopens_countable
#print axioms coordinate_clopen
#print axioms clopens_iff_image_secondCountable
end ClopenObservation


namespace FunctionCertificates
open Set Topology
set_option autoImplicit false
set_option warningAsError true
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Closed support and a plateau equal to one, both subordinate to U. -/
structure Plateau (U V : Set X) where
  f : X → ℝ
  C : Set X
  cont : Continuous f
  closedC : IsClosed C
  sub : C ⊆ U
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  one : ∀ x∈V, f x = 1
  zero : ∀ x∉C, f x = 0

noncomputable def Plateau.empty (U : Set X) : Plateau U ∅ :=
  ⟨fun _ => 0,∅,continuous_const,isClosed_empty,empty_subset _,by simp,by simp,by simp⟩

noncomputable def Plateau.union {U V W : Set X}
    (a : Plateau U V) (b : Plateau U W) : Plateau U (V∪W) where
  f x := max (a.f x) (b.f x)
  C := a.C ∪ b.C
  cont := a.cont.max b.cont
  closedC := a.closedC.union b.closedC
  sub := union_subset a.sub b.sub
  bounds x := ⟨le_trans (a.bounds x).1 (le_max_left _ _),max_le (a.bounds x).2 (b.bounds x).2⟩
  one x hx := by
    rcases hx with hx | hx
    · rw [a.one x hx,max_eq_left (b.bounds x).2]
    · rw [b.one x hx,max_eq_right (a.bounds x).2]
  zero x hx := by
    rw [a.zero x (fun h => hx (Or.inl h)),b.zero x (fun h => hx (Or.inr h)),max_self]

theorem point_plateau [CompletelyRegularSpace X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x∈U) :
    ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆U ∧ Nonempty (Plateau U V) := by
  obtain ⟨g,hg,hgx,hg1⟩ := CompletelyRegularSpace.completely_regular x Uᶜ
    hU.isClosed_compl (by simpa using hx)
  let r (y : X) : ℝ := (g y).val
  have hr : Continuous r := continuous_subtype_val.comp hg
  have hrx : r x=0 := congrArg Subtype.val hgx
  have hr1 (y : X) (hy : y∉U) : r y=1 := congrArg Subtype.val (hg1 hy)
  let V : Set X := {y | r y < 1/4}
  let C : Set X := {y | r y ≤ 1/2}
  have hC : C⊆U := by
    intro y hy
    by_contra hn
    change r y ≤ 1/2 at hy
    rw [hr1 y hn] at hy
    norm_num at hy
  refine ⟨V,isOpen_lt hr continuous_const,by change r x < 1/4; rw [hrx]; norm_num,
    fun y hy => hC (show r y ≤ 1/2 from le_trans (le_of_lt (show r y < 1/4 from hy)) (by norm_num)),?_⟩
  refine ⟨⟨fun y => max 0 (min 1 (2-4*r y)),C,?_,isClosed_le hr continuous_const,hC,?_,?_,?_⟩⟩
  · exact continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul hr)))
  · intro y
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · intro y hy
    change r y < 1/4 at hy
    change max (0:ℝ) (min 1 (2-4*r y)) = 1
    rw [min_eq_left (by linarith : (1:ℝ) ≤ 2-4*r y),max_eq_right (by norm_num : (0:ℝ)≤1)]
  · intro y hy
    change ¬ r y ≤ 1/2 at hy
    have hh : 2-4*r y ≤ 0 := by linarith [lt_of_not_ge hy]
    change max (0:ℝ) (min 1 (2-4*r y)) = 0
    rw [min_eq_right (hh.trans (by norm_num : (0:ℝ) ≤ 1)),max_eq_left hh]

theorem finite_plateau (U : Set X) (F : Finset (Set X))
    (hF : ∀ V∈F, Nonempty (Plateau U V)) :
    Nonempty (Plateau U (⋃₀ (↑F : Set (Set X)))) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (show Nonempty (Plateau U ∅) from ⟨Plateau.empty U⟩)
  | @insert V F hVF ih =>
    obtain ⟨a⟩ := hF V (Finset.mem_insert_self _ _)
    obtain ⟨b⟩ := ih (fun W hW => hF W (Finset.mem_insert_of_mem hW))
    rw [Finset.coe_insert,sUnion_insert]
    exact ⟨a.union b⟩

theorem family_plateau [CompletelyRegularSpace X] (H : Set (Set X))
    (hH : CompactFamily H) (U : Set X) (hU : U∈H) :
    ∃ V∈H, Nonempty (Plateau U V) := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ V⊆U ∧ Nonempty (Plateau U V)}
  have he : ⋃₀ C = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      exact hV.2.1 hxV
    · intro x hx
      obtain ⟨V,ho,hxV,hVU,hP⟩ := point_plateau U (hH.1 U hU) x hx
      exact mem_sUnion.mpr ⟨V,⟨ho,hVU,hP⟩,hxV⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 C (fun V hV => hV.1) (he.symm ▸ hU)
  exact ⟨_,hFH,finite_plateau U F (fun V hV => (hF V hV).2.2)⟩

theorem compact_plateau [CompletelyRegularSpace X] (K U : Set X)
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K⊆U) :
    ∃ f : X→ℝ, Continuous f ∧ (∀ x∈K, f x=1) ∧ (∀ x∉U, f x=0) := by
  classical
  let C : Set (Set X) := {V | IsOpen V ∧ V⊆U ∧ Nonempty (Plateau U V)}
  have hc : K⊆⋃ v : C, v.val := by
    intro x hx
    obtain ⟨V,ho,hxV,hVU,hP⟩ := point_plateau U hU x (hsub hx)
    exact mem_iUnion.mpr ⟨⟨V,ho,hVU,hP⟩,hxV⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun v : C => v.val)
    (fun v => v.property.1) hc
  let T := F.image Subtype.val
  obtain ⟨P⟩ := finite_plateau U T (fun V hV => by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
    exact v.property.2.2)
  refine ⟨P.f,P.cont,?_,fun x hx => P.zero x (fun h => hx (P.sub h))⟩
  intro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hvF,hxv⟩ := mem_iUnion.mp hv
  exact P.one x (mem_sUnion.mpr ⟨v.val,Finset.mem_image.mpr ⟨v,hvF,rfl⟩,hxv⟩)

/-- Continuous scalar masks replace clopen indicators. The target path
may be noninjective; only its two endpoint observations must differ. -/
theorem path_domain_detector [CompletelyRegularSpace X]
    (gamma : ℝ → Z) (hg : Continuous gamma)
    (W : Set Z) (hW : IsOpen W) (h1 : gamma 1∈W) (h0 : gamma 0∉W) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  classical
  constructor
  · intro h
    have hcomp := compresses_iff_topologies.mpr h
    intro H hH U hU
    obtain ⟨V,hVH,⟨P⟩⟩ := family_plateau H hH U hU
    have hmem : (gamma ∘ P.f) ⁻¹' W ∈ H :=
      hH.2.1 V hVH _ (hW.preimage (hg.comp P.cont)) (fun x hx => by
        change gamma (P.f x)∈W
        rwa [P.one x hx])
    obtain ⟨F,hF,hall⟩ := hcomp H hH W hW (gamma ∘ P.f) (hg.comp P.cont) hmem
    obtain ⟨K,hK,hKC,hmerge⟩ := clopen_merge P.C P.closedC F (fun t ht => (hF t ht).1)
    refine ⟨K,hK,hKC.trans P.sub,?_⟩
    intro O hO hKO
    obtain ⟨g,hg',hg1,hg0⟩ := compact_plateau K O hK hO hKO
    let k : X→Z := gamma ∘ (fun x => P.f x*g x)
    have hk : Continuous k := hg.comp (P.cont.mul hg')
    have htest : ∀ t∈F, MapsTo k t.1 t.2 := by
      intro t ht x hx
      have he : k x = gamma (P.f x) := by
        change gamma (P.f x*g x)=gamma (P.f x)
        by_cases hc : x∈P.C
        · rw [hg1 x (hmerge t ht ⟨hx,hc⟩),mul_one]
        · rw [P.zero x hc,zero_mul]
      rw [he]
      exact (hF t ht).2.2 hx
    have hKH := hall k hk htest
    apply hH.2.1 _ hKH O hO
    intro x hx
    by_contra hn
    change gamma (P.f x*g x)∈W at hx
    rw [hg0 x hn,mul_zero] at hx
    exact h0 hx
  · exact consonance_all_targets

#print axioms point_plateau
#print axioms finite_plateau
#print axioms family_plateau
#print axioms compact_plateau
#print axioms path_domain_detector
end FunctionCertificates


namespace BranchCategory.ScatteredCertificates
open Set MixedCuts WellOrderClassification FiniteMixedSums
set_option autoImplicit false
set_option warningAsError true

/-- Any suborder of the integers is a sum of at most two one-sided orders. -/
theorem int_suborder_positive (A : Set ℝ) (ha : A.Nonempty)
    (f : A → ℤ) (hf : StrictMono f)
    (hTwo : ¬ Two A) (hOm : ¬ Omega A) (hOms : ¬ OmegaStar A) :
    Representable A := by
  classical
  by_cases h : OneSided A
  · rcases h with hw | hw
    · exact (wellorder_classification A ha hw).mpr ⟨hTwo,hOm⟩
    · exact (dual_wellorder_classification A ha hw).mpr ⟨hTwo,hOms⟩
  let q0 (x : A) : Fin 2 := if f x < 0 then 0 else 1
  let J := range q0
  let q (x : A) : J := ⟨q0 x,mem_range_self x⟩
  have hs : Function.Surjective q := by
    rintro ⟨j,x,rfl⟩
    exact ⟨x,rfl⟩
  have hm : Monotone q := by
    intro x y hxy
    change q0 x ≤ q0 y
    have hh := hf.monotone hxy
    unfold q0
    split_ifs <;> omega
  apply P28_mixed_onesided_sum A ha h q hs hm
    (Or.inl (InvImage.wf (fun j : J => j.val.val) Nat.lt_wfRel.wf))
  intro j
  have hj (x : {x : A // q x = j}) : q0 x.val = j.val :=
    congrArg Subtype.val x.property
  by_cases h0 : j.val = 0
  · right
    have hneg (x : {x : A // q x = j}) : f x.val < 0 := by
      have hx := (hj x).trans h0
      by_contra hn
      simp [q0,hn] at hx
    let m (x : {x : A // q x = j}) : ℕ := (-f x.val).toNat
    apply (InvImage.wf m Nat.lt_wfRel.wf).mono
    intro x y hxy
    have hh : f y.val < f x.val := hf hxy
    have hx := hneg x
    have hy := hneg y
    change (-f x.val).toNat < (-f y.val).toNat
    omega
  · left
    have hpos (x : {x : A // q x = j}) : 0 ≤ f x.val := by
      by_contra hn
      have hh : f x.val < 0 := by omega
      have hx := hj x
      simp [q0,hh] at hx
      exact h0 hx.symm
    let m (x : {x : A // q x = j}) : ℕ := (f x.val).toNat
    apply (InvImage.wf m Nat.lt_wfRel.wf).mono
    intro x y hxy
    have hh : f x.val < f y.val := hf hxy
    have hx := hpos x
    have hy := hpos y
    change (f x.val).toNat < (f y.val).toNat
    omega

def intFiber {B : Set ℝ} (q : B → ℤ) (j : ℤ) : Set ℝ :=
  {x | ∃ h : x ∈ B, q ⟨x,h⟩ = j}

/-- A well-founded certificate of Hausdorff decomposition. Empty blocks
are allowed. The classical Hausdorff theorem supplies such a certificate
for every countable scattered order. That existence theorem is external. -/
inductive IntDecomp : Set ℝ → Prop
  | small (B : Set ℝ) (h : ∀ x y : B, x=y) : IntDecomp B
  | sum (B : Set ℝ) (q : B → ℤ) (hm : Monotone q)
      (h : ∀ j, IntDecomp (intFiber q j)) : IntDecomp B

/-- Structural induction, strengthened to arbitrary embedded suborders.
If a quotient or fiber contains the whole, do not assert rank decrease
from proper inclusion: transfer the embedding to a strictly smaller
decomposition certificate instead. -/
theorem decomp_suborder_positive {B : Set ℝ} (h : IntDecomp B) :
    ∀ (A : Set ℝ) (_ha : A.Nonempty) (f : A → B), StrictMono f →
      ¬ Two A → ¬ Omega A → ¬ OmegaStar A → Representable A := by
  classical
  induction h with
  | small B hsmall =>
      intro A ha f hf ht ho hos
      have hw : WellFounded ((· < ·) : A → A → Prop) := by
        refine ⟨fun x => Acc.intro x (fun y hy => ?_)⟩
        exact False.elim (hy.ne (hf.injective (hsmall (f y) (f x))))
      exact (wellorder_classification A ha hw).mpr ⟨ht,ho⟩
  | sum B q hm hblocks ih =>
      intro A ha f hf ht ho hos
      let q0 (x : A) : ℤ := q (f x)
      let J := range q0
      let p (x : A) : J := ⟨q0 x,mem_range_self x⟩
      have hp : Function.Surjective p := by
        rintro ⟨j,x,rfl⟩
        exact ⟨x,rfl⟩
      have hpm : Monotone p := fun _ _ hxy => hm (hf.monotone hxy)
      by_cases hj : ConvexQuotient.EmbedsIndex A J
      · obtain ⟨g,_,hg⟩ := hj
        exact int_suborder_positive A ha (fun x => (g x).val)
          (fun _ _ hxy => (hg _ _).mp hxy) ht ho hos
      by_cases hb : ∃ j : J, ConvexQuotient.EmbedsFiber p j
      · obtain ⟨j,g,_,hgq,hgo⟩ := hb
        let k (x : A) : intFiber q j.val :=
          ⟨(f (g x)).val,⟨(f (g x)).property,congrArg Subtype.val (hgq x)⟩⟩
        exact ih j.val A ha k (fun _ _ hxy => hf ((hgo _ _).mp hxy)) ht ho hos
      exact ConvexQuotient.P28_convex_quotient p ha hp hpm hj
        (fun j hcopy => hb ⟨j,hcopy⟩)

theorem P28_int_decomp_classification (A : Set ℝ) (ha : A.Nonempty)
    (h : IntDecomp A) :
    Representable A ↔ ¬ Two A ∧ ¬ Omega A ∧ ¬ OmegaStar A := by
  constructor
  · rintro ⟨I,hI,L,hR,hN⟩
    letI := hI
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b,hab,hall⟩
      exact FiniteCuts.two_point_obstruction a b hab hall L hR hN
    · rintro ⟨e,he⟩
      exact Extremal.P28_omega_obstruction A L hR hN e he
    · rintro ⟨e,he⟩
      exact Extremal.P28_omegaStar_obstruction A L hR hN e he
  · rintro ⟨ht,ho,hos⟩
    exact decomp_suborder_positive h A ha id (fun _ _ hxy => hxy) ht ho hos

#print axioms int_suborder_positive
#print axioms decomp_suborder_positive
#print axioms P28_int_decomp_classification
end BranchCategory.ScatteredCertificates


namespace BranchCategory.CountableFrontier
open Set WellOrderClassification
set_option autoImplicit false
set_option warningAsError true

def RatSiblingCopy {I : Type} [PartialOrder I] (L : I → I → Prop) : Prop :=
  ∃ g : ℚ → I, Function.Injective g ∧
    (∀ x y, x≠y → Sibling (g x) (g y)) ∧
    ∀ x y, x<y ↔ L (g x) (g y)

theorem countable_embeds_rat (A : Set ℝ) [Countable A] :
    Nonempty (A ↪o ℚ) :=
  Order.embedding_from_countable_to_dense A ℚ

/-- Bi-embeddability gives exactly the same forbidden node copies,
not an assertion that the branch order itself is isomorphic to Q. -/
theorem no_copy_iff_no_rat (A : Set ℝ) [Countable A] (e : ℚ ↪o A)
    {I : Type} [PartialOrder I] (L : I → I → Prop) :
    NoSiblingCopy A L ↔ ¬ RatSiblingCopy L := by
  constructor
  · intro h
    rintro ⟨g,hg,hs,ho⟩
    obtain ⟨k⟩ := countable_embeds_rat A
    apply h
    refine ⟨g ∘ k,hg.comp k.injective,fun x y hxy => hs _ _ (k.injective.ne hxy),?_⟩
    intro x y
    exact k.lt_iff_lt.symm.trans (ho _ _)
  · intro h
    rintro ⟨g,hg,hs,ho⟩
    apply h
    refine ⟨g ∘ e,hg.comp e.injective,fun x y hxy => hs _ _ (e.injective.ne hxy),?_⟩
    intro x y
    exact e.lt_iff_lt.symm.trans (ho _ _)

theorem rat_interval_embedding (a b : ℚ) (hab : a<b) :
    ∃ e : ℚ ↪o ℚ, ∀ q, a<e q ∧ e q<b := by
  letI : DenselyOrdered (Ioo a b) := ⟨fun x y hxy => by
    obtain ⟨z,hxz,hzy⟩ := exists_between (show x.val<y.val from hxy)
    exact ⟨⟨z,x.property.1.trans hxz,hzy.trans y.property.2⟩,hxz,hzy⟩⟩
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  letI : Nontrivial (Ioo a b) :=
    ⟨⟨⟨c,hac,hcb⟩,⟨d,hac.trans hcd,hdb⟩,fun h => hcd.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨e⟩ : Nonempty (ℚ ↪o Ioo a b) := Order.embedding_from_countable_to_dense ℚ (Ioo a b)
  exact ⟨e.trans (OrderEmbedding.subtype _),fun q => (e q).property⟩

theorem reverse_no_rat {I : Type} [PartialOrder I] (L : I → I → Prop)
    (h : ¬ RatSiblingCopy L) : ¬ RatSiblingCopy (Extremal.Reverse L) := by
  rintro ⟨g,hg,hs,ho⟩
  apply h
  refine ⟨fun q => g (-q),fun x y hxy => neg_injective (hg hxy),
    fun x y hxy => hs _ _ (fun he => hxy (neg_injective he)),?_⟩
  intro x y
  exact neg_lt_neg_iff.symm.trans (ho (-y) (-x))

/-- If all rational branches lie to the left of b, find a cylinder
containing an entire rational subcopy and avoiding b. No subtree
restriction or assertion of preservation of its maximal branches. -/
theorem avoid_left {I : Type} [PartialOrder I] (L : I → I → Prop)
    (hT : OrderedTree I L) (hNo : ¬ RatSiblingCopy L)
    (b : {M : Set I // MaxChain M})
    (g : ℚ → {M : Set I // MaxChain M})
    (hord : ∀ p q, p<q ↔ BranchLex L (g p).val (g q).val)
    (hleft : ∀ q, BranchLex L (g q).val b.val) :
    ∃ t : I, t∉b.val ∧ ∃ r : ℚ ↪o ℚ, ∀ q, t∈(g (r q)).val := by
  classical
  choose a ha d hd hs hl using hleft
  have hnot (q : ℚ) : a q∉b.val :=
    fun hm => sibling_incompatible (hs q) (b.property.1 _ hm _ (hd q))
  have hnotd (q : ℚ) : d q∉(g q).val :=
    fun hm => sibling_incompatible (hs q) ((g q).property.1 _ (ha q) _ hm)
  have hmono : Monotone d := by
    intro p q hpq
    by_cases he : p=q
    · rw [he]
    rcases b.property.1 _ (hd p) _ (hd q) with h | h
    · exact h
    · apply Classical.byContradiction
      intro hn
      have hlt : d q<d p := lt_of_le_of_ne h (fun hh => hn hh.ge)
      have hmem : d q∈(g p).val :=
        maximal_downward hT.tree (g p).property (ha p) (((hs p).2 _).mpr hlt).le
      exact hnotd q (branch_cylinder_convex hT.tree L hT.asymm
        (g p).property (g q).property b.property
        ((hord p q).mp (lt_of_le_of_ne hpq he)) ⟨a q,ha q,d q,hd q,hs q,hl q⟩ hmem (hd q))
  let D := range d
  have hD : D.Nonempty := ⟨d 0,mem_range_self _⟩
  obtain ⟨p,hp⟩ := hT.wf.min_mem D hD
  have hconst (q : ℚ) (hq : q≤p) : d q=d p := by
    apply le_antisymm (hmono hq)
    rcases b.property.1 _ (hd p) _ (hd q) with h | h
    · exact h
    · apply Classical.byContradiction
      intro hn
      have hlt : d q<d p := lt_of_le_of_ne h (fun he => hn he.ge)
      rw [hp] at hlt
      exact hT.wf.not_lt_min D hD (mem_range_self q) hlt
  obtain ⟨u,hu⟩ := rat_interval_embedding (p-1) p (by linarith)
  have hsame (q : ℚ) : d (u q)=d p := hconst _ (hu q).2.le
  let v (q : ℚ) := a (u q)
  have hS (x y : ℚ) (hne : v x≠v y) : Sibling (v x) (v y) := by
    refine ⟨hne,fun t => ?_⟩
    have hh : t<d (u x) ↔ t<d (u y) := by rw [hsame x,hsame y]
    exact ((hs (u x)).2 t).trans (hh.trans ((hs (u y)).2 t).symm)
  have hnon : ¬ Function.Injective v := by
    intro hv
    apply hNo
    refine ⟨v,hv,fun x y hxy => hS x y (hv.ne hxy),?_⟩
    intro x y
    constructor
    · intro hxy
      have hsxy := hS x y (hv.ne hxy.ne)
      rcases hT.sibling_total _ _ hsxy with h | h
      · exact h
      · exact False.elim ((not_lt_of_ge (u.monotone hxy.le))
          ((hord _ _).mpr ⟨_,ha (u y),_,ha (u x),⟨hsxy.1.symm,fun t => (hsxy.2 t).symm⟩,h⟩))
    · intro hxy
      have hne : v x≠v y := by
        intro he
        have hh : L (v x) (v x) := by simpa only [← he] using hxy
        exact hT.asymm _ _ hh hh
      exact u.lt_iff_lt.mp ((hord _ _).mpr ⟨_,ha (u x),_,ha (u y),hS x y hne,hxy⟩)
  unfold Function.Injective at hnon
  push_neg at hnon
  obtain ⟨x,y,he,hne⟩ := hnon
  have finish (x y : ℚ) (hxy : x<y) (he : v x=v y) :
      ∃ t : I, t∉b.val ∧ ∃ r : ℚ ↪o ℚ, ∀ q, t∈(g (r q)).val := by
    obtain ⟨w,hw⟩ := rat_interval_embedding x y hxy
    refine ⟨v x,hnot (u x),w.trans u,fun q => ?_⟩
    change v x∈(g (u (w q))).val
    exact branch_cylinder_convex hT.tree L hT.asymm
      (g (u x)).property (g (u (w q))).property (g (u y)).property
      ((hord _ _).mp (u.strictMono (hw q).1))
      ((hord _ _).mp (u.strictMono (hw q).2))
      (ha (u x)) (he.symm ▸ ha (u y))
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact finish x y hxy he
  · exact finish y x hyx he.symm

/-- Any rational copy in the branches has a rational subcopy contained
in a cylinder avoiding any one prescribed branch. -/
theorem avoid_branch (A : Set ℝ) {I : Type} [PartialOrder I]
    (L : I → I → Prop) (hT : OrderedTree I L) (hNo : ¬ RatSiblingCopy L)
    (f : A ≃ {M : Set I // MaxChain M})
    (ho : ∀ x y : A, x.val<y.val ↔ BranchLex L (f x).val (f y).val)
    (g : ℚ → A) (hg : StrictMono g) (b : A) :
    ∃ t : I, t∉(f b).val ∧ ∃ r : ℚ → ℚ, Function.Injective r ∧
      (∀ x y, x<y ↔ r x<r y) ∧ ∀ q, t∈(f (g (r q))).val := by
  classical
  by_cases h : ∃ q, g q<b
  · obtain ⟨p,hp⟩ := h
    obtain ⟨u,hu⟩ := rat_interval_embedding (p-1) p (by linarith)
    have hord (x y : ℚ) : x<y ↔ BranchLex L (f (g (u x))).val (f (g (u y))).val :=
      u.lt_iff_lt.symm.trans (hg.lt_iff_lt.symm.trans (ho _ _))
    obtain ⟨t,ht,r,hr⟩ := avoid_left L hT hNo (f b) (fun q => f (g (u q))) hord
      (fun q => (ho _ _).mp ((hg (hu q).2).trans hp))
    exact ⟨t,ht,u ∘ r,u.injective.comp r.injective,fun x y => r.lt_iff_lt.symm.trans u.lt_iff_lt.symm,hr⟩
  · push_neg at h
    obtain ⟨u,hu⟩ := rat_interval_embedding (1:ℚ) 2 (by norm_num)
    have hord (x y : ℚ) : x<y ↔ BranchLex (Extremal.Reverse L)
        (f (g (u (-x)))).val (f (g (u (-y)))).val :=
      neg_lt_neg_iff.symm.trans (u.lt_iff_lt.symm.trans
        (hg.lt_iff_lt.symm.trans ((ho _ _).trans (Extremal.reverse_lex L _ _).symm)))
    obtain ⟨t,ht,r,hr⟩ := avoid_left (Extremal.Reverse L) (Extremal.reverse_tree L hT)
      (reverse_no_rat L hNo) (f b) (fun q => f (g (u (-q)))) hord
      (fun q => (Extremal.reverse_lex L _ _).mpr ((ho _ _).mp
        ((h 0).trans_lt (hg ((by norm_num : (0:ℚ)<1).trans (hu (-q)).1)))))
    refine ⟨t,ht,fun q => u (-(r (-q))),?_,?_,fun q => hr (-q)⟩
    · intro x y he
      exact neg_injective (r.injective (neg_injective (u.injective he)))
    · intro x y
      rw [u.lt_iff_lt,neg_lt_neg_iff,r.lt_iff_lt,neg_lt_neg_iff]

/-- Any chain (not just a singleton) extends to a maximal branch. -/
theorem chain_extend {I : Type} [PartialOrder I] (S : Set I)
    (hS : ∀ a∈S, ∀ b∈S, Compatible a b) :
    ∃ M : Set I, MaxChain M ∧ S⊆M := by
  classical
  let T : Set (Set I) := {M | S⊆M ∧ ∀ a∈M, ∀ b∈M, Compatible a b}
  have hc : ∀ C ⊆ T, IsChain (fun a b : Set I => a ⊆ b) C →
      ∃ B∈T, ∀ A∈C, A⊆B := by
    intro C hC hchain
    by_cases hne : C.Nonempty
    · obtain ⟨M,hM⟩ := hne
      refine ⟨⋃₀ C,⟨fun x hx => mem_sUnion.mpr ⟨M,hM,(hC hM).1 hx⟩,?_⟩,
        fun A hA => subset_sUnion_of_mem hA⟩
      intro a ha b hb
      obtain ⟨P,hP,haP⟩ := mem_sUnion.mp ha
      obtain ⟨Q,hQ,hbQ⟩ := mem_sUnion.mp hb
      by_cases he : P=Q
      · exact (hC hP).2 a haP b (he.symm ▸ hbQ)
      · rcases hchain hP hQ he with hp | hq
        · exact (hC hQ).2 a (hp haP) b hbQ
        · exact (hC hP).2 a haP b (hq hbQ)
    · exact ⟨S,⟨Subset.rfl,hS⟩,fun A hA => False.elim (hne ⟨A,hA⟩)⟩
  obtain ⟨M,hM⟩ := zorn_subset T hc
  refine ⟨M,⟨hM.1.2,?_⟩,hM.1.1⟩
  intro a
  by_cases ha : a∈M
  · exact Or.inl ha
  · right
    by_contra hn
    push_neg at hn
    have hI : insert a M ∈ T := by
      refine ⟨hM.1.1.trans (subset_insert _ _),?_⟩
      intro b hb c hc
      rcases mem_insert_iff.mp hb with he | hb'
      · rcases mem_insert_iff.mp hc with he' | hc'
        · rw [he,he']; exact Or.inl le_rfl
        · rw [he]; exact hn c hc'
      · rcases mem_insert_iff.mp hc with he' | hc'
        · rw [he']; exact (hn b hb').symm
        · exact hM.1.2 b hb' c hc'
    exact ha (hM.2 hI (subset_insert _ _) (mem_insert _ _))

/-- Diagonalize against an enumeration of all branches, preserving a
rational subcopy in every chosen cone. -/
theorem countable_nonscattered_obstruction (A : Set ℝ) [Countable A]
    (e : ℚ ↪o A) : ¬ Representable A := by
  classical
  rintro ⟨I,hI,L,hR,hN⟩
  letI := hI
  obtain ⟨hT,f,ho⟩ := hR
  letI : Nonempty A := ⟨e 0⟩
  have hNo := (no_copy_iff_no_rat A e L).mp hN
  obtain ⟨u,hu⟩ := exists_surjective_nat A
  let Rich (t : I) : Prop := ∃ g : ℚ → A, StrictMono g ∧ ∀ q, t∈(f (g q)).val
  obtain ⟨t,_,r,_,hr,ht⟩ := avoid_branch A L hT hNo f ho e e.strictMono (u 0)
  have hinit : Rich t := ⟨e ∘ r,fun _ _ h => e.strictMono ((hr _ _).mp h),ht⟩
  have hstep (s : {t : I // Rich t}) (n : ℕ) :
      ∃ v : {t : I // Rich t}, s.val≤v.val ∧ v.val∉(f (u n)).val := by
    by_cases hs : s.val∈(f (u n)).val
    · obtain ⟨g,hg,hmem⟩ := s.property
      obtain ⟨v,hv,r,_,hr,hvr⟩ := avoid_branch A L hT hNo f ho g hg (u n)
      refine ⟨⟨v,⟨g ∘ r,fun _ _ h => hg ((hr _ _).mp h),hvr⟩⟩,?_,hv⟩
      rcases (f (g (r 0))).property.1 _ (hmem (r 0)) _ (hvr 0) with h | h
      · exact h
      · exact False.elim (hv (maximal_downward hT.tree (f (u n)).property hs h))
    · exact ⟨s,le_rfl,hs⟩
  choose next hn using hstep
  let seq : ℕ → {t : I // Rich t} := Nat.rec ⟨t,hinit⟩ (fun n s => next s n)
  let c (n : ℕ) : I := (seq n).val
  have hm : Monotone c := monotone_nat_of_le_succ (fun n => (hn (seq n) n).1)
  have hchain : ∀ a∈range c, ∀ b∈range c, Compatible a b := by
    rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩
    rcases le_total i j with h | h
    · exact Or.inl (hm h)
    · exact Or.inr (hm h)
  obtain ⟨M,hM,hsub⟩ := chain_extend (range c) hchain
  obtain ⟨n,hn'⟩ := hu (f.symm ⟨M,hM⟩)
  have he : f (u n)=⟨M,hM⟩ := by rw [hn',f.apply_symm_apply]
  have hmem : c (n+1)∈(f (u n)).val := by rw [he]; exact hsub ⟨n+1,rfl⟩
  exact (hn (seq n) n).2 hmem

#print axioms countable_embeds_rat
#print axioms no_copy_iff_no_rat
#print axioms rat_interval_embedding
#print axioms reverse_no_rat
#print axioms avoid_left
#print axioms avoid_branch
#print axioms chain_extend
#print axioms countable_nonscattered_obstruction
end BranchCategory.CountableFrontier

namespace BranchCategory.CountableFrontier
open Set WellOrderClassification ScatteredCertificates
set_option autoImplicit false
set_option warningAsError true

/-- Exact countable classification with the external Hausdorff
existence input explicit. No additional axioms are introduced. -/
theorem P28_countable_classification (A : Set ℝ) [Countable A]
    (ha : A.Nonempty)
    (hausdorff : ¬ Nonempty (ℚ ↪o A) → IntDecomp A) :
    Representable A ↔ ¬ Nonempty (ℚ ↪o A) ∧
      ¬ Two A ∧ ¬ Omega A ∧ ¬ OmegaStar A := by
  constructor
  · intro hR
    have hsc : ¬ Nonempty (ℚ ↪o A) := by
      rintro ⟨e⟩
      exact countable_nonscattered_obstruction A e hR
    exact ⟨hsc,(P28_int_decomp_classification A ha (hausdorff hsc)).mp hR⟩
  · rintro ⟨hsc,hrest⟩
    exact (P28_int_decomp_classification A ha (hausdorff hsc)).mpr hrest

#print axioms P28_countable_classification
end BranchCategory.CountableFrontier


namespace BranchCategory.RigidUncountable
open Set WellOrderClassification ConvexQuotient
set_option autoImplicit false
set_option warningAsError true

/-- Rigidity here means absence of any proper self-embedding, not
merely absence of nonidentity order automorphisms. -/
def EmbeddingRigid (A : Set ℝ) : Prop :=
  ∀ g : A → A, StrictMono g → ∀ x, g x=x

theorem rigid_fibers_avoid (A : Set ℝ) (hr : EmbeddingRigid A)
    {J : Type} [LinearOrder J] [Nontrivial J] (q : A → J)
    (hs : Function.Surjective q) :
    ∀ j, ¬ EmbedsFiber q j := by
  intro j
  rintro ⟨g,_,hg,ho⟩
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨x,hx⟩ := hs k
  have he := hr g (fun _ _ hxy => (ho _ _).mp hxy) x
  have hj := hg x
  rw [he,hx] at hj
  exact hk hj

/-- Any monotone quotient of an embedding-rigid uncountable order
onto a countable nontrivial order supplies the exact P28 certificate. -/
theorem rigid_countable_quotient (A : Set ℝ) (hA : ¬ A.Countable)
    (hr : EmbeddingRigid A) {J : Type} [LinearOrder J] [Countable J] [Nontrivial J]
    (q : A → J) (hs : Function.Surjective q) (hm : Monotone q) :
    Representable A := by
  have hne : A.Nonempty := by
    by_contra hn
    exact hA (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  apply P28_convex_quotient q hne hs hm
  · rintro ⟨g,hg,_⟩
    letI : Countable A := hg.countable
    exact hA (Set.to_countable A)
  · exact rigid_fibers_avoid A hr q hs

theorem P28_rigid_uncountable (A : Set ℝ) (hA : ¬ A.Countable)
    (hr : EmbeddingRigid A) : Representable A := by
  classical
  have hne : A.Nonempty := by
    by_contra hn
    exact hA (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  obtain ⟨a,ha⟩ := hne
  have hother : ∃ b∈A, b≠a := by
    by_contra hn
    push_neg at hn
    exact hA ((Set.countable_singleton a).mono (fun x hx => mem_singleton_iff.mpr (hn x hx)))
  obtain ⟨b,hb,hba⟩ := hother
  have hpair : ∃ x y : A, x<y := by
    rcases lt_or_gt_of_ne hba with h | h
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩,h⟩
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
  obtain ⟨x,y,hxy⟩ := hpair
  let q (z : A) : Bool := decide (y≤z)
  have hs : Function.Surjective q := by
    intro j
    cases j
    · exact ⟨x,by simp [q,not_le_of_gt hxy]⟩
    · exact ⟨y,by simp [q]⟩
  have hm : Monotone q := by
    intro z w hzw
    by_cases hz : y≤z
    · have hw := hz.trans hzw
      simp [q,hz,hw]
    · simp [q,hz]
  exact rigid_countable_quotient A hA hr q hs hm

/-- No uncountable Gdelta subset implies failure of the P29
countable deletion condition; the perfect-set theorem is external. -/
theorem no_countable_repair (A : Set ℝ) (hA : ¬ A.Countable)
    (hthin : ∀ B⊆A, IsGδ B → B.Countable) :
    ¬ ∃ D⊆A, D.Countable ∧ IsGδ (A \ D) := by
  rintro ⟨D,_,hDc,hG⟩
  have hB := hthin (A \ D) diff_subset hG
  apply hA
  exact (hB.union hDc).mono (fun x hx => by
    by_cases h : x∈D
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩)

theorem no_countable_tree (A : Set ℝ) (hA : ¬ A.Countable)
    (hthin : ∀ B⊆A, IsGδ B → B.Countable) :
    ¬ ∃ (I : Type) (_ : PartialOrder I) (_ : Countable I) (L : I → I → Prop),
      OrderedRepresentation A I L := by
  have hne : A.Nonempty := by
    by_contra hn
    exact hA (Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.countable_empty)
  intro h
  exact no_countable_repair A hA hthin ((P29_ordered_tree_iff A hne).mp h)

/-- A genuinely new positive family outside the P29 filter.
The existence of embedding-rigid Bernstein sets is supplied separately
by a transfinite construction, not asserted by this theorem. -/
theorem rigid_outside_P29 (A : Set ℝ) (hA : ¬ A.Countable)
    (hr : EmbeddingRigid A) (hthin : ∀ B⊆A, IsGδ B → B.Countable) :
    Representable A ∧
      ¬ ∃ (I : Type) (_ : PartialOrder I) (_ : Countable I) (L : I → I → Prop),
        OrderedRepresentation A I L :=
  ⟨P28_rigid_uncountable A hA hr,no_countable_tree A hA hthin⟩

#print axioms rigid_fibers_avoid
#print axioms rigid_countable_quotient
#print axioms P28_rigid_uncountable
#print axioms no_countable_repair
#print axioms no_countable_tree
#print axioms rigid_outside_P29
end BranchCategory.RigidUncountable


namespace FunctionCertificates.Concordance
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def post (k : C(Y,Z)) (f : C(X,Y)) : C(X,Z) := k.comp f

/-- Joint continuity of the uncurried family, with the ordinary product. -/
def Joint {P : Type u} [TopologicalSpace P] (g : P → C(X,Y)) : Prop :=
  Continuous (fun p : P × X => g p.1 p.2)

def Splitting (t : TopologicalSpace C(X,Y)) : Prop :=
  ∀ (P : Type u) [TopologicalSpace P] (g : P → C(X,Y)),
    Joint g → @Continuous P C(X,Y) _ t g

/-- The final topology for all jointly continuous families. -/
def splitTopology (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace C(X,Y) where
  IsOpen U := ∀ (P : Type u) [TopologicalSpace P] (g : P → C(X,Y)),
    Joint g → IsOpen (g ⁻¹' U)
  isOpen_univ := by
    intro P _ g _
    rw [preimage_univ]
    exact isOpen_univ
  isOpen_inter U V hU hV := by
    intro P _ g hg
    exact (hU P g hg).inter (hV P g hg)
  isOpen_sUnion S hS := by
    intro P _ g hg
    rw [preimage_sUnion]
    apply isOpen_iUnion
    intro U
    apply isOpen_iUnion
    intro hU
    exact hS U hU P g hg

theorem split_is_splitting : Splitting (splitTopology X Y) := by
  intro P _ g hg
  exact continuous_def.mpr (fun U hU => hU P g hg)

theorem split_finest (t : TopologicalSpace C(X,Y)) (ht : Splitting t) :
    splitTopology X Y ≤ t := by
  intro U hU P _ g hg
  exact (ht P g hg).isOpen_preimage U hU

theorem joint_post {P : Type u} [TopologicalSpace P]
    (k : C(Y,Z)) (g : P → C(X,Y)) (hg : Joint g) :
    Joint (post k ∘ g) := k.continuous.comp hg

/-- Pullback of the target splitting topology is splitting: this
is the universal-property proof, not continuity of evaluation. -/
theorem induced_post_splitting (k : C(Y,Z)) :
    Splitting ((splitTopology X Z).induced (post (X:=X) k)) := by
  intro P _ g hg
  apply continuous_def.mpr
  intro U hU
  obtain ⟨V,hV,rfl⟩ := hU
  exact hV P (post k ∘ g) (joint_post k g hg)

theorem post_split_cont (k : C(Y,Z)) :
    @Continuous C(X,Y) C(X,Z) (splitTopology X Y) (splitTopology X Z) (post k) := by
  apply continuous_def.mpr
  intro V hV
  exact split_finest _ (induced_post_splitting k) _ ⟨V,hV,rfl⟩

theorem post_is_cont (k : C(Y,Z)) :
    @Continuous C(X,Y) C(X,Z) (isTopology X Y) (isTopology X Z) (post k) := by
  letI : TopologicalSpace C(X,Y) := isTopology X Y
  change @Continuous C(X,Y) C(X,Z) _ (generateFrom (isSubbase X Z)) (post k)
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨H,W,hH,hW,rfl⟩
  have he : (post (X:=X) k) ⁻¹' isTest H W = isTest H (k ⁻¹' W) := by
    ext f
    rfl
  rw [he]
  exact isOpen_generateFrom_of_mem ⟨H,k ⁻¹' W,hH,hW.preimage k.continuous,rfl⟩

/-- This also tests every topology on the function set for which
evaluation is jointly continuous. With Proposition 5.13 of
Escardo-Lawson-Simpson, it identifies the same-universe definition
with the unrestricted greatest splitting topology. -/
theorem split_le_conjoining (t : TopologicalSpace C(X,Y))
    (he : @Continuous (C(X,Y) × X) Y (@instTopologicalSpaceProd _ _ t inferInstance)
      inferInstance (fun p => p.1 p.2)) :
    t ≤ splitTopology X Y := by
  intro U hU
  letI : TopologicalSpace C(X,Y) := t
  exact hU C(X,Y) id he

#print axioms split_le_conjoining

/-- For a continuous section and retraction, the initial topology
on the section is exactly the original topology. -/
theorem retract_induced_eq {A B : Type u} (tA : TopologicalSpace A)
    (tB : TopologicalSpace B) (i : A → B) (r : B → A)
    (hi : @Continuous A B tA tB i) (hr : @Continuous B A tB tA r)
    (hri : Function.LeftInverse r i) : tA = tB.induced i := by
  apply le_antisymm
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := hU
    exact hi.isOpen_preimage V hV
  · intro U hU
    refine ⟨r ⁻¹' U,hr.isOpen_preimage U hU,?_⟩
    ext x
    change r (i x)∈U ↔ x∈U
    rw [hri x]

theorem post_leftInverse (i : C(Y,Z)) (r : C(Z,Y))
    (h : Function.LeftInverse r i) :
    Function.LeftInverse (post (X:=X) r) (post (X:=X) i) := by
  intro f
  ext x
  exact h (f x)

theorem is_retract_exact (i : C(Y,Z)) (r : C(Z,Y))
    (h : Function.LeftInverse r i) :
    isTopology X Y = (isTopology X Z).induced (post (X:=X) i) :=
  retract_induced_eq _ _ _ _ (post_is_cont i) (post_is_cont r) (post_leftInverse i r h)

theorem split_retract_exact (i : C(Y,Z)) (r : C(Z,Y))
    (h : Function.LeftInverse r i) :
    splitTopology X Y = (splitTopology X Z).induced (post (X:=X) i) :=
  retract_induced_eq _ _ _ _ (post_split_cont i) (post_split_cont r) (post_leftInverse i r h)

def Concordant (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  isTopology X Y = splitTopology X Y

theorem concordance_retract (i : C(Y,Z)) (r : C(Z,Y))
    (h : Function.LeftInverse r i) (hc : Concordant X Z) : Concordant X Y := by
  change isTopology X Z = splitTopology X Z at hc
  change isTopology X Y = splitTopology X Y
  rw [is_retract_exact i r h,split_retract_exact i r h,hc]

theorem nonconcordance_extension (i : C(Y,Z)) (r : C(Z,Y))
    (h : Function.LeftInverse r i) (hn : ¬ Concordant X Y) : ¬ Concordant X Z :=
  fun hc => hn (concordance_retract i r h hc)

#print axioms split_is_splitting
#print axioms split_finest
#print axioms induced_post_splitting
#print axioms post_split_cont
#print axioms post_is_cont
#print axioms retract_induced_eq
#print axioms is_retract_exact
#print axioms split_retract_exact
#print axioms concordance_retract
#print axioms nonconcordance_extension

end FunctionCertificates.Concordance

namespace FunctionCertificates.ConcordanceExample
open Set Topology TopologicalSpace Concordance
set_option autoImplicit false
set_option warningAsError true

inductive SPoint
  | p
  | q
  deriving DecidableEq

instance : TopologicalSpace SPoint where
  IsOpen U := SPoint.q∈U → SPoint.p∈U
  isOpen_univ := fun _ => mem_univ _
  isOpen_inter _ _ hU hV h := ⟨hU h.1,hV h.2⟩
  isOpen_sUnion _ hU h := by
    obtain ⟨U,hU',hq⟩ := mem_sUnion.mp h
    exact mem_sUnion.mpr ⟨U,hU',hU U hU' hq⟩

/-- Disjoint topological sum of the discrete naturals and Sierpinski.
The only condition on an open is that q implies p on the second summand. -/
inductive Target
  | nat : ℕ → Target
  | p
  | q
  deriving DecidableEq

instance : TopologicalSpace Target where
  IsOpen U := Target.q∈U → Target.p∈U
  isOpen_univ := fun _ => mem_univ _
  isOpen_inter _ _ hU hV h := ⟨hU h.1,hV h.2⟩
  isOpen_sUnion _ hU h := by
    obtain ⟨U,hU',hq⟩ := mem_sUnion.mp h
    exact mem_sUnion.mpr ⟨U,hU',hU U hU' hq⟩

def includeNat : C(ℕ,Target) := ⟨Target.nat,continuous_of_discreteTopology⟩

def retractFn : Target → ℕ
  | .nat n => n
  | .p => 0
  | .q => 0

def retractNat : C(Target,ℕ) := ⟨retractFn,continuous_def.mpr (fun _U _ h => h)⟩

theorem retract_nat_id : Function.LeftInverse retractNat includeNat := fun _ => rfl

def minOpen : Target → Set Target
  | .nat n => {Target.nat n}
  | .p => {Target.p}
  | .q => {Target.p,Target.q}

theorem minOpen_spec (z : Target) :
    IsOpen (minOpen z) ∧ z∈minOpen z ∧
      (minOpen z).Finite ∧ ∀ U : Set Target, IsOpen U → z∈U → minOpen z⊆U := by
  cases z with
  | nat n =>
    refine ⟨?_,by simp [minOpen],by simp [minOpen],?_⟩
    · change Target.q∈({Target.nat n} : Set Target) → Target.p∈({Target.nat n} : Set Target)
      simp
    · intro U _ hn
      exact singleton_subset_iff.mpr hn
  | p =>
    refine ⟨?_,by simp [minOpen],by simp [minOpen],?_⟩
    · change Target.q∈({Target.p} : Set Target) → Target.p∈({Target.p} : Set Target)
      simp
    · intro U _ hp
      exact singleton_subset_iff.mpr hp
  | q =>
    refine ⟨?_,by simp [minOpen],by simp [minOpen],?_⟩
    · change Target.q∈({Target.p,Target.q} : Set Target) → Target.p∈({Target.p,Target.q} : Set Target)
      simp
    · intro U hU hq
      intro x hx
      simp only [minOpen,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hU hq
      · exact hq

def LocallyFinite (Z : Type) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z∈U ∧ U.Finite

def Alexandrov (Z : Type) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z∈U ∧
    ∀ V : Set Z, IsOpen V → z∈V → U⊆V

def ContainsS (Z : Type) [TopologicalSpace Z] : Prop :=
  ∃ i : SPoint → Z, Function.Injective i ∧
    (inferInstance : TopologicalSpace SPoint) = (inferInstance : TopologicalSpace Z).induced i

def includeS : SPoint → Target
  | .p => .p
  | .q => .q

theorem target_locallyFinite : LocallyFinite Target :=
  fun z => ⟨minOpen z,(minOpen_spec z).1,(minOpen_spec z).2.1,(minOpen_spec z).2.2.1⟩

theorem target_alexandrov : Alexandrov Target :=
  fun z => ⟨minOpen z,(minOpen_spec z).1,(minOpen_spec z).2.1,(minOpen_spec z).2.2.2⟩

theorem target_containsS : ContainsS Target := by
  refine ⟨includeS,?_,?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [includeS]
  · apply le_antisymm
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := hU
      intro hq
      exact hV hq
    · intro U hU
      refine ⟨includeS '' U,?_,?_⟩
      · intro hq
        obtain ⟨x,hx,he⟩ := hq
        cases x with
        | p => contradiction
        | q => exact ⟨SPoint.p,hU hx,rfl⟩
      · ext x
        constructor
        · rintro ⟨y,hy,he⟩
          have hh : y=x := by cases x <;> cases y <;> simp_all [includeS]
          exact hh ▸ hy
        · intro hx
          exact ⟨x,hx,rfl⟩

theorem target_infinite : Infinite Target :=
  Infinite.of_injective Target.nat (fun _ _ h => Target.nat.inj h)

/-- The printed counterexample is an explicit premise from
Escardo-Lawson-Simpson Example 5.12, not an axiom declaration. -/
theorem P65_P66_P67 (hpublished : ¬ Concordant (ℕ → ℕ) ℕ) :
    LocallyFinite Target ∧ Alexandrov Target ∧ ContainsS Target ∧
      ¬ Concordant (ℕ → ℕ) Target :=
  ⟨target_locallyFinite,target_alexandrov,target_containsS,
    nonconcordance_extension includeNat retractNat retract_nat_id hpublished⟩

#print axioms retract_nat_id
#print axioms minOpen_spec
#print axioms target_locallyFinite
#print axioms target_alexandrov
#print axioms target_containsS
#print axioms target_infinite
#print axioms P65_P66_P67

end FunctionCertificates.ConcordanceExample


namespace FunctionCertificates.Concordance
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def evalAt (x : X) (f : C(X,Y)) : Y := f x

def constFamily (y : Y) : C(X,Y) := ContinuousMap.const X y

theorem eval_is_cont (x : X) :
    @Continuous C(X,Y) Y (isTopology X Y) inferInstance (evalAt x) := by
  letI : TopologicalSpace C(X,Y) := isTopology X Y
  apply continuous_def.mpr
  intro W hW
  have he : evalAt x ⁻¹' W = isTest (compactGenerator {x}) W := by
    ext f
    change f x∈W ↔ IsOpen (f ⁻¹' W) ∧ ({x} : Set X)⊆f ⁻¹' W
    exact ⟨fun h => ⟨hW.preimage f.continuous,singleton_subset_iff.mpr h⟩,
      fun h => h.2 (mem_singleton _)⟩
  rw [he]
  exact isOpen_generateFrom_of_mem ⟨compactGenerator {x},W,
    generator_compact {x} isCompact_singleton,hW,rfl⟩

theorem eval_split_cont (x : X) :
    @Continuous C(X,Y) Y (splitTopology X Y) inferInstance (evalAt x) := by
  apply continuous_def.mpr
  intro W hW P _ g hg
  exact hW.preimage (hg.comp (continuous_id.prodMk continuous_const))

theorem const_split_cont :
    @Continuous Y C(X,Y) inferInstance (splitTopology X Y) constFamily :=
  split_is_splitting Y constFamily (show Joint (constFamily (X:=X)) from continuous_fst)

theorem const_is_cont :
    @Continuous Y C(X,Y) inferInstance (isTopology X Y) constFamily := by
  classical
  change @Continuous Y C(X,Y) _ (generateFrom (isSubbase X Y)) constFamily
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨H,W,hH,hW,rfl⟩
  have hconst (y : Y) : (constFamily (X:=X) y) ⁻¹' W =
      if y∈W then univ else ∅ := by
    ext x
    by_cases hy : y∈W <;> simp [constFamily,hy]
  by_cases he : (∅ : Set X)∈H
  · have hu : (univ : Set X)∈H :=
      hH.2.1 ∅ he univ isOpen_univ (empty_subset _)
    have hEq : (constFamily (X:=X)) ⁻¹' isTest H W = univ := by
      ext y
      change ((constFamily (X:=X) y) ⁻¹' W ∈ H) ↔ y∈univ
      rw [hconst]
      by_cases hy : y∈W <;> simp [hy,he,hu]
    rw [hEq]
    exact isOpen_univ
  · by_cases hu : (univ : Set X)∈H
    · have hEq : (constFamily (X:=X)) ⁻¹' isTest H W = W := by
        ext y
        change ((constFamily (X:=X) y) ⁻¹' W ∈ H) ↔ y∈W
        rw [hconst]
        by_cases hy : y∈W <;> simp [hy,he,hu]
      rwa [hEq]
    · have hEq : (constFamily (X:=X)) ⁻¹' isTest H W = ∅ := by
        ext y
        change ((constFamily (X:=X) y) ⁻¹' W ∈ H) ↔ y∈(∅ : Set Y)
        rw [hconst]
        by_cases hy : y∈W <;> simp [hy,he,hu]
      rw [hEq]
      exact isOpen_empty

/-- Both function-space topologies are transported exactly to Y
by evaluation if every continuous function is constant. -/
theorem constant_maps_concordant (x : X)
    (h : ∀ (f : C(X,Y)) (z : X), f z=f x) : Concordant X Y := by
  have hl : Function.LeftInverse (constFamily (X:=X)) (evalAt (Y:=Y) x) := by
    intro f
    ext z
    exact (h f z).symm
  have hIs := retract_induced_eq (isTopology X Y) (inferInstance : TopologicalSpace Y)
    (evalAt x) constFamily (eval_is_cont x) const_is_cont hl
  have hSpl := retract_induced_eq (splitTopology X Y) (inferInstance : TopologicalSpace Y)
    (evalAt x) constFamily (eval_split_cont x) const_split_cont hl
  exact hIs.trans hSpl.symm

theorem connected_totallyDisconnected_concordant [ConnectedSpace X]
    [TotallyDisconnectedSpace Y] : Concordant X Y := by
  let x : X := Classical.choice inferInstance
  exact constant_maps_concordant x
    (fun f z => TotallyDisconnectedSpace.eq_of_continuous f f.continuous z x)

#print axioms eval_is_cont
#print axioms eval_split_cont
#print axioms const_split_cont
#print axioms const_is_cont
#print axioms constant_maps_concordant
#print axioms connected_totallyDisconnected_concordant

end FunctionCertificates.Concordance

namespace FunctionCertificates.ConcordanceExample
open Concordance
set_option autoImplicit false
set_option warningAsError true

/-- Partial P68 obstruction: a totally disconnected target cannot
detect concordance, using the published non-R-concordance of R^omega. -/
theorem P68_totallyDisconnected_obstruction (Z : Type) [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z]
    (hpublished : ¬ Concordant (ℕ → ℝ) ℝ) :
    Concordant (ℕ → ℝ) Z ∧
      ¬ (∀ (Y : Type) [TopologicalSpace Y], Concordant (ℕ → ℝ) Y) := by
  exact ⟨connected_totallyDisconnected_concordant,fun h => hpublished (h ℝ)⟩

#print axioms P68_totallyDisconnected_obstruction
end FunctionCertificates.ConcordanceExample

namespace FunctionCertificates.Concordance
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem isbell_splitting : Splitting (isTopology X Y) := by
  classical
  intro P _ g hg
  change @Continuous P C(X,Y) _ (generateFrom (isSubbase X Y)) g
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨H,W,hH,hW,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change (g p ⁻¹' W) ∈ H at hp
  let D : Set (Set X) := {V | IsOpen V ∧ ∃ O : Set P,
    IsOpen O ∧ p∈O ∧ O ×ˢ V ⊆ (fun z : P × X => g z.1 z.2) ⁻¹' W}
  have he : ⋃₀ D = g p ⁻¹' W := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      obtain ⟨O,_,hpO,hsub⟩ := hV.2
      exact hsub (show (p,x)∈O ×ˢ V from ⟨hpO,hxV⟩)
    · intro x hx
      obtain ⟨B,hB,C,hC,hsub⟩ := mem_nhds_prod_iff.mp
        ((hW.preimage hg).mem_nhds (show (p,x) ∈ (fun z : P × X => g z.1 z.2) ⁻¹' W from hx))
      obtain ⟨O,hOB,hOo,hpO⟩ := mem_nhds_iff.mp hB
      obtain ⟨V,hVC,hVo,hxV⟩ := mem_nhds_iff.mp hC
      exact mem_sUnion.mpr ⟨V,⟨hVo,O,hOo,hpO,fun z hz => hsub (show z∈B ×ˢ C from ⟨hOB hz.1,hVC hz.2⟩)⟩,hxV⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 D (fun V hV => hV.1) (he.symm ▸ hp)
  choose O hOo hpO hsub using fun V : F => (hF V.val V.property).2
  let N : Set P := ⋂ V : F, O V
  have hN : IsOpen N := isOpen_iInter_of_finite hOo
  have hpN : p∈N := mem_iInter.mpr hpO
  apply Filter.mem_of_superset (hN.mem_nhds hpN)
  intro p' hp'
  apply hH.2.1 _ hFH _ (hW.preimage (g p').continuous)
  intro x hx
  obtain ⟨V,hVF,hxV⟩ := mem_sUnion.mp hx
  exact hsub ⟨V,hVF⟩ (show (p',x) ∈ O ⟨V,hVF⟩ ×ˢ V from ⟨mem_iInter.mp hp' ⟨V,hVF⟩,hxV⟩)

theorem lc_co_eval [LocallyCompactSpace X] :
    @Continuous (C(X,Y) × X) Y (@instTopologicalSpaceProd _ _ (coTopology X Y) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
  letI : TopologicalSpace C(X,Y) := coTopology X Y
  apply continuous_def.mpr
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨f,x⟩ hx
  obtain ⟨K,hK,hxK,hKW⟩ := exists_compact_subset (hW.preimage f.continuous) hx
  have hO : IsOpen (coTest K W) :=
    isOpen_generateFrom_of_mem ⟨K,W,hK,hW,rfl⟩
  have hf : f∈coTest K W := hKW
  apply Filter.mem_of_superset ((hO.prod isOpen_interior).mem_nhds (show (f,x) ∈ coTest K W ×ˢ interior K from ⟨hf,hxK⟩))
  rintro ⟨g,y⟩ hy
  exact hy.1 (interior_subset hy.2)

theorem lc_all_three [LocallyCompactSpace X] :
    coTopology X Y = isTopology X Y ∧ Concordant X Y := by
  have h1 : splitTopology X Y ≤ isTopology X Y := split_finest _ isbell_splitting
  have h2 : isTopology X Y ≤ coTopology X Y := is_finer_co
  have h3 : coTopology X Y ≤ splitTopology X Y := split_le_conjoining _ lc_co_eval
  exact ⟨le_antisymm (h3.trans h1) h2,le_antisymm (h2.trans h3) h1⟩

end FunctionCertificates.Concordance

namespace FunctionCertificates.ConcordanceExample
open Concordance
set_option autoImplicit false
set_option warningAsError true
variable (X : Type) [MetricSpace X]

theorem P77_metric (hJordan : Concordant X ℝ → LocallyCompactSpace X) :
    (Concordant X ℝ ↔ LocallyCompactSpace X) ∧
    (LocallyCompactSpace X ↔ ∀ (Y : Type) [TopologicalSpace Y], Concordant X Y) := by
  refine ⟨⟨hJordan,?_⟩,⟨?_,?_⟩⟩
  · intro h
    letI := h
    exact (lc_all_three (X:=X) (Y:=ℝ)).2
  · intro h Y _
    letI := h
    exact (lc_all_three (X:=X) (Y:=Y)).2
  · intro h
    exact hJordan (h ℝ)

#print axioms Concordance.isbell_splitting
#print axioms Concordance.lc_co_eval
#print axioms Concordance.lc_all_three
#print axioms P77_metric
end FunctionCertificates.ConcordanceExample

namespace FunctionCertificates.GenericPoint
open Set Topology TopologicalSpace Concordance
set_option autoImplicit false
set_option warningAsError true
universe u

inductive Lift (X : Type u) : Type u
  | star
  | base (x : X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (Lift X) where
  IsOpen U := IsOpen (Lift.base ⁻¹' U) ∧ ∀ x∈U, Lift.star∈U
  isOpen_univ := ⟨isOpen_univ,fun _ _ => mem_univ _⟩
  isOpen_inter _ _ hU hV := ⟨hU.1.inter hV.1,fun x hx => ⟨hU.2 x hx.1,hV.2 x hx.2⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_iUnion (fun V => isOpen_iUnion (fun hV => (hS V hV).1))
    · intro x hx
      obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨U,hU,(hS U hU).2 x hxU⟩

def cap (U : Set X) : Set (Lift X) := {z | match z with
  | .star => True
  | .base x => x∈U}

theorem cap_open {U : Set X} (hU : IsOpen U) : IsOpen (cap U) :=
  ⟨hU,fun _ _ => trivial⟩

theorem trace_open {U : Set (Lift X)} (hU : IsOpen U) :
    IsOpen (Lift.base ⁻¹' U) := hU.1

theorem star_open : IsOpen ({Lift.star} : Set (Lift X)) := by
  constructor
  · have he : Lift.base ⁻¹' ({Lift.star} : Set (Lift X)) = (∅ : Set X) := by
      ext x
      simp
    rw [he]
    exact isOpen_empty
  · intro _ _
    exact mem_singleton _

theorem base_cont : Continuous (Lift.base : X → Lift X) :=
  continuous_def.mpr (fun _ h => h.1)

theorem all_maps_constant {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    (f : C(Lift X,Z)) (x : Lift X) : f x=f Lift.star := by
  by_contra hn
  have ho := (isClosed_singleton : IsClosed ({f Lift.star} : Set Z)).isOpen_compl
  have h := (ho.preimage f.continuous).2 x (show f x∈({f Lift.star} : Set Z)ᶜ from hn)
  exact h rfl

theorem lift_T1_concordant (Z : Type u) [TopologicalSpace Z] [T1Space Z] :
    Concordant (Lift X) Z :=
  constant_maps_concordant Lift.star all_maps_constant

def extendFn (f : C(X,Y)) : Lift X → Lift Y
  | .star => .star
  | .base x => .base (f x)

def extend (f : C(X,Y)) : C(Lift X,Lift Y) :=
  ⟨extendFn f,continuous_def.mpr (fun _W hW =>
    ⟨hW.1.preimage f.continuous,fun x hx => hW.2 (extendFn f x) hx⟩)⟩

theorem cap_trace (U : Set (Lift X)) (hU : IsOpen U) (hne : U.Nonempty) :
    cap (Lift.base ⁻¹' U) = U := by
  ext z
  cases z with
  | star =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨fun _ => hU.2 x hx,fun _ => trivial⟩
  | base x => rfl

def pullFamily (H : Set (Set (Lift X))) : Set (Set X) :=
  {U | IsOpen U ∧ cap U∈H}

theorem pullFamily_compact (H : Set (Set (Lift X))) (hH : CompactFamily H) :
    CompactFamily (pullFamily H) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hsub
    refine ⟨hV,hH.2.1 _ hU.2 _ (cap_open hV) ?_⟩
    intro z hz
    cases z with
    | star => trivial
    | base x => exact hsub hz
  · intro D hD hmem
    by_cases hne : D.Nonempty
    · let E := cap '' D
      have he : ⋃₀ E = cap (⋃₀ D) := by
        ext z
        cases z with
        | star =>
          obtain ⟨U,hU⟩ := hne
          exact ⟨fun _ => trivial,fun _ => mem_sUnion.mpr ⟨cap U,mem_image_of_mem cap hU,trivial⟩⟩
        | base x =>
          constructor
          · intro hx
            obtain ⟨V,⟨U,hU,rfl⟩,hxV⟩ := mem_sUnion.mp hx
            exact mem_sUnion.mpr ⟨U,hU,hxV⟩
          · intro hx
            obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
            exact mem_sUnion.mpr ⟨cap U,mem_image_of_mem cap hU,hxU⟩
      obtain ⟨F,hF,hFH⟩ := hH.2.2 E (fun V ⟨U,hU,he'⟩ => he' ▸ cap_open (hD U hU)) (he.symm ▸ hmem.2)
      let T := F.image (fun V => Lift.base ⁻¹' V)
      have hT (U : Set X) (hU : U∈T) : U∈D := by
        obtain ⟨V,hVF,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨U',hU',rfl⟩ := hF V hVF
        exact hU'
      have ho : IsOpen (⋃₀ (↑T : Set (Set X))) :=
        isOpen_sUnion (fun U hU => hD U (hT U hU))
      refine ⟨T,hT,ho,hH.2.1 _ hFH _ (cap_open ho) ?_⟩
      intro z hz
      cases z with
      | star => trivial
      | base x =>
        obtain ⟨V,hVF,hxV⟩ := mem_sUnion.mp hz
        exact mem_sUnion.mpr ⟨Lift.base ⁻¹' V,Finset.mem_image_of_mem _ hVF,hxV⟩
    · have he : D=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst D
      exact ⟨∅,by simp,by simpa using hmem⟩

/-- The extension of functions is continuous for Isbell, via pullback
of compact families under the operation of adjoining the generic point. -/
theorem extend_is_cont :
    @Continuous C(X,Y) C(Lift X,Lift Y) (isTopology X Y)
      (isTopology (Lift X) (Lift Y)) extend := by
  classical
  letI : TopologicalSpace C(X,Y) := isTopology X Y
  change @Continuous C(X,Y) C(Lift X,Lift Y) _ (generateFrom (isSubbase (Lift X) (Lift Y))) extend
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨H,W,hH,hW,rfl⟩
  by_cases hne : W.Nonempty
  · have he : extend ⁻¹' isTest H W =
        isTest (pullFamily H) (Lift.base ⁻¹' W) := by
      ext f
      have hpre : extend f ⁻¹' W = cap (f ⁻¹' (Lift.base ⁻¹' W)) := by
        ext z
        cases z with
        | star =>
          obtain ⟨w,hw⟩ := hne
          exact ⟨fun _ => trivial,fun _ => hW.2 w hw⟩
        | base x => rfl
      change (extend f ⁻¹' W ∈ H) ↔ IsOpen (f ⁻¹' (Lift.base ⁻¹' W)) ∧
        cap (f ⁻¹' (Lift.base ⁻¹' W)) ∈ H
      rw [hpre]
      exact ⟨fun h => ⟨hW.1.preimage f.continuous,h⟩,fun h => h.2⟩
    rw [he]
    exact isOpen_generateFrom_of_mem ⟨pullFamily H,Lift.base ⁻¹' W,pullFamily_compact H hH,hW.1,rfl⟩
  · have he : W=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst W
    by_cases hm : (∅ : Set (Lift X))∈H
    · have he : extend ⁻¹' isTest H (∅ : Set (Lift Y)) = univ := by
        ext f
        change (extend f ⁻¹' (∅ : Set (Lift Y)) ∈ H) ↔ f∈univ
        simp [hm]
      rw [he]
      exact isOpen_univ
    · have he : extend ⁻¹' isTest H (∅ : Set (Lift Y)) = ∅ := by
        ext f
        change (extend f ⁻¹' (∅ : Set (Lift Y)) ∈ H) ↔ f∈(∅ : Set C(X,Y))
        simp [hm]
      rw [he]
      exact isOpen_empty

def Slice (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Set C(Lift X,Lift Y) :=
  {g | ∀ x : X, ∃ y : Y, g (.base x)=.base y}

theorem extend_slice (f : C(X,Y)) : extend f ∈ Slice X Y :=
  fun x => ⟨f x,rfl⟩

noncomputable def decodeFn (g : Slice X Y) (x : X) : Y :=
  Classical.choose (g.property x)

theorem decode_spec (g : Slice X Y) (x : X) :
    g.val (.base x) = .base (decodeFn g x) :=
  Classical.choose_spec (g.property x)

noncomputable def decode (g : Slice X Y) : C(X,Y) :=
  ⟨decodeFn g,by
    apply continuous_def.mpr
    intro U hU
    have he : decodeFn g ⁻¹' U = (fun x : X => g.val (.base x)) ⁻¹' cap U := by
      ext x
      change decodeFn g x∈U ↔ g.val (.base x)∈cap U
      rw [decode_spec]
      rfl
    rw [he]
    exact (cap_open hU).preimage (g.val.continuous.comp base_cont)⟩

theorem decode_extend (f : C(X,Y)) : decode ⟨extend f,extend_slice f⟩ = f := by
  ext x
  exact (Lift.base.inj (decode_spec ⟨extend f,extend_slice f⟩ x)).symm

/-- The preimage of the slice under every jointly continuous test is
closed, and decoding that test on the closed subspace is jointly continuous. -/
theorem slice_test_closed {P : Type u} [TopologicalSpace P]
    (g : P → C(Lift X,Lift Y)) (hg : Joint g) :
    IsClosed (g ⁻¹' Slice X Y) := by
  have he : g ⁻¹' Slice X Y = ⋂ x : X, (fun p => g p (.base x)) ⁻¹' ({Lift.star} : Set (Lift Y))ᶜ := by
    ext p
    change (∀ x : X, ∃ y : Y, g p (.base x)=.base y) ↔ _
    rw [mem_iInter]
    constructor
    · intro h x
      obtain ⟨y,hy⟩ := h x
      change g p (.base x)≠Lift.star
      rw [hy]
      exact Lift.noConfusion
    · intro h x
      have hx : g p (.base x)≠Lift.star := h x
      cases he' : g p (.base x) with
      | star => exact False.elim (hx he')
      | base y => exact ⟨y,rfl⟩
  rw [he]
  exact isClosed_iInter (fun x => star_open.isClosed_compl.preimage
    (hg.comp (continuous_id.prodMk continuous_const)))

noncomputable def sliceTest {P : Type u} [TopologicalSpace P]
    (g : P → C(Lift X,Lift Y)) (p : g ⁻¹' Slice X Y) : C(X,Y) :=
  decode ⟨g p.val,p.property⟩

theorem sliceTest_joint {P : Type u} [TopologicalSpace P]
    (g : P → C(Lift X,Lift Y)) (hg : Joint g) : Joint (sliceTest g) := by
  apply continuous_def.mpr
  intro U hU
  have he : (fun z : (g ⁻¹' Slice X Y) × X => sliceTest g z.1 z.2) ⁻¹' U =
      (fun z : (g ⁻¹' Slice X Y) × X => g z.1.val (.base z.2)) ⁻¹' cap U := by
    ext z
    change decodeFn ⟨g z.1.val,z.1.property⟩ z.2∈U ↔ g z.1.val (.base z.2)∈cap U
    have hs := decode_spec (⟨g z.1.val,z.1.property⟩ : Slice X Y) z.2
    change g z.1.val (.base z.2) = .base (decodeFn ⟨g z.1.val,z.1.property⟩ z.2) at hs
    rw [hs]
    rfl
  rw [he]
  exact (cap_open hU).preimage (hg.comp ((continuous_subtype_val.comp continuous_fst).prodMk (base_cont.comp continuous_snd)))

/-- Extend a splitting-open test off the closed slice. This is not
a claim that arbitrary subspaces preserve the finest splitting topology. -/
theorem split_test_lift (U : Set C(X,Y)) (hU : @IsOpen _ (splitTopology X Y) U) :
    ∃ V : Set C(Lift X,Lift Y), @IsOpen _ (splitTopology (Lift X) (Lift Y)) V ∧
      extend ⁻¹' V = U := by
  classical
  let V : Set C(Lift X,Lift Y) := {g | ∀ h : g∈Slice X Y, decode ⟨g,h⟩∈U}
  refine ⟨V,?_,?_⟩
  · intro P _ g hg
    let D := g ⁻¹' Slice X Y
    have hD : IsClosed D := slice_test_closed g hg
    have hO : IsOpen ((sliceTest g) ⁻¹' U) := hU D (sliceTest g) (sliceTest_joint g hg)
    obtain ⟨O,hO',hEq⟩ := isOpen_induced_iff.mp hO
    have he : g ⁻¹' V = Dᶜ ∪ O := by
      ext p
      change (∀ h : g p∈Slice X Y, decode ⟨g p,h⟩∈U) ↔ p∈Dᶜ ∪ O
      by_cases hp : p∈D
      · have hh : sliceTest g ⟨p,hp⟩∈U ↔ p∈O := by
          change (⟨p,hp⟩ : D)∈(sliceTest g) ⁻¹' U ↔ (⟨p,hp⟩ : D)∈Subtype.val ⁻¹' O
          rw [hEq]
        exact ⟨fun h => Or.inr (hh.mp (h hp)),fun h _ => hh.mpr (h.resolve_left (by simpa using hp))⟩
      · exact ⟨fun _ => Or.inl hp,fun _ h => False.elim (hp h)⟩
    rw [he]
    exact hD.isOpen_compl.union hO'
  · ext f
    change (∀ h : extend f∈Slice X Y, decode ⟨extend f,h⟩∈U) ↔ f∈U
    exact ⟨fun h => by simpa only [decode_extend] using h (extend_slice f),
      fun h _ => by simpa only [decode_extend] using h⟩

theorem lift_nonconcordance (h : ¬ Concordant X Y) :
    ¬ Concordant (Lift X) (Lift Y) := by
  intro hc
  apply h
  apply le_antisymm
  · intro U hU
    obtain ⟨V,hV,he⟩ := split_test_lift U hU
    rw [← he]
    letI : TopologicalSpace C(X,Y) := isTopology X Y
    letI : TopologicalSpace C(Lift X,Lift Y) := isTopology (Lift X) (Lift Y)
    have hVo : @IsOpen _ (isTopology (Lift X) (Lift Y)) V := by
      change isTopology (Lift X) (Lift Y) = splitTopology (Lift X) (Lift Y) at hc
      rwa [hc]
    exact extend_is_cont.isOpen_preimage V hVo
  · exact split_finest _ isbell_splitting

#print axioms lift_T1_concordant
#print axioms pullFamily_compact
#print axioms extend_is_cont
#print axioms slice_test_closed
#print axioms sliceTest_joint
#print axioms split_test_lift
#print axioms lift_nonconcordance

end FunctionCertificates.GenericPoint

namespace FunctionCertificates.ConcordanceExample
open Concordance GenericPoint
set_option autoImplicit false
set_option warningAsError true

/-- No T1 target detects concordance on all domains.
Published Escardo-Lawson-Simpson Example 5.12 is the only counterexample input. -/
theorem P68_T1_obstruction (Z : Type) [TopologicalSpace Z] [T1Space Z]
    (hpublished : ¬ Concordant (ℕ → ℕ) ℕ) :
    Concordant (Lift (ℕ → ℕ)) Z ∧
      ¬ Concordant (Lift (ℕ → ℕ)) (Lift ℕ) :=
  ⟨lift_T1_concordant Z,lift_nonconcordance hpublished⟩

#print axioms P68_T1_obstruction
end FunctionCertificates.ConcordanceExample

namespace FunctionCertificates.ConcordanceExample
open Concordance
set_option autoImplicit false
set_option warningAsError true

theorem P77_metric_retract (X Z : Type) [MetricSpace X] [TopologicalSpace Z]
    (hJordan : Concordant X ℝ → LocallyCompactSpace X)
    (i : C(ℝ,Z)) (r : C(Z,ℝ)) (h : Function.LeftInverse r i) :
    Concordant X Z ↔ LocallyCompactSpace X := by
  constructor
  · intro hc
    exact hJordan (concordance_retract i r h hc)
  · intro hl
    letI := hl
    exact (lc_all_three (X:=X) (Y:=Z)).2

#print axioms P77_metric_retract
end FunctionCertificates.ConcordanceExample


namespace PersistenceCertificates
open Set
set_option autoImplicit false
set_option warningAsError true

variable {P V : Type} [PartialOrder P] [Fintype P] [LinearOrder V]

def Admissible (l u f : P → V) : Prop :=
  Monotone f ∧ ∀ p, l p ≤ f p ∧ f p ≤ u p

noncomputable def lo (l : P → V) (p : P) : V := by
  classical
  exact (Finset.univ.filter (fun q : P => q≤p)).sup' ⟨p,by simp⟩ l

noncomputable def hi (u : P → V) (p : P) : V := by
  classical
  exact (Finset.univ.filter (fun q : P => p≤q)).inf' ⟨p,by simp⟩ u

theorem le_lo (l : P → V) {p q : P} (h : q≤p) : l q≤lo l p := by
  classical
  unfold lo
  exact Finset.le_sup' l (show q ∈ Finset.univ.filter (fun r : P => r≤p) from Finset.mem_filter.mpr ⟨Finset.mem_univ q,h⟩)

theorem hi_le (u : P → V) {p q : P} (h : p≤q) : hi u p≤u q := by
  classical
  unfold hi
  exact Finset.inf'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem lo_mono (l : P → V) : Monotone (lo l) := by
  classical
  intro p q hpq
  unfold lo at *
  apply Finset.sup'_le
  intro r hr
  exact le_lo l ((Finset.mem_filter.mp hr).2.trans hpq)

theorem hi_mono (u : P → V) : Monotone (hi u) := by
  classical
  intro p q hpq
  unfold hi
  apply Finset.le_inf'
  intro r hr
  exact hi_le u (hpq.trans (Finset.mem_filter.mp hr).2)

theorem sandwich {l u f : P → V} (hf : Admissible l u f) :
    (∀ p, lo l p≤f p) ∧ ∀ p, f p≤hi u p := by
  classical
  constructor
  · intro p
    unfold lo
    apply Finset.sup'_le
    intro q hq
    exact (hf.2 q).1.trans (hf.1 (Finset.mem_filter.mp hq).2)
  · intro p
    unfold hi
    apply Finset.le_inf'
    intro q hq
    exact (hf.1 (Finset.mem_filter.mp hq).2).trans (hf.2 q).2

theorem extremes {l u f : P → V} (hf : Admissible l u f) :
    Admissible l u (lo l) ∧ Admissible l u (hi u) := by
  have hs := sandwich hf
  exact ⟨⟨lo_mono l,fun p => ⟨le_lo l le_rfl,(hs.1 p).trans (hf.2 p).2⟩⟩,
    ⟨hi_mono u,fun p => ⟨(hf.2 p).1.trans (hs.2 p),hi_le u le_rfl⟩⟩⟩

def sublevel (f : P → V) (a : V) : Set P := {p | f p≤a}

theorem sublevel_sandwich {l u f : P → V} (hf : Admissible l u f) (a : V) :
    sublevel (hi u) a ⊆ sublevel f a ∧ sublevel f a ⊆ sublevel (lo l) a :=
  ⟨fun p hp => (sandwich hf).2 p |>.trans hp,
    fun p hp => (sandwich hf).1 p |>.trans hp⟩

/-- Exact universally robust certificate for a fixed support and any
upward-closed filling predicate. The homology interpretation is external. -/
theorem robust_iff {l u f : P → V} (hf : Admissible l u f) (S : Set P)
    (Fills : Set P → Prop) (hm : ∀ A B : Set P, A⊆B → Fills A → Fills B)
    (a b : V) :
    (∀ g, Admissible l u g → S⊆sublevel g a ∧ ¬ Fills (sublevel g b)) ↔
    S⊆sublevel (hi u) a ∧ ¬ Fills (sublevel (lo l) b) := by
  constructor
  · intro h
    exact ⟨(h _ (extremes hf).2).1,(h _ (extremes hf).1).2⟩
  · intro h g hg
    exact ⟨h.1.trans (sublevel_sandwich hg a).1,
      fun hfill => h.2 (hm _ _ (sublevel_sandwich hg b).2 hfill)⟩


theorem bit_cancel (a b c d : Bool) :
    xor a b=xor c d → xor a c=xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bit_zero (a b : Bool) : xor a b=false → b=a := by
  cases a <;> cases b <;> decide

theorem bit_one (a b : Bool) : xor a b=true → b=(!a) := by
  cases a <;> cases b <;> decide

/-- Every two solutions of binary face equations differ by a globally
constant bit when the dual graph is connected. Connectivity expressed
as propagation of every edge-invariant Boolean observable. -/
theorem two_fillings {F : Type} (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ x y, adj x y → h x=h y) → ∀ x y, h x=h y)
    (o : F) (z : F → F → Bool) (x y : F → Bool)
    (hx : ∀ a b, adj a b → xor (x a) (x b)=z a b)
    (hy : ∀ a b, adj a b → xor (y a) (y b)=z a b) :
    y=x ∨ y=(fun a => !(x a)) := by
  have hlocal : ∀ a b, adj a b → xor (x a) (y a)=xor (x b) (y b) := by
    intro a b hab
    exact bit_cancel _ _ _ _ ((hx a b hab).trans (hy a b hab).symm)
  have hglobal := conn (fun a => xor (x a) (y a)) hlocal
  cases ho : xor (x o) (y o)
  · left
    funext a
    exact bit_zero _ _ ((hglobal a o).trans ho)
  · right
    funext a
    exact bit_one _ _ ((hglobal a o).trans ho)

#print axioms bit_cancel
#print axioms bit_zero
#print axioms bit_one
#print axioms le_lo
#print axioms hi_le
#print axioms lo_mono
#print axioms hi_mono
#print axioms sandwich
#print axioms extremes
#print axioms sublevel_sandwich
#print axioms robust_iff
#print axioms two_fillings
end PersistenceCertificates


namespace PersistenceCertificates.JointCycles
open Set
set_option autoImplicit false
set_option warningAsError true

variable {P V : Type} [PartialOrder P] [Fintype P] [LinearOrder V]

/-- The three predicates represent the three nonzero coefficient vectors
of F2^2. Identification with simplicial homology is a mathematical input. -/
theorem three_robust {l u f : P → V} (hf : Admissible l u f)
    (S T : Set P) (B : Fin 3 → Set P → Prop)
    (hm : ∀ i A D, A ⊆ D → B i A → B i D) (a b : V) :
    (∀ g, Admissible l u g →
      S ∪ T ⊆ sublevel g a ∧ ∀ i, ¬ B i (sublevel g b)) ↔
      S ∪ T ⊆ sublevel (hi u) a ∧ ∀ i, ¬ B i (sublevel (lo l) b) := by
  simpa only [not_exists] using
    (robust_iff hf (S ∪ T) (fun A => ∃ i, B i A)
      (fun A D h ⟨i,hi'⟩ => ⟨i,hm i A D h hi'⟩) a b)

theorem complement_equations (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> decide

def Equations {F : Type} (adj : F → F → Prop) (z : F → F → Bool)
    (x : F → Bool) : Prop :=
  ∀ a b, adj a b → xor (x a) (x b) = z a b

def DualFills {F : Type} (adj : F → F → Prop) (z : F → F → Bool)
    (A : Set F) : Prop :=
  ∃ x : F → Bool, Equations adj z x ∧ ∀ a, x a = true → a ∈ A

theorem dual_two_supports {F : Type} (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ x y, adj x y → h x = h y) → ∀ x y, h x = h y)
    (o : F) (z : F → F → Bool) (x : F → Bool) (hx : Equations adj z x)
    (A : Set F) :
    DualFills adj z A ↔
      ({a | x a = true} : Set F) ⊆ A ∨ ({a | x a = false} : Set F) ⊆ A := by
  constructor
  · rintro ⟨y,hy,hs⟩
    rcases two_fillings adj conn o z x y hx hy with he | he
    · left
      subst y
      exact hs
    · right
      intro a ha
      apply hs
      rw [he]
      change x a = false at ha
      simp [ha]
  · rintro (h | h)
    · exact ⟨x,hx,h⟩
    · refine ⟨fun a => !(x a),?_,?_⟩
      · intro a b hab
        exact (complement_equations (x a) (x b)).trans (hx a b hab)
      · intro a ha
        apply h
        change x a = false
        simpa using ha

theorem dual_no_support {F : Type} (adj : F → F → Prop)
    (z : F → F → Bool) (h : ¬ ∃ x, Equations adj z x) (A : Set F) :
    ¬ DualFills adj z A := by
  rintro ⟨x,hx,_⟩
  exact h ⟨x,hx⟩

variable [DecidableEq P]

def lowerRead (l f : P → V) (R : Finset P) (p : P) : V :=
  if p ∈ R then f p else l p

def upperRead (u f : P → V) (R : Finset P) (p : P) : V :=
  if p ∈ R then f p else u p

omit [Fintype P] in
theorem read_admissible {l u f : P → V} (hf : Admissible l u f) (R : Finset P) :
    Admissible (lowerRead l f R) (upperRead u f R) f := by
  refine ⟨hf.1,fun p => ?_⟩
  by_cases hp : p ∈ R
  · simp [lowerRead,upperRead,hp]
  · simpa [lowerRead,upperRead,hp] using hf.2 p

omit [Fintype P] in
theorem read_iff {l u f g : P → V} (hf : Admissible l u f) (R : Finset P) :
    Admissible (lowerRead l f R) (upperRead u f R) g ↔
    Admissible l u g ∧ ∀ p ∈ R, g p = f p := by
  constructor
  · intro hg
    have he : ∀ p ∈ R, g p = f p := by
      intro p hp
      have h := hg.2 p
      simp [lowerRead,upperRead,hp] at h
      exact le_antisymm h.2 h.1
    refine ⟨⟨hg.1,fun p => ?_⟩,he⟩
    by_cases hp : p ∈ R
    · rw [he p hp]; exact hf.2 p
    · simpa [lowerRead,upperRead,hp] using hg.2 p
  · rintro ⟨hg,he⟩
    refine ⟨hg.1,fun p => ?_⟩
    by_cases hp : p ∈ R
    · simp [lowerRead,upperRead,hp,he p hp]
    · simpa [lowerRead,upperRead,hp] using hg.2 p

omit [DecidableEq P] in
theorem hi_at (u : P → V) (p : P) (a : V) :
    hi u p ≤ a ↔ ∃ q, p ≤ q ∧ u q ≤ a := by
  classical
  unfold hi
  rw [Finset.inf'_le_iff]
  simp

omit [DecidableEq P] in
theorem lo_after (l : P → V) (p : P) (b : V) :
    b < lo l p ↔ ∃ q, q ≤ p ∧ b < l q := by
  classical
  unfold lo
  rw [← not_le, Finset.sup'_le_iff]
  push_neg
  simp

theorem birth_read {l u f : P → V} (hf : Admissible l u f)
    (R : Finset P) (p : P) (a : V) :
    hi (upperRead u f R) p ≤ a ↔
    hi u p ≤ a ∨ ∃ q ∈ R, p ≤ q ∧ f q ≤ a := by
  rw [hi_at,hi_at]
  constructor
  · rintro ⟨q,hpq,hq⟩
    by_cases hR : q ∈ R
    · exact Or.inr ⟨q,hR,hpq,by simpa [upperRead,hR] using hq⟩
    · exact Or.inl ⟨q,hpq,by simpa [upperRead,hR] using hq⟩
  · rintro (⟨q,hpq,hq⟩ | ⟨q,hR,hpq,hq⟩)
    · refine ⟨q,hpq,?_⟩
      by_cases hR : q ∈ R
      · simpa [upperRead,hR] using (hf.2 q).2.trans hq
      · simpa [upperRead,hR] using hq
    · exact ⟨q,hpq,by simpa [upperRead,hR] using hq⟩

theorem death_read {l u f : P → V} (hf : Admissible l u f)
    (R : Finset P) (p : P) (b : V) :
    b < lo (lowerRead l f R) p ↔
    b < lo l p ∨ ∃ q ∈ R, q ≤ p ∧ b < f q := by
  rw [lo_after,lo_after]
  constructor
  · rintro ⟨q,hqp,hq⟩
    by_cases hR : q ∈ R
    · exact Or.inr ⟨q,hR,hqp,by simpa [lowerRead,hR] using hq⟩
    · exact Or.inl ⟨q,hqp,by simpa [lowerRead,hR] using hq⟩
  · rintro (⟨q,hqp,hq⟩ | ⟨q,hR,hqp,hq⟩)
    · refine ⟨q,hqp,?_⟩
      by_cases hR : q ∈ R
      · simpa [lowerRead,hR] using hq.trans_le (hf.2 q).1
      · simpa [lowerRead,hR] using hq
    · exact ⟨q,hqp,by simpa [lowerRead,hR] using hq⟩

/-- Bs is the list of ALL global filling supports of the three
nonzero combinations (at most six on a connected closed surface).
The exact boundary-to-support bridge is stated separately. -/
def Bad (Bs : Finset (Finset P)) (A : Set P) : Prop :=
  ∃ B ∈ Bs, (↑B : Set P) ⊆ A

omit [PartialOrder P] [Fintype P] [DecidableEq P] in
theorem bad_mono (Bs : Finset (Finset P)) (A D : Set P)
    (h : A ⊆ D) : Bad Bs A → Bad Bs D := by
  rintro ⟨B,hB,hs⟩
  exact ⟨B,hB,hs.trans h⟩

def Covers {I O : Type} (hit : I → O → Prop) (Oset : Finset O) (R : Finset I) : Prop :=
  ∀ o ∈ Oset, ∃ q ∈ R, hit q o

instance {I O : Type} (hit : I → O → Prop) [DecidableRel hit]
    (Oset : Finset O) (R : Finset I) : Decidable (Covers hit Oset R) := by
  unfold Covers
  infer_instance

noncomputable def obligations (l u : P → V) (S : Finset P) (Bs : Finset (Finset P))
    (a b : V) : Finset (P ⊕ Finset P) := by
  classical
  exact (S.filter (fun p => ¬ hi u p ≤ a)).image Sum.inl ∪
    (Bs.filter (fun B => ∀ p ∈ B, lo l p ≤ b)).image Sum.inr

def hits (f : P → V) (a b : V) (q : P) : P ⊕ Finset P → Prop
  | .inl p => p ≤ q ∧ f q ≤ a
  | .inr B => ∃ p ∈ B, q ≤ p ∧ b < f q

theorem obligations_iff {l u f : P → V} (hf : Admissible l u f)
    (S : Finset P) (Bs : Finset (Finset P)) (a b : V) (R : Finset P) :
    (∀ g, Admissible l u g → (∀ p ∈ R, g p = f p) →
      (↑S : Set P) ⊆ sublevel g a ∧ ¬ Bad Bs (sublevel g b)) ↔
      Covers (hits f a b) (obligations l u S Bs a b) R := by
  classical
  have h0 := robust_iff (read_admissible hf R) (↑S : Set P) (Bad Bs) (bad_mono Bs) a b
  have h1 : (∀ g, Admissible l u g → (∀ p ∈ R, g p = f p) →
      (↑S : Set P) ⊆ sublevel g a ∧ ¬ Bad Bs (sublevel g b)) ↔
      (∀ g, Admissible (lowerRead l f R) (upperRead u f R) g →
      (↑S : Set P) ⊆ sublevel g a ∧ ¬ Bad Bs (sublevel g b)) := by
    constructor
    · intro h g hg
      exact h g ((read_iff hf R).mp hg).1 ((read_iff hf R).mp hg).2
    · intro h g hg he
      exact h g ((read_iff hf R).mpr ⟨hg,he⟩)
  rw [h1,h0]
  constructor
  · rintro ⟨hbirth,hdeath⟩ o ho
    cases o with
    | inl p =>
      have hp : p ∈ S ∧ ¬ hi u p ≤ a := by simpa [obligations] using ho
      have hh : hi (upperRead u f R) p ≤ a := hbirth hp.1
      exact ((birth_read hf R p a).mp hh).resolve_left hp.2
    | inr B =>
      have hB : B ∈ Bs ∧ ∀ p ∈ B, lo l p ≤ b := by simpa [obligations] using ho
      have hbad : ¬ ∀ p ∈ B, lo (lowerRead l f R) p ≤ b :=
        fun h => hdeath ⟨B,hB.1,fun p hp => h p hp⟩
      push_neg at hbad
      obtain ⟨p,hp,hp'⟩ := hbad
      obtain ⟨q,hq,hqp,hq'⟩ := ((death_read hf R p b).mp hp').resolve_left
        (not_lt_of_ge (hB.2 p hp))
      exact ⟨q,hq,p,hp,hqp,hq'⟩
  · intro hc
    refine ⟨?_,?_⟩
    · intro p hp
      change hi (upperRead u f R) p ≤ a
      apply (birth_read hf R p a).mpr
      by_cases h : hi u p ≤ a
      · exact Or.inl h
      · have ho : Sum.inl p ∈ obligations l u S Bs a b := by
          have hh : p ∈ S ∧ ¬ hi u p ≤ a := ⟨hp,h⟩
          simpa [obligations] using hh
        exact Or.inr (hc _ ho)
    · rintro ⟨B,hB,hfill⟩
      by_cases h : ∀ p ∈ B, lo l p ≤ b
      · have ho : Sum.inr B ∈ obligations l u S Bs a b := by
          have hh : B ∈ Bs ∧ ∀ p ∈ B, lo l p ≤ b := ⟨hB,h⟩
          simpa [obligations] using hh
        obtain ⟨q,hq,p,hp,hqp,hq'⟩ := hc _ ho
        exact (not_lt_of_ge (hfill hp)) ((death_read hf R p b).mpr
          (Or.inr ⟨q,hq,hqp,hq'⟩))
      · push_neg at h
        obtain ⟨p,hp,hp'⟩ := h
        exact (not_lt_of_ge (hfill hp)) ((death_read hf R p b).mpr (Or.inl hp'))

/-- A separate explicit bridge identifies the finite family of filling
supports with the three chain-boundary predicates. -/
theorem joint_certificate {l u f : P → V} (hf : Admissible l u f)
    (S T : Finset P) (Bs : Finset (Finset P)) (B : Fin 3 → Set P → Prop)
    (bridge : ∀ A, Bad Bs A ↔ ∃ i, B i A) (a b : V) (R : Finset P) :
    (∀ g, Admissible l u g → (∀ p ∈ R, g p = f p) →
      (↑(S ∪ T) : Set P) ⊆ sublevel g a ∧ ∀ i, ¬ B i (sublevel g b)) ↔
      Covers (hits f a b) (obligations l u (S ∪ T) Bs a b) R := by
  simpa only [bridge,not_exists] using obligations_iff hf (S ∪ T) Bs a b R

section Optimizer
variable {I O : Type} [DecidableEq I]

def cost (w : I → ℕ) (R : Finset I) : ℕ := ∑ q ∈ R, w q

theorem cover_reduce (hit : I → O → Prop) (Oset : Finset O)
    (R : Finset I) (h : Covers hit Oset R) :
    ∃ T ⊆ R, Covers hit Oset T ∧ T.card ≤ Oset.card := by
  classical
  choose q hq hhit using fun o : Oset => h o.val o.property
  let T := Oset.attach.image q
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hx
    exact hq o
  · intro o ho
    exact ⟨q ⟨o,ho⟩,Finset.mem_image.mpr ⟨⟨o,ho⟩,Finset.mem_attach _ _,rfl⟩,hhit ⟨o,ho⟩⟩
  · exact Finset.card_image_le.trans_eq Finset.card_attach

/-- Enumerate all allowed reading subsets of size at most the number
of obligations, filter by exact coverage, and return the minimum.
Top means impossible. Natural weights; real positive weights in text. -/
def coverMin (hit : I → O → Prop) [DecidableRel hit]
    (Oset : Finset O) (allowed : Finset I) (w : I → ℕ) : WithTop ℕ :=
  ((allowed.powerset.filter (fun R => R.card ≤ Oset.card ∧ Covers hit Oset R)).image
    (cost w)).min

theorem coverMin_le (hit : I → O → Prop) [DecidableRel hit]
    (Oset : Finset O) (allowed : Finset I) (w : I → ℕ)
    (R : Finset I) (hr : R ⊆ allowed) (hc : Covers hit Oset R) :
    coverMin hit Oset allowed w ≤ (cost w R : WithTop ℕ) := by
  obtain ⟨T,ht,hcover,hcard⟩ := cover_reduce hit Oset R hc
  have hcost : cost w T ≤ cost w R := by
    unfold cost
    exact Finset.sum_le_sum_of_subset ht
  unfold coverMin
  apply le_trans (Finset.min_le (Finset.mem_image.mpr ⟨T,?_,rfl⟩))
    (WithTop.coe_le_coe.mpr hcost)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans hr),hcard,hcover⟩

omit [DecidableEq I] in
theorem coverMin_attained (hit : I → O → Prop) [DecidableRel hit]
    (Oset : Finset O) (allowed : Finset I) (w : I → ℕ) (n : ℕ)
    (hn : coverMin hit Oset allowed w = (n : WithTop ℕ)) :
    ∃ R ⊆ allowed, Covers hit Oset R ∧ R.card ≤ Oset.card ∧ cost w R = n := by
  unfold coverMin at hn
  obtain ⟨R,hR,he⟩ := Finset.mem_image.mp (Finset.mem_of_min hn)
  have hh := Finset.mem_filter.mp hR
  exact ⟨R,Finset.mem_powerset.mp hh.1,hh.2.2,hh.2.1,he⟩

theorem coverMin_impossible (hit : I → O → Prop) [DecidableRel hit]
    (Oset : Finset O) (allowed : Finset I) (w : I → ℕ) :
    coverMin hit Oset allowed w = ⊤ ↔
      ¬ ∃ R ⊆ allowed, Covers hit Oset R := by
  constructor
  · rintro h ⟨R,hR,hc⟩
    have hh := coverMin_le hit Oset allowed w R hR hc
    rw [h] at hh
    exact (WithTop.coe_ne_top (a:=cost w R)) (top_le_iff.mp hh)
  · intro h
    unfold coverMin
    apply Finset.min_eq_top.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro n hn
    obtain ⟨R,hR,_⟩ := Finset.mem_image.mp hn
    have hh := Finset.mem_filter.mp hR
    exact h ⟨R,Finset.mem_powerset.mp hh.1,hh.2.2⟩

end Optimizer

/-- Concrete tetrahedron: the six filling supports for boundaries of
F0, F1 and their sum. All faces are late and birth is guaranteed. -/
def tetFill (i : Fin 6) : Finset (Fin 4) :=
  if i = 0 then {0} else if i = 1 then {1,2,3} else if i = 2 then {1}
  else if i = 3 then {0,2,3} else if i = 4 then {0,1} else {2,3}

def tetHit (q : Fin 4) (i : Fin 6) : Prop := q ∈ tetFill i
instance : DecidableRel tetHit := fun q i => inferInstanceAs (Decidable (q ∈ tetFill i))

theorem tet_individual_one :
    coverMin tetHit {0,1} Finset.univ (fun _ => 1) = (2 : WithTop ℕ) := by decide

theorem tet_individual_two :
    coverMin tetHit {2,3} Finset.univ (fun _ => 1) = (2 : WithTop ℕ) := by decide

theorem tet_joint :
    coverMin tetHit Finset.univ Finset.univ (fun _ => 1) = (3 : WithTop ℕ) := by decide

#print axioms three_robust
#print axioms dual_two_supports
#print axioms dual_no_support
#print axioms read_iff
#print axioms birth_read
#print axioms death_read
#print axioms obligations_iff
#print axioms joint_certificate
#print axioms cover_reduce
#print axioms coverMin_le
#print axioms coverMin_attained
#print axioms coverMin_impossible
#print axioms tet_individual_one
#print axioms tet_individual_two
#print axioms tet_joint

theorem tet_read01_not_joint :
    Covers tetHit {0,1} {0,1} ∧ Covers tetHit {2,3} {0,1} ∧
    ¬ Covers tetHit Finset.univ {0,1} := by decide

#print axioms tet_read01_not_joint

/-- The verified minimizer applied to the actual three-predicate
certificate, with a stated bridge to all filling supports. -/
theorem joint_minimum_spec {l u f : P → V} (hf : Admissible l u f)
    (S T : Finset P) (Bs : Finset (Finset P)) (B : Fin 3 → Set P → Prop)
    (bridge : ∀ A, Bad Bs A ↔ ∃ i, B i A)
    (a b : V) [DecidableRel (hits f a b)] (allowed : Finset P) (w : P → ℕ) :
    let Cert := fun R : Finset P => ∀ g, Admissible l u g →
      (∀ p ∈ R, g p = f p) →
      (↑(S ∪ T) : Set P) ⊆ sublevel g a ∧ ∀ i, ¬ B i (sublevel g b)
    let m := coverMin (hits f a b) (obligations l u (S ∪ T) Bs a b) allowed w
    (∀ R ⊆ allowed, Cert R → m ≤ (cost w R : WithTop ℕ)) ∧
    (∀ n : ℕ, m = (n : WithTop ℕ) →
      ∃ R ⊆ allowed, Cert R ∧ cost w R = n) ∧
    (m = ⊤ ↔ ¬ ∃ R ⊆ allowed, Cert R) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro R hR hc
    exact coverMin_le _ _ _ _ R hR ((joint_certificate hf S T Bs B bridge a b R).mp hc)
  · intro n hn
    obtain ⟨R,hR,hc,_,he⟩ := coverMin_attained _ _ _ _ n hn
    exact ⟨R,hR,(joint_certificate hf S T Bs B bridge a b R).mpr hc,he⟩
  · rw [coverMin_impossible]
    simp only [joint_certificate hf S T Bs B bridge a b]

omit [Fintype P] [DecidableEq P] in
theorem early_late_disjoint (f : P → V) (a b : V) (hab : a ≤ b)
    (q p : P) (B : Finset P) :
    ¬ (hits f a b q (.inl p) ∧ hits f a b q (.inr B)) := by
  rintro ⟨⟨_,he⟩,_,_,_,hl⟩
  exact (not_lt_of_ge (he.trans hab)) hl

#print axioms joint_minimum_spec
#print axioms early_late_disjoint

/-- Boolean coefficients encode the three nonzero pairs over F2. -/
theorem pair_test {G : Type} [AddZeroClass G] (x y : G) :
    (∀ s t : Bool, s=true ∨ t=true →
      (if s then x else 0)+(if t then y else 0)≠0) ↔
    x≠0 ∧ y≠0 ∧ x+y≠0 := by
  constructor
  · intro h
    exact ⟨by simpa using h true false (Or.inl rfl),
      by simpa using h false true (Or.inr rfl),
      by simpa using h true true (Or.inl rfl)⟩
  · rintro ⟨hx,hy,hxy⟩ s t h
    cases s <;> cases t <;> simp_all


section FiniteDual
variable {F : Type} [Fintype F]
def facesOf (x : F → Bool) : Finset F := Finset.univ.filter (fun i => x i=true)

def FaceFills (adj : F → F → Prop) (z : F → F → Bool)
    (face : F → P) (K : Set P) : Prop :=
  ∃ x, Equations adj z x ∧ ∀ i, x i=true → face i∈K

omit [Fintype F] in
theorem complement_solves {adj : F → F → Prop} {z : F → F → Bool}
    {x : F → Bool} (hx : Equations adj z x) : Equations adj z (fun i => !x i) := by
  intro i j hij
  have h := hx i j hij
  cases hi' : x i <;> cases hj : x j <;> simp_all

omit [PartialOrder P] [Fintype P] in
theorem dual_two (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : F → F → Bool) (x : F → Bool) (hx : Equations adj z x)
    (face : F → P) (K : Set P) :
    FaceFills adj z face K ↔
      Bad { (facesOf x).image face, (facesOf (fun i => !x i)).image face } K := by
  classical
  have hs (y : F → Bool) :
      (↑((facesOf y).image face) : Set P) ⊆ K ↔
        ∀ i, y i=true → face i∈K := by
    constructor
    · intro h i hi'
      exact h (Finset.mem_image.mpr ⟨i,by simp [facesOf,hi'],rfl⟩)
    · intro h p hp
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hp
      exact h i (by simpa [facesOf] using hi')
  constructor
  · rintro ⟨y,hy,hK⟩
    rcases two_fillings adj conn o z x y hx hy with h | h
    · subst y
      exact ⟨_,by simp,(hs x).mpr hK⟩
    · subst y
      exact ⟨_,by simp,(hs (fun i => !x i)).mpr hK⟩
  · rintro ⟨D,hD,hK⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hD
    rcases hD with h | h
    · subst D
      exact ⟨x,hx,(hs x).mp hK⟩
    · subst D
      exact ⟨_,complement_solves hx,(hs (fun i => !x i)).mp hK⟩

omit [PartialOrder P] [Fintype P] [DecidableEq P] [Fintype F] in
theorem dual_none (adj : F → F → Prop) (z : F → F → Bool)
    (hn : ¬ ∃ x, Equations adj z x) (face : F → P) (K : Set P) :
    ¬ FaceFills adj z face K := by
  rintro ⟨x,hx,_⟩
  exact hn ⟨x,hx⟩

/- Existence of a list of at most six filling supports; the actual
simplicial-boundary interpretation of the dual equations is external. -/
omit [PartialOrder P] [Fintype P] in
theorem dual_family (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : Fin 3 → F → F → Bool) (face : F → P) :
    ∃ B : Finset (Finset P), B.card≤6 ∧
      ∀ K : Set P, (∃ i, FaceFills adj (z i) face K) ↔ Bad B K := by
  classical
  have h (i : Fin 3) : ∃ B : Finset (Finset P), B.card≤2 ∧
      ∀ K : Set P, FaceFills adj (z i) face K ↔ Bad B K := by
    by_cases hsol : ∃ x, Equations adj (z i) x
    · obtain ⟨x,hx⟩ := hsol
      refine ⟨{(facesOf x).image face,(facesOf (fun j => !x j)).image face},?_,?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · exact dual_two adj conn o (z i) x hx face
    · exact ⟨∅,by simp,fun K => by simp [Bad,dual_none adj (z i) hsol face K]⟩
  choose B hcard hB using h
  refine ⟨B 0 ∪ B 1 ∪ B 2,?_,?_⟩
  · have h01 := Finset.card_union_le (B 0) (B 1)
    have h012 := Finset.card_union_le (B 0 ∪ B 1) (B 2)
    have h0 := hcard 0
    have h1 := hcard 1
    have h2 := hcard 2
    omega
  · intro K
    simp only [hB,Bad,Finset.mem_union]
    constructor
    · rintro ⟨i,D,hD,hK⟩
      fin_cases i
      · exact ⟨D,Or.inl (Or.inl hD),hK⟩
      · exact ⟨D,Or.inl (Or.inr hD),hK⟩
      · exact ⟨D,Or.inr hD,hK⟩
    · rintro ⟨D,(hD | hD) | hD,hK⟩
      · exact ⟨0,D,hD,hK⟩
      · exact ⟨1,D,hD,hK⟩
      · exact ⟨2,D,hD,hK⟩
/-- Integrated construction of at most six filling supports from the
three dual systems. The only geometric bridge identifies the actual
chain-boundary predicate with the binary dual equations. -/
theorem joint_dual_certificate (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : Fin 3 → F → F → Bool) (face : F → P)
    {l u f : P → V} (hf : Admissible l u f)
    (S T : Finset P) (B : Fin 3 → Set P → Prop)
    (geometric : ∀ i A, B i A ↔ FaceFills adj (z i) face A)
    (a b : V) :
    ∃ Bs : Finset (Finset P), Bs.card ≤ 6 ∧
      (∀ A, Bad Bs A ↔ ∃ i, B i A) ∧
      ∀ R : Finset P,
        (∀ g, Admissible l u g → (∀ p ∈ R, g p = f p) →
          (↑(S ∪ T) : Set P) ⊆ sublevel g a ∧ ∀ i, ¬ B i (sublevel g b)) ↔
          Covers (hits f a b) (obligations l u (S ∪ T) Bs a b) R := by
  obtain ⟨Bs,hcard,hB⟩ := dual_family adj conn o z face
  have bridge (A : Set P) : Bad Bs A ↔ ∃ i, B i A := by
    rw [← hB A]
    simp only [geometric]
  exact ⟨Bs,hcard,bridge,fun R => joint_certificate hf S T Bs B bridge a b R⟩

end FiniteDual

#print axioms joint_dual_certificate
#print axioms pair_test
#print axioms dual_family
end PersistenceCertificates.JointCycles

namespace PersistenceCertificates.Joint
open Set
set_option autoImplicit false
set_option warningAsError true

/-- Boolean coefficients encode the three nonzero pairs over F2. -/
theorem pair_test {G : Type} [AddZeroClass G] (x y : G) :
    (∀ s t : Bool, s=true ∨ t=true →
      (if s then x else 0)+(if t then y else 0)≠0) ↔
    x≠0 ∧ y≠0 ∧ x+y≠0 := by
  constructor
  · intro h
    exact ⟨by simpa using h true false (Or.inl rfl),
      by simpa using h false true (Or.inr rfl),
      by simpa using h true true (Or.inl rfl)⟩
  · rintro ⟨hx,hy,hxy⟩ s t h
    cases s <;> cases t <;> simp_all

variable {P V : Type} [PartialOrder P] [Fintype P] [LinearOrder V]

theorem robust_three {l u f : P → V} (hf : Admissible l u f)
    (S : Set P) (Fills : Fin 3 → Set P → Prop)
    (hm : ∀ i A B, A⊆B → Fills i A → Fills i B) (a b : V) :
    (∀ g, Admissible l u g → S⊆sublevel g a ∧
      ∀ i, ¬ Fills i (sublevel g b)) ↔
    S⊆sublevel (hi u) a ∧ ∀ i, ¬ Fills i (sublevel (lo l) b) := by
  have h := robust_iff hf S (fun K => ∃ i, Fills i K)
    (fun A B hAB ⟨i,hi'⟩ => ⟨i,hm i A B hAB hi'⟩) a b
  simpa only [not_exists] using h

section Dual
variable {F : Type} [Fintype F] [DecidableEq F]
def Solves (adj : F → F → Prop) (z : F → F → Bool) (x : F → Bool) : Prop :=
  ∀ i j, adj i j → xor (x i) (x j)=z i j

def facesOf (x : F → Bool) : Finset F := Finset.univ.filter (fun i => x i=true)

def DualFills (adj : F → F → Prop) (z : F → F → Bool)
    (face : F → P) (K : Set P) : Prop :=
  ∃ x, Solves adj z x ∧ ∀ i, x i=true → face i∈K

def ListedFills [DecidableEq P] (B : Finset (Finset P)) (K : Set P) : Prop :=
  ∃ D∈B, (↑D : Set P) ⊆ K

omit [Fintype F] [DecidableEq F] in
theorem complement_solves {adj : F → F → Prop} {z : F → F → Bool}
    {x : F → Bool} (hx : Solves adj z x) : Solves adj z (fun i => !x i) := by
  intro i j hij
  have h := hx i j hij
  cases hi' : x i <;> cases hj : x j <;> simp_all

omit [PartialOrder P] [Fintype P] [DecidableEq F] in
theorem dual_two [DecidableEq P] (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : F → F → Bool) (x : F → Bool) (hx : Solves adj z x)
    (face : F → P) (K : Set P) :
    DualFills adj z face K ↔
      ListedFills { (facesOf x).image face, (facesOf (fun i => !x i)).image face } K := by
  classical
  have hs (y : F → Bool) :
      (↑((facesOf y).image face) : Set P) ⊆ K ↔
        ∀ i, y i=true → face i∈K := by
    constructor
    · intro h i hi'
      exact h (Finset.mem_image.mpr ⟨i,by simp [facesOf,hi'],rfl⟩)
    · intro h p hp
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hp
      exact h i (by simpa [facesOf] using hi')
  constructor
  · rintro ⟨y,hy,hK⟩
    rcases two_fillings adj conn o z x y hx hy with h | h
    · subst y
      exact ⟨_,by simp,(hs x).mpr hK⟩
    · subst y
      exact ⟨_,by simp,(hs (fun i => !x i)).mpr hK⟩
  · rintro ⟨D,hD,hK⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hD
    rcases hD with h | h
    · subst D
      exact ⟨x,hx,(hs x).mp hK⟩
    · subst D
      exact ⟨_,complement_solves hx,(hs (fun i => !x i)).mp hK⟩

omit [PartialOrder P] [Fintype P] [Fintype F] [DecidableEq F] in
theorem dual_none (adj : F → F → Prop) (z : F → F → Bool)
    (hn : ¬ ∃ x, Solves adj z x) (face : F → P) (K : Set P) :
    ¬ DualFills adj z face K := by
  rintro ⟨x,hx,_⟩
  exact hn ⟨x,hx⟩

omit [PartialOrder P] [Fintype P] [DecidableEq F] in
/-- Existence of a list of at most six filling supports; the actual
simplicial-boundary interpretation of the dual equations is external. -/
theorem dual_family [DecidableEq P] (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : Fin 3 → F → F → Bool) (face : F → P) :
    ∃ B : Finset (Finset P), B.card≤6 ∧
      ∀ K : Set P, (∃ i, DualFills adj (z i) face K) ↔ ListedFills B K := by
  classical
  have h (i : Fin 3) : ∃ B : Finset (Finset P), B.card≤2 ∧
      ∀ K : Set P, DualFills adj (z i) face K ↔ ListedFills B K := by
    by_cases hsol : ∃ x, Solves adj (z i) x
    · obtain ⟨x,hx⟩ := hsol
      refine ⟨{(facesOf x).image face,(facesOf (fun j => !x j)).image face},?_,?_⟩
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · exact dual_two adj conn o (z i) x hx face
    · exact ⟨∅,by simp,fun K => by simp [ListedFills,dual_none adj (z i) hsol face K]⟩
  choose B hcard hB using h
  refine ⟨B 0 ∪ B 1 ∪ B 2,?_,?_⟩
  · have h01 := Finset.card_union_le (B 0) (B 1)
    have h012 := Finset.card_union_le (B 0 ∪ B 1) (B 2)
    have h0 := hcard 0
    have h1 := hcard 1
    have h2 := hcard 2
    omega
  · intro K
    simp only [hB,ListedFills,Finset.mem_union]
    constructor
    · rintro ⟨i,D,hD,hK⟩
      fin_cases i
      · exact ⟨D,Or.inl (Or.inl hD),hK⟩
      · exact ⟨D,Or.inl (Or.inr hD),hK⟩
      · exact ⟨D,Or.inr hD,hK⟩
    · rintro ⟨D,(hD | hD) | hD,hK⟩
      · exact ⟨0,D,hD,hK⟩
      · exact ⟨1,D,hD,hK⟩
      · exact ⟨2,D,hD,hK⟩
end Dual

variable [DecidableEq P]

def tight (u f : P → V) (S : Finset P) : P → V :=
  fun p => if p∈S then f p else u p

omit [Fintype P] in
theorem tight_admissible {l u f : P → V} (hf : Admissible l u f) (S : Finset P) :
    Admissible (tight l f S) (tight u f S) f := by
  refine ⟨hf.1,fun p => ?_⟩
  by_cases h : p∈S <;> simp [tight,h,hf.2 p]

omit [DecidableEq P] in
theorem hi_threshold (u : P → V) (p : P) (a : V) :
    hi u p≤a ↔ ∃ q, p≤q ∧ u q≤a := by
  classical
  unfold hi
  rw [Finset.inf'_le_iff]
  simp

omit [DecidableEq P] in
theorem lo_threshold (l : P → V) (p : P) (b : V) :
    b<lo l p ↔ ∃ q, q≤p ∧ b<l q := by
  classical
  unfold lo
  rw [Finset.lt_sup'_iff]
  simp

theorem early_read {l u f : P → V} (hf : Admissible l u f)
    (S : Finset P) (p : P) (a : V) :
    hi (tight u f S) p≤a ↔ hi u p≤a ∨ ∃ q∈S, p≤q ∧ f q≤a := by
  rw [hi_threshold,hi_threshold]
  constructor
  · rintro ⟨q,hpq,hq⟩
    by_cases h : q∈S
    · exact Or.inr ⟨q,h,hpq,by simpa [tight,h] using hq⟩
    · exact Or.inl ⟨q,hpq,by simpa [tight,h] using hq⟩
  · rintro (⟨q,hpq,hq⟩ | ⟨q,hS,hpq,hq⟩)
    · refine ⟨q,hpq,?_⟩
      by_cases h : q∈S
      · simpa [tight,h] using (hf.2 q).2.trans hq
      · simpa [tight,h] using hq
    · exact ⟨q,hpq,by simpa [tight,hS] using hq⟩

theorem late_read {l u f : P → V} (hf : Admissible l u f)
    (S : Finset P) (p : P) (b : V) :
    b<lo (tight l f S) p ↔ b<lo l p ∨ ∃ q∈S, q≤p ∧ b<f q := by
  rw [lo_threshold,lo_threshold]
  constructor
  · rintro ⟨q,hqp,hq⟩
    by_cases h : q∈S
    · exact Or.inr ⟨q,h,hqp,by simpa [tight,h] using hq⟩
    · exact Or.inl ⟨q,hqp,by simpa [tight,h] using hq⟩
  · rintro (⟨q,hqp,hq⟩ | ⟨q,hS,hqp,hq⟩)
    · refine ⟨q,hqp,?_⟩
      by_cases h : q∈S
      · simpa [tight,h] using hq.trans_le (hf.2 q).1
      · simpa [tight,h] using hq
    · exact ⟨q,hqp,by simpa [tight,hS] using hq⟩

noncomputable def earlyCandidates (f : P → V) (a : V) (p : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun q => p≤q ∧ f q≤a)

noncomputable def lateCandidates (f : P → V) (b : V) (D : Finset P) : Finset P := by
  classical
  exact Finset.univ.filter (fun q => b<f q ∧ ∃ p∈D, q≤p)

noncomputable def needs (l u f : P → V) (a b : V)
    (E : Finset P) (B : Finset (Finset P)) : Finset (Finset P) := by
  classical
  exact ((E.filter (fun p => ¬ hi u p≤a)).image (earlyCandidates f a)) ∪
    ((B.filter (fun D => ∀ p∈D, lo l p≤b)).image (lateCandidates f b))

def Hits (R : Finset (Finset P)) (S : Finset P) : Prop :=
  ∀ D∈R, ∃ q∈S, q∈D

theorem obligations_iff {l u f : P → V} (hf : Admissible l u f)
    (a b : V) (E : Finset P) (B : Finset (Finset P)) (S : Finset P) :
    (∀ g, Admissible (tight l f S) (tight u f S) g →
      (↑E : Set P)⊆sublevel g a ∧ ¬ ListedFills B (sublevel g b)) ↔
      Hits (needs l u f a b E B) S := by
  classical
  rw [robust_iff (tight_admissible hf S) (↑E : Set P) (ListedFills B)
    (fun A C hAC ⟨D,hD,hsub⟩ => ⟨D,hD,hsub.trans hAC⟩) a b]
  constructor
  · rintro ⟨he,hb⟩ D hD
    simp only [needs,Finset.mem_union,Finset.mem_image,Finset.mem_filter] at hD
    rcases hD with ⟨p,⟨hp,hn⟩,rfl⟩ | ⟨A,⟨hA,ha⟩,rfl⟩
    · rcases (early_read hf S p a).mp (he hp) with h | ⟨q,hq,hpq,hqa⟩
      · exact False.elim (hn h)
      · exact ⟨q,hq,by simp [earlyCandidates,hpq,hqa]⟩
    · have hex : ∃ p∈A, b<lo (tight l f S) p := by
        by_contra hn
        push_neg at hn
        exact hb ⟨A,hA,fun p hp => hn p hp⟩
      obtain ⟨p,hp,hp'⟩ := hex
      rcases (late_read hf S p b).mp hp' with h | ⟨q,hq,hqp,hqb⟩
      · exact False.elim ((not_lt_of_ge (ha p hp)) h)
      · exact ⟨q,hq,by simp only [lateCandidates,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨hqb,p,hp,hqp⟩⟩
  · intro h
    constructor
    · intro p hp
      apply (early_read hf S p a).mpr
      by_cases hp' : hi u p≤a
      · exact Or.inl hp'
      · have hmem : earlyCandidates f a p∈needs l u f a b E B := by
          simp only [needs,Finset.mem_union,Finset.mem_image,Finset.mem_filter]
          exact Or.inl ⟨p,⟨hp,hp'⟩,rfl⟩
        obtain ⟨q,hq,hq'⟩ := h _ hmem
        have hv : p≤q ∧ f q≤a := by simpa [earlyCandidates] using hq'
        exact Or.inr ⟨q,hq,hv⟩
    · rintro ⟨D,hD,hsub⟩
      by_cases ha : ∀ p∈D, lo l p≤b
      · have hmem : lateCandidates f b D∈needs l u f a b E B := by
          simp only [needs,Finset.mem_union,Finset.mem_image,Finset.mem_filter]
          exact Or.inr ⟨D,⟨hD,ha⟩,rfl⟩
        obtain ⟨q,hq,hq'⟩ := h _ hmem
        obtain ⟨hqb,p,hp,hqp⟩ : b<f q ∧ ∃ p∈D, q≤p := by simpa [lateCandidates] using hq'
        exact (not_lt_of_ge (hsub hp)) ((late_read hf S p b).mpr (Or.inr ⟨q,hq,hqp,hqb⟩))
      · push_neg at ha
        obtain ⟨p,hp,hp'⟩ := ha
        exact (not_lt_of_ge (hsub hp)) ((late_read hf S p b).mpr (Or.inl hp'))

#print axioms pair_test
#print axioms robust_three
#print axioms complement_solves
#print axioms dual_two
#print axioms dual_none
#print axioms dual_family
#print axioms tight_admissible
#print axioms early_read
#print axioms late_read
#print axioms obligations_iff
end PersistenceCertificates.Joint


namespace PersistenceCertificates.Joint
open Set
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Algorithm
variable {Q O : Type} [DecidableEq Q] [DecidableEq O]

def Within : Option ℕ → ℕ → Prop
  | none,_ => False
  | some n,k => n≤k

def best : Option ℕ → Option ℕ → Option ℕ
  | none,y => y
  | x,none => x
  | some x,some y => some (min x y)

def pay (c : ℕ) (x : Option ℕ) : Option ℕ := x.map (fun n => c+n)

theorem within_best (x y : Option ℕ) (k : ℕ) :
    Within (best x y) k ↔ Within x k ∨ Within y k := by
  cases x <;> cases y <;> simp [best,Within,min_le_iff]

theorem within_pay (c : ℕ) (x : Option ℕ) (k : ℕ) :
    Within (pay c x) k ↔ ∃ j, Within x j ∧ c+j≤k := by
  cases x with
  | none => simp [pay,Within]
  | some n =>
    change c+n≤k ↔ ∃ j : ℕ, n≤j ∧ c+j≤k
    constructor
    · intro h
      exact ⟨n,le_rfl,h⟩
    · rintro ⟨j,hj,h⟩
      omega

/-- Include/exclude recurrence on remaining obligations, not on
completions. Memoization on (suffix, R) is a computational refinement. -/
def dp (cover : Q → Finset O) (cost : Q → ℕ) :
    List Q → Finset O → Option ℕ
  | [],R => if R=∅ then some 0 else none
  | q::qs,R => best (dp cover cost qs R)
      (pay (cost q) (dp cover cost qs (R \ cover q)))

def Covers (cover : Q → Finset O) (R : Finset O) (S : Finset Q) : Prop :=
  ∀ o∈R, ∃ q∈S, o∈cover q

/-- Independent specification: an actual finite set of inspections
inside the offered list, meeting all obligations and the budget. -/
def Feasible (cover : Q → Finset O) (cost : Q → ℕ)
    (items : List Q) (R : Finset O) (k : ℕ) : Prop :=
  ∃ S : Finset Q, S⊆items.toFinset ∧ Covers cover R S ∧ (∑ q∈S, cost q)≤k

theorem dp_optimal (cover : Q → Finset O) (cost : Q → ℕ)
    (items : List Q) (R : Finset O) (k : ℕ) :
    Within (dp cover cost items R) k ↔ Feasible cover cost items R k := by
  induction items generalizing R k with
  | nil =>
    by_cases hR : R=∅
    · subst R
      constructor
      · intro _
        exact ⟨∅,by simp,by simp [Covers],by simp⟩
      · intro _
        simp [dp,Within]
    · constructor
      · intro h
        simp [dp,hR,Within] at h
      · rintro ⟨S,hS,hcov,_⟩
        exfalso
        apply hR
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro o ho
        obtain ⟨q,hq,_⟩ := hcov o ho
        simpa using hS hq
  | cons q qs ih =>
    simp only [dp,within_best,within_pay,ih,Feasible]
    constructor
    · rintro (⟨S,hS,hcov,hcost⟩ | ⟨j,⟨S,hS,hcov,hcost⟩,hbudget⟩)
      · refine ⟨S,?_,hcov,hcost⟩
        intro x hx
        simp only [List.toFinset_cons,Finset.mem_insert]
        exact Or.inr (hS hx)
      · refine ⟨insert q S,?_,?_,?_⟩
        · intro x hx
          simp only [List.toFinset_cons,Finset.mem_insert] at *
          exact hx.imp_right (fun hx' => hS hx')
        · intro o ho
          by_cases hc : o∈cover q
          · exact ⟨q,Finset.mem_insert_self _ _,hc⟩
          · obtain ⟨x,hx,ho'⟩ := hcov o (Finset.mem_sdiff.mpr ⟨ho,hc⟩)
            exact ⟨x,Finset.mem_insert_of_mem hx,ho'⟩
        · by_cases hq : q∈S
          · rw [Finset.insert_eq_of_mem hq]
            omega
          · rw [Finset.sum_insert hq]
            omega
    · rintro ⟨S,hS,hcov,hcost⟩
      by_cases hq : q∈S
      · right
        refine ⟨∑ x∈S.erase q,cost x,⟨S.erase q,?_,?_,le_rfl⟩,?_⟩
        · intro x hx
          have hh := hS (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_cons,Finset.mem_insert] at hh
          exact hh.resolve_left (Finset.ne_of_mem_erase hx)
        · intro o ho
          obtain ⟨x,hx,hx'⟩ := hcov o (Finset.mem_sdiff.mp ho).1
          have hne : x≠q := by
            intro he
            subst x
            exact (Finset.mem_sdiff.mp ho).2 hx'
          exact ⟨x,Finset.mem_erase.mpr ⟨hne,hx⟩,hx'⟩
        · have he := Finset.sum_erase_add S cost hq
          omega
      · left
        refine ⟨S,?_,hcov,hcost⟩
        intro x hx
        have hh := hS hx
        simp only [List.toFinset_cons,Finset.mem_insert] at hh
        exact hh.resolve_left (fun he => hq (he ▸ hx))

theorem hit_dp_optimal {P : Type} [DecidableEq P]
    (R : Finset (Finset P)) (cost : P → ℕ) (items : List P) (k : ℕ) :
    Within (dp (fun q => R.filter (fun D => q∈D)) cost items R) k ↔
    ∃ S : Finset P, S⊆items.toFinset ∧ Hits R S ∧ (∑ q∈S,cost q)≤k := by
  rw [dp_optimal]
  simp only [Feasible,Covers,Hits,Finset.mem_filter]
  constructor
  · rintro ⟨S,hS,h,hc⟩
    exact ⟨S,hS,fun D hD => by
      obtain ⟨q,hq,_,hqd⟩ := h D hD
      exact ⟨q,hq,hqd⟩,hc⟩
  · rintro ⟨S,hS,h,hc⟩
    exact ⟨S,hS,fun D hD => by
      obtain ⟨q,hq,hqd⟩ := h D hD
      exact ⟨q,hq,hD,hqd⟩,hc⟩

end Algorithm

variable {P V : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [LinearOrder V]

/-- End-to-end optimality for interval observations and a supplied
exact finite filling family for the three chains. Integer positive
costs are a special case of the natural costs allowed here. -/
theorem joint_minimum {l u f : P → V} (hf : Admissible l u f)
    (a b : V) (E : Finset P) (B : Finset (Finset P))
    (Fills : Fin 3 → Set P → Prop)
    (hB : ∀ K, (∃ i, Fills i K) ↔ ListedFills B K)
    (cost : P → ℕ) (items : List P) (k : ℕ) :
    Within (dp (fun q => (needs l u f a b E B).filter (fun D => q∈D))
      cost items (needs l u f a b E B)) k ↔
    ∃ S : Finset P, S⊆items.toFinset ∧
      (∀ g, Admissible (tight l f S) (tight u f S) g →
        (↑E : Set P)⊆sublevel g a ∧ ∀ i, ¬ Fills i (sublevel g b)) ∧
      (∑ q∈S,cost q)≤k := by
  rw [hit_dp_optimal]
  constructor
  · rintro ⟨S,hS,h,hc⟩
    refine ⟨S,hS,?_,hc⟩
    intro g hg
    have hh := (obligations_iff hf a b E B S).mpr h g hg
    exact ⟨hh.1,fun i hi' => hh.2 ((hB _).mp ⟨i,hi'⟩)⟩
  · rintro ⟨S,hS,h,hc⟩
    refine ⟨S,hS,(obligations_iff hf a b E B S).mp ?_,hc⟩
    intro g hg
    have hh := h g hg
    refine ⟨hh.1,fun hfill => ?_⟩
    obtain ⟨i,hi'⟩ := (hB _).mpr hfill
    exact hh.2 i hi'

namespace Tetra
-- Faces 0,1,2,3. All edges are guaranteed, every actual face value is
-- 2, interval [0,2], b=1, and every inspection costs 1.
def B0 : Finset (Finset (Fin 4)) := {{0},{1,2,3}}
def B1 : Finset (Finset (Fin 4)) := {{1},{0,2,3}}
def Bsum : Finset (Finset (Fin 4)) := {{0,1},{2,3}}
def solve (R : Finset (Finset (Fin 4))) : Option ℕ :=
  dp (fun q => R.filter (fun D => q∈D)) (fun _ => 1) [0,1,2,3] R

theorem individual_zero : solve B0=some 2 := by decide
theorem individual_one : solve B1=some 2 := by decide
theorem independent_two : solve (B0∪B1∪Bsum)=some 3 := by decide
theorem individual_not_joint :
    Hits B0 ({0,1} : Finset (Fin 4)) ∧ Hits B1 {0,1} ∧
      ¬ Hits (B0∪B1∪Bsum) {0,1} := by
  unfold Hits
  decide

#print axioms individual_zero
#print axioms individual_one
#print axioms independent_two
#print axioms individual_not_joint
end Tetra

#print axioms dp_optimal
#print axioms hit_dp_optimal
#print axioms joint_minimum
end PersistenceCertificates.Joint


namespace PersistenceCertificates.Joint
open Set
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

variable {P V : Type} [PartialOrder P] [Fintype P] [DecidableEq P] [LinearOrder V]

omit [Fintype P] in
theorem tight_read_iff {l u f g : P → V} (hf : Admissible l u f)
    (S : Finset P) :
    Admissible (tight l f S) (tight u f S) g ↔
    Admissible l u g ∧ ∀ p∈S, g p=f p := by
  constructor
  · intro h
    have he : ∀ p∈S, g p=f p := by
      intro p hp
      have hh := h.2 p
      simp only [tight,if_pos hp] at hh
      exact le_antisymm hh.2 hh.1
    refine ⟨⟨h.1,fun p => ?_⟩,he⟩
    by_cases hp : p∈S
    · rw [he p hp]
      exact hf.2 p
    · simpa [tight,hp] using h.2 p
  · rintro ⟨h,he⟩
    refine ⟨h.1,fun p => ?_⟩
    by_cases hp : p∈S
    · simp [tight,hp,he p hp]
    · simpa [tight,hp] using h.2 p

/-- The dual graph and its filling interpretation are explicit.
No simplicial homology or boundary operator is postulated internally. -/
theorem joint_dual_minimum {l u f : P → V} (hf : Admissible l u f)
    {F : Type} [Fintype F] (adj : F → F → Prop)
    (conn : ∀ h : F → Bool, (∀ i j, adj i j → h i=h j) → ∀ i j, h i=h j)
    (o : F) (z : Fin 3 → F → F → Bool) (face : F → P)
    (Fills : Fin 3 → Set P → Prop)
    (bridge : ∀ i K, Fills i K ↔ DualFills adj (z i) face K)
    (a b : V) (E : Finset P) (cost : P → ℕ) (items : List P) :
    ∃ B : Finset (Finset P), B.card≤6 ∧ ∀ k : ℕ,
      Within (dp (fun q => (needs l u f a b E B).filter (fun D => q∈D))
        cost items (needs l u f a b E B)) k ↔
      ∃ S : Finset P, S⊆items.toFinset ∧
        (∀ g, Admissible l u g → (∀ p∈S, g p=f p) →
          (↑E : Set P)⊆sublevel g a ∧ ∀ i, ¬ Fills i (sublevel g b)) ∧
        (∑ q∈S,cost q)≤k := by
  classical
  obtain ⟨B,hcard,hB⟩ := dual_family adj conn o z face
  have hB' : ∀ K : Set P, (∃ i, Fills i K) ↔ ListedFills B K := by
    intro K
    simp only [bridge]
    exact hB K
  refine ⟨B,hcard,fun k => ?_⟩
  simpa only [tight_read_iff hf,and_imp] using
    joint_minimum hf a b E B Fills hB' cost items k

#print axioms tight_read_iff
#print axioms joint_dual_minimum
end PersistenceCertificates.Joint


namespace PersistenceCertificates.Many
open Set
open scoped BigOperators Matrix
set_option autoImplicit false
set_option warningAsError true

/-- Arbitrarily many forbidden combinations; no enumeration assumption. -/
theorem robust_many {P V I : Type} [PartialOrder P] [Fintype P] [LinearOrder V]
    {l u f : P → V} (hf : Admissible l u f) (S : Set P)
    (Fills : I → Set P → Prop)
    (hm : ∀ i A B, A ⊆ B → Fills i A → Fills i B) (a b : V) :
    (∀ g, Admissible l u g → S ⊆ sublevel g a ∧
      ∀ i, ¬ Fills i (sublevel g b)) ↔
    S ⊆ sublevel (hi u) a ∧ ∀ i, ¬ Fills i (sublevel (lo l) b) := by
  simpa only [not_exists] using
    robust_iff hf S (fun K => ∃ i, Fills i K)
      (fun A B hAB ⟨i,hi'⟩ => ⟨i,hm i A B hAB hi'⟩) a b

abbrev Bit := ZMod 2

def augMatrix {F I : Type} (s : F → I → Bit) : Matrix F (Option I) Bit :=
  fun f i => match i with
  | none => 1
  | some j => s f j

def Bad {F I : Type} [Fintype I] (A : Matrix F (Option I) Bit) : Prop :=
  ∃ v : Option I → Bit, (∃ j, v (some j) ≠ 0) ∧ A *ᵥ v = 0

noncomputable def matrixRank {F I : Type} [Fintype I] (A : Matrix F (Option I) Bit) : ℕ :=
  Module.finrank Bit (LinearMap.range A.mulVecLin)

theorem rank_full_iff {F I : Type} [Fintype I] (A : Matrix F (Option I) Bit) :
    matrixRank A = Fintype.card (Option I) ↔ ∀ v, A *ᵥ v = 0 → v = 0 := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  rw [← Matrix.ker_mulVecLin_eq_bot_iff, ← Submodule.finrank_eq_zero]
  unfold matrixRank
  omega

theorem bad_iff_not_full {F I : Type} [Fintype I] [Nonempty I]
    (s : F → I → Bit) :
    (¬ Bad (augMatrix s)) ↔ matrixRank (augMatrix s) = Fintype.card (Option I) := by
  classical
  rw [rank_full_iff]
  constructor
  · intro h v hv
    have ht : ∀ j : I, v (some j) = 0 := by
      intro j
      by_contra hj
      exact h ⟨v,⟨j,hj⟩,hv⟩
    cases isEmpty_or_nonempty F with
    | inl hF =>
      obtain ⟨j⟩ := ‹Nonempty I›
      exfalso
      apply h
      refine ⟨fun i => if i = some j then 1 else 0,⟨j,by simp⟩,?_⟩
      funext f
      exact False.elim (hF.false f)
    | inr hF =>
      obtain ⟨f⟩ := hF
      have he : (augMatrix s *ᵥ v) f = v none := by
        change (∑ i : Option I, augMatrix s f i * v i) = v none
        rw [Finset.sum_eq_single none]
        · simp [augMatrix]
        · intro i _ hi
          cases i with
          | none => exact False.elim (hi rfl)
          | some j => simp [ht j]
        · simp
      have hn : v none = 0 := he.symm.trans (congrFun hv f)
      funext i
      cases i with
      | none => exact hn
      | some j => exact ht j
  · intro h ⟨v,⟨j,hj⟩,hv⟩
    exact hj (congrFun (h v hv) (some j))

/-- The geometric bridge explicitly identifies a bounding nonzero
combination with a nonzero tail and a constant value on absent faces.
The first column is the constant term in that equation. -/
theorem rank_certificate {F I C : Type} [Fintype I] [Nonempty I]
    (s : F → I → Bit) (Bounds : C → Prop)
    (bridge : (∃ c, Bounds c) ↔ Bad (augMatrix s)) :
    (∀ c, ¬ Bounds c) ↔ matrixRank (augMatrix s) = Fintype.card (Option I) := by
  rw [← not_exists,bridge,bad_iff_not_full]

section Reduction
variable {P V F W : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [LinearOrder V] [AddCommGroup W] [Module Bit W]

/-- Equality of the two common kernels: each late read may stand for
all its face cofaces if their rows coincide. Geometric homogeneity
and existence of a representative coface are explicit premises. -/
theorem late_kernel_reduction {l u f : P → V} (hf : Admissible l u f)
    (S : Finset P) (b : V) (face : F → P)
    (row : F → W →ₗ[Bit] Bit) (read : P → W →ₗ[Bit] Bit)
    (hom : ∀ q i, b < f q → q ≤ face i → row i = read q)
    (rep : ∀ q, b < f q → ∃ i, q ≤ face i) (v : W) :
    (∀ i, b < lo (Joint.tight l f S) (face i) → row i v = 0) ↔
    (∀ i, b < lo l (face i) → row i v = 0) ∧
      (∀ q∈S, b < f q → read q v = 0) := by
  constructor
  · intro h
    refine ⟨fun i hi' => h i ((Joint.late_read hf S (face i) b).mpr (Or.inl hi')),?_⟩
    intro q hq hlate
    obtain ⟨i,hi'⟩ := rep q hlate
    rw [← hom q i hlate hi']
    exact h i ((Joint.late_read hf S (face i) b).mpr (Or.inr ⟨q,hq,hi',hlate⟩))
  · rintro ⟨h0,h1⟩ i hi'
    rcases (Joint.late_read hf S (face i) b).mp hi' with h | ⟨q,hq,hqi,hlate⟩
    · exact h0 i h
    · rw [hom q i hlate hqi]
      exact h1 q hq hlate
end Reduction

section Greedy
variable {W : Type} [AddCommGroup W] [Module Bit W] [FiniteDimensional Bit W]
abbrev State (W : Type) [AddCommGroup W] [Module Bit W] := Submodule Bit W
abbrev Item (W : Type) [AddCommGroup W] [Module Bit W] := ℕ × (W →ₗ[Bit] Bit)
noncomputable def dim (G : State W) : ℕ := Module.finrank Bit G
def step (G : State W) (i : Item W) : State W := G ⊓ LinearMap.ker i.2
noncomputable def drop (G : State W) (i : Item W) : ℕ := dim G - dim (step G i)

omit [FiniteDimensional Bit W] in
theorem step_le (G : State W) (i : Item W) : step G i ≤ G := inf_le_left

omit [FiniteDimensional Bit W] in
theorem step_mono {G C : State W} (h : G ≤ C) (i : Item W) :
    step G i ≤ step C i := inf_le_inf_right _ h

theorem drop_spec (G : State W) (i : Item W) :
    dim G = dim (step G i) + drop G i ∧ drop G i ≤ 1 := by
  have hle := Submodule.finrank_mono (step_le G i)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq G (LinearMap.ker i.2)
  have hr := i.2.finrank_range_add_finrank_ker
  have hsup := Submodule.finrank_mono (show G ⊔ LinearMap.ker i.2 ≤ ⊤ from le_top)
  have hR := Submodule.finrank_mono (show LinearMap.range i.2 ≤ ⊤ from le_top)
  rw [finrank_top] at hsup hR
  have hone : Module.finrank Bit Bit = 1 := by simp
  rw [hone] at hR
  simp only [drop,dim,step]
  change Module.finrank Bit ↥(G ⊓ LinearMap.ker i.2) ≤ Module.finrank Bit G at hle
  omega

theorem drop_zero_step (G : State W) (i : Item W) (h : drop G i = 0) :
    step G i = G := by
  by_contra hn
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (step_le G i) hn)
  have he := (drop_spec G i).1
  unfold dim at he
  omega

def allKernel (G : State W) : List (Item W) → State W
  | [] => G
  | i::xs => allKernel (step G i) xs

noncomputable def greedyCost (G : State W) : List (Item W) → ℕ
  | [] => 0
  | i::xs => i.1 * drop G i + greedyCost (step G i) xs

def OrderedFrom (b : ℕ) : List (Item W) → Prop
  | [] => True
  | i::xs => b ≤ i.1 ∧ OrderedFrom i.1 xs

/-- Each item is offered once at its actual cost. The relation enumerates
exactly the binary choices to inspect or skip, and the resulting kernel. -/
inductive Picks : State W → List (Item W) → State W → ℕ → Prop
  | nil (G) : Picks G [] G 0
  | skip {G i xs F c} : Picks G xs F c → Picks G (i::xs) F c
  | take {G i xs F c} : Picks (step G i) xs F c → Picks G (i::xs) F (i.1+c)

omit [FiniteDimensional Bit W] in
theorem all_mono (xs : List (Item W)) {G C : State W} (h : G ≤ C) :
    allKernel G xs ≤ allKernel C xs := by
  induction xs generalizing G C with
  | nil => exact h
  | cons i xs ih => exact ih (step_mono h i)

omit [FiniteDimensional Bit W] in
theorem all_minimal {C : State W} {xs : List (Item W)} {F : State W} {c : ℕ}
    (h : Picks C xs F c) : allKernel C xs ≤ F := by
  induction h with
  | nil => exact le_rfl
  | @skip G i xs F c _hs ih =>
      exact (all_mono xs (step_le G i)).trans ih
  | take _ ih => exact ih

theorem greedy_attains (xs : List (Item W)) (G : State W) :
    Picks G xs (allKernel G xs) (greedyCost G xs) := by
  induction xs generalizing G with
  | nil => exact Picks.nil G
  | cons i xs ih =>
      have hd := (drop_spec G i).2
      by_cases hz : drop G i = 0
      · have he := drop_zero_step G i hz
        simp only [allKernel,greedyCost,hz,Nat.mul_zero,zero_add,he]
        exact Picks.skip (ih G)
      · have ho : drop G i = 1 := by omega
        simp only [allKernel,greedyCost,ho,Nat.mul_one]
        exact Picks.take (ih (step G i))

/-- Arithmetic potential for the exchange proof. The dimension gap
is paid at the cheapest remaining weight. -/
theorem potential_step (x y x' y' dx dy g c w b t : ℕ)
    (hx : x = x'+dx) (hy : y = y'+dy)
    (hxy : x≤y) (hb : b≤w) (ht : dy≤t)
    (hh : g+w*y'≤c+w*x') :
    w*dx+g+b*y ≤ w*t+c+b*x := by
  have hmul := Nat.mul_le_mul_left w ht
  have hp : w*dx+g+w*y ≤ w*t+c+w*x := by
    rw [hx,hy,Nat.mul_add,Nat.mul_add]
    omega
  have hdiff := Nat.mul_le_mul_left (w-b) hxy
  have he : w = b+(w-b) := by omega
  calc
    w*dx+g+b*y ≤ w*t+c+b*x := by
      have hwy : w*y = b*y+(w-b)*y := by
        conv_lhs => rw [he]
        exact Nat.add_mul _ _ _
      have hwx : w*x = b*x+(w-b)*x := by
        conv_lhs => rw [he]
        exact Nat.add_mul _ _ _
      rw [hwy,hwx] at hp
      omega

theorem greedy_compare {C : State W} {xs : List (Item W)} {F : State W} {c : ℕ}
    (h : Picks C xs F c) :
    ∀ (G : State W) (b : ℕ), G ≤ C → OrderedFrom b xs →
      allKernel G xs = F → greedyCost G xs+b*dim C ≤ c+b*dim G := by
  induction h with
  | nil C =>
    intro G b _ _ he
    change G=C at he
    simp [he,greedyCost]
  | @skip C i xs F c _hs ih =>
    intro G b hGC ho he
    have hh := ih (step G i) i.1 ((step_le G i).trans hGC) ho.2 he
    have hg := (drop_spec G i).1
    change i.1*drop G i+greedyCost (step G i) xs+b*dim C≤c+b*dim G
    have hp := potential_step (dim G) (dim C) (dim (step G i)) (dim C)
      (drop G i) 0 (greedyCost (step G i) xs) c i.1 b 0 hg (by omega)
      (Submodule.finrank_mono hGC) ho.1 (by omega) hh
    simpa using hp
  | @take C i xs F c _hs ih =>
    intro G b hGC ho he
    have hh := ih (step G i) i.1 (step_mono hGC i) ho.2 he
    have hg := (drop_spec G i).1
    have hc := drop_spec C i
    change i.1*drop G i+greedyCost (step G i) xs+b*dim C ≤ i.1+c+b*dim G
    have hp := potential_step (dim G) (dim C) (dim (step G i)) (dim (step C i))
      (drop G i) (drop C i) (greedyCost (step G i) xs) c i.1 b 1 hg hc.1
      (Submodule.finrank_mono hGC) ho.1 hc.2 hh
    simpa using hp

/-- Exact budget theorem, including infeasibility. The algorithm scans
the cost-ordered readings, paying only when the common kernel drops. -/
theorem greedy_optimal (G : State W) (xs : List (Item W)) (ho : OrderedFrom 0 xs)
    (budget : ℕ) :
    (allKernel G xs = ⊥ ∧ greedyCost G xs ≤ budget) ↔
      ∃ c, Picks G xs ⊥ c ∧ c ≤ budget := by
  constructor
  · rintro ⟨he,hc⟩
    exact ⟨greedyCost G xs,he ▸ greedy_attains xs G,hc⟩
  · rintro ⟨c,hc,hb⟩
    have he : allKernel G xs = ⊥ := le_bot_iff.mp (all_minimal hc)
    have h := greedy_compare hc G 0 le_rfl ho he
    exact ⟨he,(by simpa using h : greedyCost G xs≤c).trans hb⟩

end Greedy

/- Concrete computable test for the three face-boundary cycles in the
tetrahedron: any successful selection must include all four rows.
The earlier certified DP gives the minimum independently. -/
namespace TetraThree
open PersistenceCertificates.Joint
def supports : Finset (Finset (Fin 4)) :=
  {{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
   {0,1,2},{0,1,3},{0,2,3},{1,2,3}}
theorem triple_cost : Tetra.solve supports = some 4 := by decide
def signatures : Matrix (Fin 4) (Option (Fin 3)) Bit :=
  augMatrix (fun i j => if i.val=j.val then 1 else 0)
theorem triple_full : ∀ v : Option (Fin 3) → Bit, signatures *ᵥ v = 0 → v = 0 := by
  decide
theorem triple_rank : matrixRank signatures = 4 := by
  have h := (rank_full_iff signatures).mpr triple_full
  simpa using h
#print axioms triple_cost
#print axioms triple_full
#print axioms triple_rank
end TetraThree

#print axioms robust_many
#print axioms rank_full_iff
#print axioms bad_iff_not_full
#print axioms rank_certificate
#print axioms late_kernel_reduction
#print axioms drop_spec
#print axioms greedy_attains
#print axioms greedy_compare
#print axioms greedy_optimal
end PersistenceCertificates.Many


namespace PersistenceCertificates.Many
open Set
open scoped BigOperators Matrix
set_option autoImplicit false
set_option warningAsError true

def combination {F I : Type} [Fintype I]
    (s : F → I → Bit) (v : I → Bit) (f : F) : Bit :=
  ∑ i, s f i * v i

theorem aug_apply {F I : Type} [Fintype I] (s : F → I → Bit)
    (v : Option I → Bit) (f : F) :
    (augMatrix s *ᵥ v) f = v none + combination s (fun i => v (some i)) f := by
  change (∑ i : Option I, augMatrix s f i * v i) = _
  rw [univ_option,Finset.sum_insertNone]
  simp [augMatrix,combination]

theorem bad_constant_iff {F I : Type} [Fintype I] (s : F → I → Bit) :
    Bad (augMatrix s) ↔
      ∃ v : I → Bit, v ≠ 0 ∧ ∃ c : Bit, ∀ f, combination s v f = c := by
  constructor
  · rintro ⟨v,⟨j,hj⟩,hv⟩
    refine ⟨fun i => v (some i),fun h => hj (congrFun h j),-(v none),?_⟩
    intro f
    have hh := congrFun hv f
    rw [aug_apply] at hh
    exact eq_neg_of_add_eq_zero_right hh
  · rintro ⟨v,hv,c,hc⟩
    have hj : ∃ j, v j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hv (funext hn)
    refine ⟨fun i => i.elim (-c) v,hj,?_⟩
    funext f
    rw [aug_apply]
    change -c + combination s v f = 0
    rw [hc]
    exact neg_add_cancel c

theorem empty_index_no_bad {F I : Type} [Fintype I] [IsEmpty I]
    (s : F → I → Bit) : ¬ Bad (augMatrix s) := by
  rintro ⟨_,⟨j,_⟩,_⟩
  exact isEmptyElim j

/-- Algebraic boundary bridge. beta parametrizes exactly the globally
fillable coefficients; s supplies linear lifts; ker boundary consists
exactly of constant face chains. The last premise is the connected
closed surface dual equation statement, proved geometrically in writing.
No homology identification or basis existence is silently asserted. -/
theorem algebraic_filling_iff {F I J C : Type} [Fintype I]
    [AddCommGroup C] [Module Bit C]
    (boundary : (F → Bit) →ₗ[Bit] C)
    (cycle : (J → Bit) →ₗ[Bit] C)
    (beta : (I → Bit) →ₗ[Bit] (J → Bit))
    (hinj : Function.Injective beta)
    (hbasis : ∀ a, (∃ x, boundary x = cycle a) ↔ ∃ v, beta v = a)
    (s : F → I → Bit)
    (hfill : ∀ v, boundary (combination s v) = cycle (beta v))
    (hconst : ∀ x, boundary x = 0 ↔ ∃ c : Bit, ∀ f, x f = c)
    (A : Set F) :
    (∃ a : J → Bit, a ≠ 0 ∧ ∃ x : F → Bit,
      boundary x = cycle a ∧ ∀ f∈A, x f = 0) ↔
      Bad (augMatrix (fun f : A => s f.val)) := by
  rw [bad_constant_iff]
  constructor
  · rintro ⟨a,ha,x,hx,hzero⟩
    obtain ⟨v,hv⟩ := (hbasis a).mp ⟨x,hx⟩
    have hn : v ≠ 0 := by
      intro he
      apply ha
      rw [← hv,he,map_zero]
    have hb : boundary (x-combination s v) = 0 := by
      rw [map_sub,hx,hfill,hv,sub_self]
    obtain ⟨c,hc⟩ := (hconst _).mp hb
    refine ⟨v,hn,-c,fun f => ?_⟩
    have h := hc f.val
    change x f.val - combination s v f.val = c at h
    rw [hzero f.val f.property,zero_sub] at h
    have he := congrArg Neg.neg h
    simpa [combination] using he
  · rintro ⟨v,hv,c,hc⟩
    have hn : beta v ≠ 0 := by
      intro he
      exact hv (hinj (he.trans beta.map_zero.symm))
    have hz : boundary (fun _ => c) = 0 := (hconst _).mpr ⟨c,fun _ => rfl⟩
    refine ⟨beta v,hn,combination s v-(fun _ => c),?_,?_⟩
    · rw [map_sub,hfill,hz,sub_zero]
    · intro f hf
      have he := hc ⟨f,hf⟩
      change combination s v f - c = 0
      change combination s v f = c at he
      rw [he,sub_self]

theorem algebraic_rank_iff {F I J C : Type} [Fintype I] [Nonempty I]
    [AddCommGroup C] [Module Bit C]
    (boundary : (F → Bit) →ₗ[Bit] C)
    (cycle : (J → Bit) →ₗ[Bit] C)
    (beta : (I → Bit) →ₗ[Bit] (J → Bit))
    (hinj : Function.Injective beta)
    (hbasis : ∀ a, (∃ x, boundary x = cycle a) ↔ ∃ v, beta v = a)
    (s : F → I → Bit)
    (hfill : ∀ v, boundary (combination s v) = cycle (beta v))
    (hconst : ∀ x, boundary x = 0 ↔ ∃ c : Bit, ∀ f, x f = c)
    (A : Set F) :
    (¬ ∃ a : J → Bit, a ≠ 0 ∧ ∃ x : F → Bit,
      boundary x = cycle a ∧ ∀ f∈A, x f = 0) ↔
      matrixRank (augMatrix (fun f : A => s f.val)) = Fintype.card (Option I) := by
  rw [algebraic_filling_iff boundary cycle beta hinj hbasis s hfill hconst A,
    bad_iff_not_full]

#print axioms aug_apply
#print axioms bad_constant_iff
#print axioms empty_index_no_bad
#print axioms algebraic_filling_iff
#print axioms algebraic_rank_iff
end PersistenceCertificates.Many


namespace PersistenceCertificates.ModuleCost
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Counts
variable {F V : Type} [Fintype F] [LinearOrder V]

def absent (x : F → V) (t : V) : Finset F :=
  Finset.univ.filter (fun q => t < x q)

def loss (x : F → V) (t : V) : ℕ := (absent x t).card - 1

def clip (a h x : V) : V := min h (max a x)

theorem mem_absent (x : F → V) (t : V) (q : F) :
    q ∈ absent x t ↔ t < x q := by simp [absent]

theorem absent_mono {x y : F → V} (hxy : ∀ q, x q ≤ y q) (t : V) :
    absent x t ⊆ absent y t := by
  intro q hq
  exact (mem_absent y t q).mpr ((mem_absent x t q).mp hq |>.trans_le (hxy q))

theorem absent_time (x : F → V) {s t : V} (hst : s ≤ t) :
    absent x t ⊆ absent x s := by
  intro q hq
  exact (mem_absent x s q).mpr (hst.trans_lt ((mem_absent x t q).mp hq))

theorem loss_mono {x y : F → V} (hxy : ∀ q, x q ≤ y q) (t : V) :
    loss x t ≤ loss y t :=
  Nat.sub_le_sub_right (Finset.card_le_card (absent_mono hxy t)) 1

omit [Fintype F] in
theorem clip_threshold (a h t x : V) (hat : a ≤ t) (hth : t < h) :
    t < clip a h x ↔ t < x := by
  simp [clip,lt_min_iff,lt_max_iff,hth,not_lt_of_ge hat]

/-- The penultimate-arrival hypotheses are the two threshold-count
properties of h, including h=a. The surface dimension formula and
identification of modules by dimension are geometric inputs. -/
theorem criterion (L f U : F → V) (a h : V) (hah : a ≤ h)
    (hL : ∀ q, L q ≤ f q) (hU : ∀ q, f q ≤ U q)
    (before : ∀ t, a ≤ t → t < h → 2 ≤ (absent f t).card)
    (after : (absent f h).card ≤ 1) :
    (∀ t, a ≤ t → loss L t = loss U t) ↔
      (∀ q, clip a h (L q) = clip a h (U q)) ∧
      (absent U h).card ≤ 1 := by
  constructor
  · intro H
    refine ⟨fun q => ?_,?_⟩
    · apply le_antisymm
      · exact min_le_min_left _ (max_le_max_left _ ((hL q).trans (hU q)))
      · by_contra hn
        have hd : clip a h (L q) < clip a h (U q) := lt_of_not_ge hn
        let t := clip a h (L q)
        have hat : a ≤ t := le_min hah (le_max_left _ _)
        have hth : t < h := hd.trans_le (min_le_left _ _)
        have hf := before t hat hth
        have hc1 := Finset.card_le_card (absent_mono hL t)
        have hc2 := Finset.card_le_card (absent_mono hU t)
        have he := H t hat
        unfold loss at he
        have hc : (absent U t).card ≤ (absent L t).card := by omega
        have eq := Finset.eq_of_subset_of_card_le
          (absent_mono (fun p => (hL p).trans (hU p)) t) hc
        have hu : q ∈ absent U t := (mem_absent U t q).mpr
          ((clip_threshold a h t (U q) hat hth).mp hd)
        rw [← eq] at hu
        have hl := (clip_threshold a h t (L q) hat hth).mpr
          ((mem_absent L t q).mp hu)
        exact (lt_irrefl t) hl
    · have hc := Finset.card_le_card (absent_mono hL h)
      have he := H h hah
      unfold loss at he
      omega
  · rintro ⟨hc,hu⟩ t hat
    by_cases ht : t < h
    · have he : absent L t = absent U t := by
        ext q
        rw [mem_absent,mem_absent,← clip_threshold a h t (L q) hat ht,
          ← clip_threshold a h t (U q) hat ht,hc q]
      simp only [loss,he]
    · have h1 := Finset.card_le_card (absent_time U (le_of_not_gt ht))
      have h2 := Finset.card_le_card
        (absent_mono (fun q => (hL q).trans (hU q)) t)
      unfold loss
      omega
end Counts

section Envelope
variable {P V F : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [LinearOrder V] [Fintype F]

/-- Universal dimension equality and the two admissible extremes.
Module isomorphism is supplied as an explicit equivalence with loss. -/
theorem envelope_loss {l u f : P → V} (hf : Admissible l u f)
    (face : F → P) (a : V) (R : Finset P) :
    (∀ g, Admissible l u g → (∀ p∈R, g p=f p) →
      ∀ t, a ≤ t → loss (g ∘ face) t = loss (f ∘ face) t) ↔
    (∀ t, a ≤ t → loss (lo (Joint.tight l f R) ∘ face) t =
      loss (hi (Joint.tight u f R) ∘ face) t) := by
  have ht := Joint.tight_admissible hf R
  constructor
  · intro H t hat
    have hl := (Joint.tight_read_iff hf R).mp (extremes ht).1
    have hu := (Joint.tight_read_iff hf R).mp (extremes ht).2
    exact (H _ hl.1 hl.2 t hat).trans (H _ hu.1 hu.2 t hat).symm
  · intro H g hg hr t hat
    have htg := (Joint.tight_read_iff hf R).mpr ⟨hg,hr⟩
    have hl := loss_mono (fun q => (sandwich htg).1 (face q)) t
    have hu := loss_mono (fun q => (sandwich htg).2 (face q)) t
    have fl := loss_mono (fun q => (sandwich ht).1 (face q)) t
    have fu := loss_mono (fun q => (sandwich ht).2 (face q)) t
    have he := H t hat
    change loss (fun q => lo (Joint.tight l f R) (face q)) t =
      loss (fun q => hi (Joint.tight u f R) (face q)) t at he
    change loss (fun q => g (face q)) t = loss (fun q => f (face q)) t
    omega

theorem envelope_criterion {l u f : P → V} (hf : Admissible l u f)
    (face : F → P) (a h : V) (R : Finset P) (hah : a ≤ h)
    (before : ∀ t, a ≤ t → t < h → 2 ≤ (absent (f ∘ face) t).card)
    (after : (absent (f ∘ face) h).card ≤ 1)
    (Iso : (P → V) → Prop)
    (bridge : ∀ g, Admissible l u g →
      (Iso g ↔ ∀ t, a ≤ t → loss (g ∘ face) t = loss (f ∘ face) t)) :
    (∀ g, Admissible l u g → (∀ p∈R, g p=f p) → Iso g) ↔
    (∀ q, clip a h (lo (Joint.tight l f R) (face q)) =
      clip a h (hi (Joint.tight u f R) (face q))) ∧
      (absent (hi (Joint.tight u f R) ∘ face) h).card ≤ 1 := by
  have ht := Joint.tight_admissible hf R
  have he : (∀ g, Admissible l u g → (∀ p∈R, g p=f p) → Iso g) ↔
      (∀ g, Admissible l u g → (∀ p∈R, g p=f p) →
        ∀ t, a ≤ t → loss (g ∘ face) t = loss (f ∘ face) t) := by
    constructor
    · intro H g hg hr
      exact (bridge g hg).mp (H g hg hr)
    · intro H g hg hr
      exact (bridge g hg).mpr (H g hg hr)
  rw [he,envelope_loss hf face a R]
  exact criterion _ _ _ a h hah
    (fun q => (sandwich ht).1 (face q))
    (fun q => (sandwich ht).2 (face q)) before after
end Envelope

section Optimize
variable {F V : Type} [Fintype F] [DecidableEq F] [LinearOrder V]

def mandatory (L U : F → V) (a h : V) : Finset F :=
  Finset.univ.filter (fun q => clip a h (L q) ≠ clip a h (U q))

def required (L U : F → V) (a h : V) (p : F) : Finset F :=
  mandatory L U a h ∪ (absent U h).erase p

def Valid (L f U : F → V) (a h : V) (R : Finset F) : Prop :=
  (∀ q, clip a h (Joint.tight L f R q) =
    clip a h (Joint.tight U f R q)) ∧
    (absent (Joint.tight U f R) h).card ≤ 1

/-- For a fixed possibly absent face p, all other faces must be
actually present at h and those whose upper bound exceeds h must be read.
The mandatory clipped observations cannot be omitted. -/
theorem valid_iff_required [Nonempty F] (L f U : F → V) (a h : V)
    (R : Finset F) (hU : ∀ q, f q ≤ U q) :
    Valid L f U a h R ↔
      ∃ p : F, (∀ q, q ≠ p → f q ≤ h) ∧ required L U a h p ⊆ R := by
  classical
  constructor
  · rintro ⟨hc,ht⟩
    obtain ⟨p,hp⟩ := Finset.card_le_one_iff_subset_singleton.mp ht
    refine ⟨p,?_,?_⟩
    · intro q hqp
      by_contra hn
      have hlate : h < Joint.tight U f R q := by
        by_cases hq : q ∈ R
        · simpa [Joint.tight,hq] using lt_of_not_ge hn
        · simpa [Joint.tight,hq] using (lt_of_not_ge hn).trans_le (hU q)
      exact hqp (Finset.mem_singleton.mp (hp ((mem_absent _ _ _).mpr hlate)))
    · intro q hq
      rcases Finset.mem_union.mp hq with hm | ht'
      · by_contra hn
        have hh := hc q
        simp only [Joint.tight,if_neg hn] at hh
        exact (Finset.mem_filter.mp hm).2 hh
      · by_contra hn
        have hlate := (mem_absent U h q).mp (Finset.mem_erase.mp ht').2
        have hlate' : h < Joint.tight U f R q := by simpa [Joint.tight,hn] using hlate
        exact (Finset.mem_erase.mp ht').1
          (Finset.mem_singleton.mp (hp ((mem_absent _ _ _).mpr hlate')))
  · rintro ⟨p,hp,hR⟩
    refine ⟨fun q => ?_,Finset.card_le_one_iff_subset_singleton.mpr ⟨p,?_⟩⟩
    · by_cases hq : q ∈ R
      · simp [Joint.tight,hq]
      · simp only [Joint.tight,if_neg hq]
        by_contra hn
        exact hq (hR (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ q,hn⟩))))
    · intro q hq
      apply Finset.mem_singleton.mpr
      by_contra hn
      have hlate := (mem_absent _ _ _).mp hq
      by_cases hqR : q ∈ R
      · have hh : h < f q := by simpa [Joint.tight,hqR] using hlate
        exact (not_lt_of_ge (hp q hn)) hh
      · have hh : h < U q := by simpa [Joint.tight,hqR] using hlate
        exact hqR (hR (Finset.mem_union.mpr (Or.inr
          (Finset.mem_erase.mpr ⟨hn,(mem_absent _ _ _).mpr hh⟩))))

def plan (L f U : F → V) (a h : V) (offered : Finset F)
    (cost : F → ℕ) (p : F) : Option ℕ :=
  if (Finset.univ.filter (fun q => h < f q)).erase p = ∅ ∧
      required L U a h p ⊆ offered
    then some (∑ q ∈ required L U a h p, cost q) else none

def minPlans (v : F → Option ℕ) : List F → Option ℕ
  | [] => none
  | p::ps => Joint.best (v p) (minPlans v ps)

omit [Fintype F] [DecidableEq F] in
theorem minPlans_iff (v : F → Option ℕ) (ps : List F) (budget : ℕ) :
    Joint.Within (minPlans v ps) budget ↔
      ∃ p ∈ ps, Joint.Within (v p) budget := by
  induction ps with
  | nil => simp [minPlans,Joint.Within]
  | cons p ps ih => simp [minPlans,Joint.within_best,ih]

theorem plan_iff (L f U : F → V) (a h : V) (offered : Finset F)
    (cost : F → ℕ) (p : F) (budget : ℕ) :
    Joint.Within (plan L f U a h offered cost p) budget ↔
      (∀ q, q ≠ p → f q ≤ h) ∧ required L U a h p ⊆ offered ∧
      (∑ q ∈ required L U a h p, cost q) ≤ budget := by
  have he : (Finset.univ.filter (fun q => h < f q)).erase p = ∅ ↔
      ∀ q, q ≠ p → f q ≤ h := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    simp only [Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    exact forall_congr' (fun q => by
      rw [not_and,not_lt])
  unfold plan
  split
  · rename_i hp
    change (∑ q ∈ required L U a h p, cost q) ≤ budget ↔ _
    exact ⟨fun hc => ⟨he.mp hp.1,hp.2,hc⟩,fun hh => hh.2.2⟩
  · rename_i hn
    simp only [Joint.Within,false_iff]
    intro hh
    exact hn ⟨he.mpr hh.1,hh.2.1⟩

/-- Exact budget iff over all finite read sets, not just candidates.
The algorithm evaluates one plan per possible omitted face. -/
theorem minimum_spec [Nonempty F] (L f U : F → V) (a h : V)
    (offered : Finset F) (cost : F → ℕ) (ps : List F)
    (hall : ∀ p : F, p ∈ ps) (hU : ∀ q, f q ≤ U q) (budget : ℕ) :
    Joint.Within (minPlans (plan L f U a h offered cost) ps) budget ↔
      ∃ R : Finset F, R ⊆ offered ∧ Valid L f U a h R ∧
        (∑ q∈R, cost q) ≤ budget := by
  rw [minPlans_iff]
  constructor
  · rintro ⟨p,_,hp⟩
    obtain ⟨ha,ho,hc⟩ := (plan_iff L f U a h offered cost p budget).mp hp
    exact ⟨required L U a h p,ho,
      (valid_iff_required L f U a h _ hU).mpr ⟨p,ha,Finset.Subset.refl _⟩,hc⟩
  · rintro ⟨R,ho,hv,hc⟩
    obtain ⟨p,ha,hr⟩ := (valid_iff_required L f U a h R hU).mp hv
    refine ⟨p,hall p,(plan_iff L f U a h offered cost p budget).mpr
      ⟨ha,hr.trans ho,?_⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => Nat.zero_le _)).trans hc
end Optimize

namespace Tetra
def L (q : Fin 4) : ℕ := ![0,2,3,3] q
def U (q : Fin 4) : ℕ := ![2,2,5,5] q
def f₁ (q : Fin 4) : ℕ := ![1,2,3,3] q
def f₂ (q : Fin 4) : ℕ := ![1,2,4,3] q
def cost (q : Fin 4) : ℕ := ![1,1,2,7] q
def solve (f : Fin 4 → ℕ) (offered : Finset (Fin 4)) : Option ℕ :=
  minPlans (plan L f U 0 3 offered cost) [0,1,2,3]
theorem tie_cost : solve f₁ Finset.univ = some 3 := by decide
theorem forced_cost : solve f₂ Finset.univ = some 8 := by decide
theorem unavailable : solve f₂ {0,1,2} = none := by decide
theorem horizon_one : (absent f₁ 3).card ≤ 1 := by decide
theorem horizon_two : (absent f₂ 3).card ≤ 1 := by decide
#print axioms tie_cost
#print axioms forced_cost
#print axioms unavailable
end Tetra

#print axioms criterion
#print axioms envelope_loss
#print axioms envelope_criterion
#print axioms valid_iff_required
#print axioms plan_iff
#print axioms minimum_spec
end PersistenceCertificates.ModuleCost


namespace PersistenceCertificates.ModuleCost
set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators

section Normalize
variable {P V F : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [LinearOrder V] [Fintype F] [DecidableEq F]

def faceReads (face : F → P) (R : Finset P) : Finset F :=
  Finset.univ.filter (fun i => face i ∈ R)

omit [PartialOrder P] [Fintype P] [DecidableEq F] in
theorem mem_faceReads (face : F → P) (R : Finset P) (i : F) :
    i ∈ faceReads face R ↔ face i ∈ R := by simp [faceReads]

/-- At every observed scale, proper-face reads are redundant for lower
envelopes if their actual values are <= a. Maximality is needed for
upper envelopes. These are the surface incidence hypotheses. -/
theorem face_thresholds {l u f : P → V} (hf : Admissible l u f)
    (face : F → P) (R : Finset P) (a t : V) (hat : a ≤ t)
    (proper : ∀ i q, q ≤ face i → q ≠ face i → f q ≤ a)
    (maximal : ∀ i q, face i ≤ q → q = face i) (i : F) :
    (t < lo (Joint.tight l f R) (face i) ↔
      t < Joint.tight (lo l ∘ face) (f ∘ face) (faceReads face R) i) ∧
    (t < hi (Joint.tight u f R) (face i) ↔
      t < Joint.tight (hi u ∘ face) (f ∘ face) (faceReads face R) i) := by
  have hs := sandwich hf
  by_cases hR : face i ∈ R
  · have hiR := (mem_faceReads face R i).mpr hR
    simp only [Joint.tight,if_pos hiR,Function.comp_apply]
    constructor
    · rw [Joint.late_read hf R (face i) t]
      constructor
      · rintro (h | ⟨q,hq,hqi,htq⟩)
        · exact h.trans_le (hs.1 (face i))
        · exact htq.trans_le (hf.1 hqi)
      · intro h
        exact Or.inr ⟨face i,hR,le_rfl,h⟩
    · rw [← not_le,← not_le]
      apply not_congr
      rw [Joint.early_read hf R (face i) t]
      constructor
      · rintro (h | ⟨q,_,hiq,htq⟩)
        · exact (hs.2 (face i)).trans h
        · exact (hf.1 hiq).trans htq
      · intro h
        exact Or.inr ⟨face i,hR,le_rfl,h⟩
  · have hiR : i ∉ faceReads face R := fun h => hR ((mem_faceReads face R i).mp h)
    simp only [Joint.tight,if_neg hiR,Function.comp_apply]
    constructor
    · rw [Joint.late_read hf R (face i) t]
      constructor
      · rintro (h | ⟨q,hq,hqi,htq⟩)
        · exact h
        · by_cases he : q = face i
          · exact False.elim (hR (he ▸ hq))
          · exact False.elim ((not_lt_of_ge ((proper i q hqi he).trans hat)) htq)
      · exact Or.inl
    · rw [← not_le,← not_le]
      apply not_congr
      rw [Joint.early_read hf R (face i) t]
      constructor
      · rintro (h | ⟨q,hq,hiq,_⟩)
        · exact h
        · exact False.elim (hR ((maximal i q hiq) ▸ hq))
      · exact Or.inl

theorem normalized_valid {l u f : P → V} (hf : Admissible l u f)
    (face : F → P) (R : Finset P) (a h : V) (hah : a ≤ h)
    (proper : ∀ i q, q ≤ face i → q ≠ face i → f q ≤ a)
    (maximal : ∀ i q, face i ≤ q → q = face i)
    (before : ∀ t, a ≤ t → t < h → 2 ≤ (absent (f ∘ face) t).card)
    (after : (absent (f ∘ face) h).card ≤ 1) :
    (∀ g, Admissible l u g → (∀ p∈R, g p=f p) →
      ∀ t, a ≤ t → loss (g ∘ face) t = loss (f ∘ face) t) ↔
    Valid (lo l ∘ face) (f ∘ face) (hi u ∘ face) a h (faceReads face R) := by
  rw [envelope_loss hf face a R]
  let S := faceReads face R
  let L := Joint.tight (lo l ∘ face) (f ∘ face) S
  let U := Joint.tight (hi u ∘ face) (f ∘ face) S
  have hL : ∀ i, L i ≤ (f ∘ face) i := by
    intro i
    by_cases hi' : i ∈ S
    · simp [L,Joint.tight,hi']
    · simpa [L,Joint.tight,hi',Function.comp_apply] using (sandwich hf).1 (face i)
  have hU : ∀ i, (f ∘ face) i ≤ U i := by
    intro i
    by_cases hi' : i ∈ S
    · simp [U,Joint.tight,hi']
    · simpa [U,Joint.tight,hi',Function.comp_apply] using (sandwich hf).2 (face i)
  have eqL (t : V) (hat : a ≤ t) :
      absent (lo (Joint.tight l f R) ∘ face) t = absent L t := by
    ext i
    rw [mem_absent,mem_absent]
    exact (face_thresholds hf face R a t hat proper maximal i).1
  have eqU (t : V) (hat : a ≤ t) :
      absent (hi (Joint.tight u f R) ∘ face) t = absent U t := by
    ext i
    rw [mem_absent,mem_absent]
    exact (face_thresholds hf face R a t hat proper maximal i).2
  have he : (∀ t, a ≤ t → loss (lo (Joint.tight l f R) ∘ face) t =
      loss (hi (Joint.tight u f R) ∘ face) t) ↔
      (∀ t, a ≤ t → loss L t = loss U t) := by
    constructor <;> intro H t hat
    · simpa only [loss,eqL t hat,eqU t hat] using H t hat
    · simpa only [loss,eqL t hat,eqU t hat] using H t hat
  rw [he]
  exact criterion L (f ∘ face) U a h hah hL hU before after

omit [PartialOrder P] [Fintype P] [DecidableEq F] in
theorem faceReads_image (face : F → P) (hinj : Function.Injective face)
    (S : Finset F) : faceReads face (S.image face) = S := by
  ext i
  rw [mem_faceReads,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    exact (hinj he) ▸ hj
  · intro hi'
    exact ⟨i,hi',rfl⟩

/-- Integrated minimum for the original filtration model with offered face
reads. The module interpretation is explicitly the bridge to loss. -/
theorem module_minimum [Nonempty F] {l u f : P → V} (hf : Admissible l u f)
    (face : F → P) (hinj : Function.Injective face)
    (a h : V) (hah : a ≤ h)
    (proper : ∀ i q, q ≤ face i → q ≠ face i → f q ≤ a)
    (maximal : ∀ i q, face i ≤ q → q = face i)
    (before : ∀ t, a ≤ t → t < h → 2 ≤ (absent (f ∘ face) t).card)
    (after : (absent (f ∘ face) h).card ≤ 1)
    (Iso : (P → V) → Prop)
    (bridge : ∀ g, Admissible l u g →
      (Iso g ↔ ∀ t, a ≤ t → loss (g ∘ face) t = loss (f ∘ face) t))
    (offered : Finset F) (cost : F → ℕ) (ps : List F)
    (hall : ∀ i : F, i ∈ ps) (budget : ℕ) :
    Joint.Within (minPlans (plan (lo l ∘ face) (f ∘ face) (hi u ∘ face)
      a h offered cost) ps) budget ↔
    ∃ S : Finset F, S ⊆ offered ∧
      (∀ g, Admissible l u g → (∀ p∈S.image face, g p=f p) → Iso g) ∧
      (∑ i∈S,cost i) ≤ budget := by
  have hU : ∀ i, (f ∘ face) i ≤ (hi u ∘ face) i :=
    fun i => (sandwich hf).2 (face i)
  rw [minimum_spec (lo l ∘ face) (f ∘ face) (hi u ∘ face) a h offered cost ps hall hU budget]
  have hs (S : Finset F) :
      Valid (lo l ∘ face) (f ∘ face) (hi u ∘ face) a h S ↔
        (∀ g, Admissible l u g → (∀ p∈S.image face, g p=f p) → Iso g) := by
    have he := normalized_valid hf face (S.image face) a h hah proper maximal before after
    rw [faceReads_image face hinj S] at he
    constructor
    · intro H g hg hr
      exact (bridge g hg).mpr (he.mpr H g hg hr)
    · intro H
      apply he.mp
      intro g hg hr
      exact (bridge g hg).mp (H g hg hr)
  constructor
  · rintro ⟨S,ho,hv,hc⟩
    exact ⟨S,ho,(hs S).mp hv,hc⟩
  · rintro ⟨S,ho,hv,hc⟩
    exact ⟨S,ho,(hs S).mpr hv,hc⟩

#print axioms face_thresholds
#print axioms normalized_valid
#print axioms module_minimum
end Normalize
end PersistenceCertificates.ModuleCost


namespace PersistenceCertificates.ModuleCost
set_option autoImplicit false
set_option warningAsError true
/-- The two threshold properties of the penultimate arrival follow
from any choice of two distinct indices realizing the top two values,
allowing equal top values. -/
theorem penultimate_counts {F V : Type} [Fintype F] [DecidableEq F]
    [LinearOrder V] (f : F → V) (a : V) (p q : F) (hpq : p ≠ q)
    (hmax : f q ≤ f p) (hrest : ∀ i, i ≠ p → f i ≤ f q) :
    (∀ t, a ≤ t → t < max a (f q) → 2 ≤ (absent f t).card) ∧
      (absent f (max a (f q))).card ≤ 1 := by
  constructor
  · intro t hat ht
    have hq : t < f q := (lt_max_iff.mp ht).resolve_left (not_lt_of_ge hat)
    have hs : ({p,q} : Finset F) ⊆ absent f t := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hip | hiq
      · rw [hip]
        exact (mem_absent f t p).mpr (hq.trans_le hmax)
      · rw [hiq]
        exact (mem_absent f t q).mpr hq
    have hc := Finset.card_le_card hs
    simpa [hpq] using hc
  · letI : Nonempty F := ⟨p⟩
    apply Finset.card_le_one_iff_subset_singleton.mpr
    refine ⟨p,?_⟩
    intro i hi
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact (not_lt_of_ge ((hrest i hn).trans (le_max_right a (f q)))) ((mem_absent f _ i).mp hi)
#print axioms penultimate_counts
end PersistenceCertificates.ModuleCost


namespace PrismUniqueCrossing
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Geometry
variable {I V : Type} [Fintype V]

def mix (w x : V → ℝ) : ℝ := ∑ v, w v * x v
def Weights (w : V → ℝ) : Prop := (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1
def Box (l u g : I → ℝ) : Prop := ∀ i, l i ≤ g i ∧ g i ≤ u i

theorem mix_mono (w x y : V → ℝ) (hw : ∀ v, 0 ≤ w v) (h : ∀ v, x v ≤ y v) :
    mix w x ≤ mix w y :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hw v)

def Inversion (left right : V → I) (g : I → ℝ) : Prop :=
  ∃ w : V → ℝ, Weights w ∧ 0 ≤ mix w (g ∘ left) ∧ mix w (g ∘ right) ≤ 0

/-- Two different layers have disjoint node sets. The adverse
endpoints can be realized simultaneously at every vertex. -/
theorem inversion_extrema (l u : I → ℝ) (h : ∀ i, l i ≤ u i)
    (left right : V → I) (hd : ∀ v z, left v ≠ right z) :
    (∃ g, Box l u g ∧ Inversion left right g) ↔
    ∃ w : V → ℝ, Weights w ∧ 0 ≤ mix w (u ∘ left) ∧ mix w (l ∘ right) ≤ 0 := by
  classical
  constructor
  · rintro ⟨g,hg,w,hw,ha,hb⟩
    exact ⟨w,hw,ha.trans (mix_mono _ _ _ hw.1 (fun v => (hg (left v)).2)),
      (mix_mono _ _ _ hw.1 (fun v => (hg (right v)).1)).trans hb⟩
  · rintro ⟨w,hw,ha,hb⟩
    let g : I → ℝ := fun i => if i ∈ Set.range left then u i else l i
    have hg : Box l u g := by
      intro i
      by_cases hi : i ∈ Set.range left
      · change l i ≤ g i ∧ g i ≤ u i
        rw [show g i = u i from if_pos hi]
        exact ⟨h i,le_rfl⟩
      · change l i ≤ g i ∧ g i ≤ u i
        rw [show g i = l i from if_neg hi]
        exact ⟨le_rfl,h i⟩
    have hleft : g ∘ left = u ∘ left := by
      funext v
      change (if left v ∈ Set.range left then u (left v) else l (left v)) = u (left v)
      exact if_pos ⟨v,rfl⟩
    have hright : g ∘ right = l ∘ right := by
      funext v
      have hn : right v ∉ Set.range left := by
        rintro ⟨z,hz⟩
        exact hd z v hz
      change (if right v ∈ Set.range left then u (right v) else l (right v)) = l (right v)
      exact if_neg hn
    exact ⟨g,hg,w,hw,by rw [hleft]; exact ha,by rw [hright]; exact hb⟩

/-- The actual geometry is tested at consecutive layers only. -/
theorem adjacent_witness (g : ℕ → ℝ) {i j : ℕ} (hi : 0 ≤ g i)
    (hij : i < j) (hj : g j ≤ 0) :
    ∃ q, i ≤ q ∧ q+1 ≤ j ∧ 0 ≤ g q ∧ g (q+1) ≤ 0 := by
  revert hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    by_cases h : 0 ≤ g j
    · exact ⟨j,by omega,le_rfl,h,hj⟩
    · have hlt : i < j := by
        by_contra hn
        have he : i=j := by omega
        rw [he] at hi
        exact h hi
      obtain ⟨q,hq,hq',ha,hb⟩ := ih hlt (le_of_lt (lt_of_not_ge h))
      exact ⟨q,hq,by omega,ha,hb⟩

def interp (a b t : ℝ) : ℝ := (1-t)*a+t*b

noncomputable def signInterval (a b : ℝ) : Option (ℝ × ℝ) :=
  if a < 0 then
    if b < 0 then none else some (-a/(b-a),1)
  else if b < 0 then some (0,a/(a-b)) else some (0,1)

def InInterval (o : Option (ℝ × ℝ)) (t : ℝ) : Prop :=
  ∃ l u, o=some (l,u) ∧ l≤t ∧ t≤u

theorem in_some (l u t : ℝ) :
    InInterval (some (l,u)) t ↔ l ≤ t ∧ t ≤ u := by
  constructor
  · rintro ⟨l',u',h,hl,hu⟩
    have he := Option.some.inj h
    rw [show l=l' from congrArg Prod.fst he,show u=u' from congrArg Prod.snd he]
    exact ⟨hl,hu⟩
  · rintro ⟨hl,hu⟩
    exact ⟨l,u,rfl,hl,hu⟩

/-- Exact one-dimensional halfspace clipping, including zeros. -/
theorem interval_iff (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    InInterval (signInterval a b) t ↔ 0 ≤ interp a b t := by
  classical
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · have hneg : interp a b t < 0 := by
        unfold interp
        by_cases h : t < 1
        · have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr h) ha
          have h2 := mul_nonpos_of_nonneg_of_nonpos ht hb.le
          linarith
        · have he : t=1 := le_antisymm ht' (le_of_not_gt h)
          simp [he,hb]
      simp [signInterval,ha,hb,InInterval,not_le.mpr hneg]
    · have hp : 0 < b-a := by linarith
      rw [signInterval,if_pos ha,if_neg hb,in_some]
      simp only [ht',and_true]
      rw [div_le_iff₀ hp]
      unfold interp
      constructor <;> intro h <;> nlinarith
  · by_cases hb : b < 0
    · have hp : 0 < a-b := by linarith
      rw [signInterval,if_neg ha,if_pos hb,in_some]
      simp only [ht,true_and]
      rw [le_div_iff₀ hp]
      unfold interp
      constructor <;> intro h <;> nlinarith
    · have hn : 0 ≤ interp a b t :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (le_of_not_gt ha))
          (mul_nonneg ht (le_of_not_gt hb))
      simp [signInterval,ha,hb,in_some,ht,ht',hn]

theorem segment_clip_iff (a b c d : ℝ) :
    (∃ t, 0≤t ∧ t≤1 ∧ 0 ≤ interp a c t ∧ 0 ≤ interp b d t) ↔
    ∃ l u l' u', signInterval a c=some (l,u) ∧ signInterval b d=some (l',u') ∧
      max 0 (max l l') ≤ min 1 (min u u') := by
  constructor
  · rintro ⟨t,h0,h1,ha,hb⟩
    obtain ⟨l,u,hl,hlo,hup⟩ := (interval_iff a c t h0 h1).mpr ha
    obtain ⟨l',u',hl',hlo',hup'⟩ := (interval_iff b d t h0 h1).mpr hb
    exact ⟨l,u,l',u',hl,hl',(max_le h0 (max_le hlo hlo')).trans
      (le_min h1 (le_min hup hup'))⟩
  · rintro ⟨l,u,l',u',hl,hl',h⟩
    let t := max 0 (max l l')
    have h0 : 0≤t := le_max_left _ _
    have h1 : t≤1 := h.trans (min_le_left _ _)
    have hL : l≤t := (le_max_left _ _).trans (le_max_right _ _)
    have hL' : l'≤t := (le_max_right _ _).trans (le_max_right _ _)
    have hU : t≤u := h.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hU' : t≤u' := h.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨t,h0,h1,(interval_iff a c t h0 h1).mp ⟨l,u,hl,hL,hU⟩,
      (interval_iff b d t h0 h1).mp ⟨l',u',hl',hL',hU'⟩⟩

end Geometry

section Obligations
variable {Q T : Type} [DecidableEq Q]

def MaxBad (A : Finset Q) (bad : Finset Q → Prop) (B : Finset Q) : Prop :=
  B⊆A ∧ bad B ∧ ∀ C, B⊆C → C⊆A → bad C → C=B

theorem extend_bad (A R : Finset Q) (bad : Finset Q → Prop) (hR : R⊆A) (hb : bad R) :
    ∃ B, R⊆B ∧ MaxBad A bad B := by
  classical
  let S := A.powerset.filter (fun B => R⊆B ∧ bad B)
  have hS : S.Nonempty := ⟨R,by simp [S,hR,hb]⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hB' : B⊆A ∧ R⊆B ∧ bad B := by simpa [S] using hB
  refine ⟨B,hB'.2.1,hB'.1,hB'.2.2,?_⟩
  intro C hBC hCA hc
  have hC : C∈S := by simp [S,hCA,hB'.2.1.trans hBC,hc]
  exact (Finset.eq_of_subset_of_card_le hBC (hmax C hC)).symm

theorem local_obligations (A R : Finset Q) (bad : Finset Q → Prop)
    (hR : R⊆A) (hdown : ∀ B C, B⊆C → bad C → bad B) :
    (¬ bad R) ↔ ∀ B, MaxBad A bad B → ∃ q∈R, q∈A\B := by
  classical
  constructor
  · intro hn B hB
    by_contra h
    push_neg at h
    have hrb : R⊆B := by
      intro q hq
      by_contra hqb
      exact h q hq (Finset.mem_sdiff.mpr ⟨hR hq,hqb⟩)
    exact hn (hdown _ _ hrb hB.2.1)
  · intro hall hb
    obtain ⟨B,hrb,hB⟩ := extend_bad A R bad hR hb
    obtain ⟨q,hq,hq'⟩ := hall B hB
    exact (Finset.mem_sdiff.mp hq').2 (hrb hq)

noncomputable def clauses (A : Finset Q) (bad : Finset Q → Prop) : Finset (Finset Q) := by
  classical
  exact (A.powerset.filter (MaxBad A bad)).image (fun B => A\B)

theorem mem_clauses (A : Finset Q) (bad : Finset Q → Prop) (C : Finset Q) :
    C∈clauses A bad ↔ ∃ B, MaxBad A bad B ∧ C=A\B := by
  classical
  constructor
  · intro h
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp h
    exact ⟨B,(Finset.mem_filter.mp hB).2,he.symm⟩
  · rintro ⟨B,hB,rfl⟩
    exact Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1,hB⟩,rfl⟩

noncomputable def allClauses (tests : Finset T) (A : T → Finset Q)
    (bad : T → Finset Q → Prop) : Finset (Finset Q) :=
  tests.biUnion fun t => clauses (A t) (bad t)

def Hits (O : Finset (Finset Q)) (R : Finset Q) : Prop :=
  ∀ C∈O, ∃ q∈R, q∈C

theorem global_obligations (tests : Finset T) (A : T → Finset Q)
    (bad : T → Finset Q → Prop)
    (hdown : ∀ t B C, B⊆C → bad t C → bad t B) (R : Finset Q) :
    (∀ t∈tests, ¬ bad t (R∩A t)) ↔ Hits (allClauses tests A bad) R := by
  classical
  constructor
  · intro h C hC
    obtain ⟨t,ht,hC'⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨B,hB,rfl⟩ := (mem_clauses _ _ _).mp hC'
    obtain ⟨q,hq,hq'⟩ := (local_obligations (A t) (R∩A t) (bad t)
      Finset.inter_subset_right (hdown t)).mp (h t ht) B hB
    exact ⟨q,(Finset.mem_inter.mp hq).1,hq'⟩
  · intro h t ht
    apply (local_obligations (A t) (R∩A t) (bad t)
      Finset.inter_subset_right (hdown t)).mpr
    intro B hB
    have hc : A t\B ∈ allClauses tests A bad :=
      Finset.mem_biUnion.mpr ⟨t,ht,(mem_clauses _ _ _).mpr ⟨B,hB,rfl⟩⟩
    obtain ⟨q,hq,hq'⟩ := h _ hc
    exact ⟨q,Finset.mem_inter.mpr ⟨hq,(Finset.mem_sdiff.mp hq').1⟩,hq'⟩

omit [DecidableEq Q] in
theorem subsumption (O D : Finset (Finset Q)) (hD : D⊆O)
    (hsmall : ∀ C∈O, ∃ B∈D, B⊆C) (R : Finset Q) :
    Hits D R ↔ Hits O R := by
  constructor
  · intro h C hc
    obtain ⟨B,hB,hsub⟩ := hsmall C hc
    obtain ⟨q,hq,hqb⟩ := h B hB
    exact ⟨q,hq,hsub hqb⟩
  · intro h C hc
    exact h C (hD hc)

def hit (O : Finset (Finset Q)) (q : Q) : Finset (Finset Q) :=
  O.filter fun C => q∈C

theorem covers_iff (O : Finset (Finset Q)) (R : Finset Q) :
    PersistenceCertificates.Joint.Covers (hit O) O R ↔ Hits O R := by
  constructor
  · intro h C hC
    obtain ⟨q,hq,hq'⟩ := h C hC
    exact ⟨q,hq,(Finset.mem_filter.mp hq').2⟩
  · intro h C hC
    obtain ⟨q,hq,hq'⟩ := h C hC
    exact ⟨q,hq,Finset.mem_filter.mpr ⟨hC,hq'⟩⟩

/-- Reuse the existing verified weighted cover DP, with finite local
bad predicates. A geometric encoding supplies the downward closure
of bad readings and the local-to-global equivalence. -/
theorem minimum (tests : Finset T) (A : T → Finset Q)
    (bad : T → Finset Q → Prop)
    (hdown : ∀ t B C, B⊆C → bad t C → bad t B)
    (items : List Q) (cost : Q → ℕ) (budget : ℕ) :
    PersistenceCertificates.Joint.Within
      (PersistenceCertificates.Joint.dp (hit (allClauses tests A bad)) cost items
        (allClauses tests A bad)) budget ↔
    ∃ R : Finset Q, R⊆items.toFinset ∧ (∀ t∈tests, ¬ bad t (R∩A t)) ∧
      (∑ q∈R,cost q)≤budget := by
  rw [PersistenceCertificates.Joint.dp_optimal]
  unfold PersistenceCertificates.Joint.Feasible
  simp only [covers_iff,← global_obligations tests A bad hdown]

omit [DecidableEq Q] in
theorem empty_clause_impossible (O : Finset (Finset Q)) (h : ∅∈O) (R : Finset Q) :
    ¬ Hits O R := by
  intro hR
  obtain ⟨q,_,hq⟩ := hR ∅ h
  exact Finset.not_mem_empty q hq

end Obligations

namespace Tests
open PersistenceCertificates.Joint

def sample : Finset (Finset (Fin 2)) := {{0,1}}
def weights (q : Fin 2) : ℕ := if q=0 then 2 else 7
def solve (items : List (Fin 2)) : Option ℕ := dp (hit sample) weights items sample
theorem alternative : solve [0,1] = some 2 := by decide
theorem restricted : solve [1] = some 7 := by decide
theorem impossible : solve [] = none := by decide

theorem midpoint : 0 ≤ interp (-1) 2 (1/2) ∧ 0 ≤ interp 2 (-1) (1/2) := by
  norm_num [interp]

#print axioms alternative
#print axioms restricted
#print axioms impossible
#print axioms midpoint
end Tests

#print axioms inversion_extrema
#print axioms adjacent_witness
#print axioms interval_iff
#print axioms segment_clip_iff
#print axioms extend_bad
#print axioms local_obligations
#print axioms global_obligations
#print axioms subsumption
#print axioms minimum
#print axioms empty_clause_impossible
end PrismUniqueCrossing


namespace PrismUniqueCrossing
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Boundary

/-- Move from barycentric weights along a direction until a coordinate
vanishes, without leaving the nonnegative orthant. -/
theorem push_boundary {V : Type} [Fintype V] (w d : V → ℝ)
    (hw : ∀ v, 0≤w v) (hn : ∃ v, d v<0) :
    ∃ t : ℝ, 0≤t ∧ (∀ v, 0≤w v+t*d v) ∧ ∃ v, w v+t*d v=0 := by
  classical
  let S := Finset.univ.filter (fun v : V => d v<0)
  obtain ⟨v,hv⟩ := hn
  have hS : S.Nonempty := ⟨v,by simp [S,hv]⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun v => w v / (-d v)) hS
  have hi' : d i<0 := (Finset.mem_filter.mp hi).2
  let t := w i / (-d i)
  have ht : 0≤t := div_nonneg (hw i) (neg_nonneg.mpr hi'.le)
  refine ⟨t,ht,?_,i,?_⟩
  · intro j
    by_cases hj : d j<0
    · have h := hmin j (by simp [S,hj])
      have hh : t * (-d j) ≤ w j :=
        (le_div_iff₀ (neg_pos.mpr hj)).mp h
      linarith
    · exact add_nonneg (hw j) (mul_nonneg ht (le_of_not_gt hj))
  · have h : t * (-d i) = w i := by
      dsimp [t]
      exact div_mul_cancel₀ _ (neg_ne_zero.mpr (ne_of_lt hi'))
    linarith

theorem direction_exists (a : Fin 3 → ℝ) :
    ∃ d : Fin 3 → ℝ, (∑ v,d v)=0 ∧ mix d a=0 ∧ ∃ v,d v≠0 := by
  by_cases h : a 0=a 1 ∧ a 1=a 2
  · let d : Fin 3 → ℝ := fun v => if v=0 then 1 else if v=1 then -1 else 0
    refine ⟨d,?_,?_,0,by norm_num [d]⟩
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      norm_num [d,Fin.sum_univ_three,h20,h21]
    · simp [d,mix,Fin.sum_univ_three,h.1] <;> norm_num
  · let d : Fin 3 → ℝ := fun v => if v=0 then a 1-a 2 else if v=1 then a 2-a 0 else a 0-a 1
    refine ⟨d,?_,?_,?_⟩
    · simp [d,Fin.sum_univ_three] <;> ring
    · simp [d,mix,Fin.sum_univ_three] <;> ring
    · by_cases h12 : a 1=a 2
      · have h01 : a 0≠a 1 := fun he => h ⟨he,h12⟩
        exact ⟨2,by simpa [d] using sub_ne_zero.mpr h01⟩
      · exact ⟨0,by simpa [d] using sub_ne_zero.mpr h12⟩

theorem negative_direction {V : Type} [Fintype V] (d : V → ℝ)
    (hz : (∑ v,d v)=0) (hn : ∃ v,d v≠0) :
    ∃ v,d v<0 := by
  classical
  by_contra hh
  push_neg at hh
  obtain ⟨i,hi⟩ := hn
  have hp : 0<d i := lt_of_le_of_ne (hh i) (Ne.symm hi)
  have hs : d i ≤ ∑ v,d v := Finset.single_le_sum (fun v _ => hh v) (Finset.mem_univ i)
  linarith

theorem mix_move {V : Type} [Fintype V] (w d a : V → ℝ) (t : ℝ) :
    mix (fun v => w v+t*d v) a = mix w a+t*mix d a := by
  simp only [mix,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- A feasible point of the triangle has a feasible point on its
boundary. The first affine observable is preserved; the second does
not decrease. No assumption on generic position or strict inequalities. -/
theorem triangle_boundary_iff (a b : Fin 3 → ℝ) :
    (∃ w, Weights w ∧ 0 ≤ mix w a ∧ 0 ≤ mix w b) ↔
    ∃ w, Weights w ∧ 0 ≤ mix w a ∧ 0 ≤ mix w b ∧ ∃ i,w i=0 := by
  constructor
  · rintro ⟨w,hw,ha,hb⟩
    obtain ⟨d,hd,hd',hn⟩ := direction_exists a
    have he : ∃ e : Fin 3 → ℝ, (∑ v,e v)=0 ∧ mix e a=0 ∧
        0 ≤ mix e b ∧ ∃ v,e v≠0 := by
      by_cases hh : 0 ≤ mix d b
      · exact ⟨d,hd,hd',hh,hn⟩
      · refine ⟨fun v => -d v,?_,?_,?_,?_⟩
        · simp [Finset.sum_neg_distrib,hd]
        · have h : mix (fun v => -d v) a = -mix d a := by
            simp [mix,neg_mul,Finset.sum_neg_distrib]
          rw [h,hd',neg_zero]
        · have h : mix (fun v => -d v) b = -mix d b := by
            simp [mix,neg_mul,Finset.sum_neg_distrib]
          rw [h]
          linarith
        · obtain ⟨v,hv⟩ := hn
          exact ⟨v,neg_ne_zero.mpr hv⟩
    obtain ⟨e,he,hea,heb,hen⟩ := he
    obtain ⟨t,ht,htw,hi⟩ := push_boundary w e hw.1 (negative_direction e he hen)
    refine ⟨fun v => w v+t*e v,⟨htw,?_⟩,?_,?_,hi⟩
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,he,hw.2]
    · rw [mix_move,hea,mul_zero,add_zero]
      exact ha
    · rw [mix_move]
      exact add_nonneg hb (mul_nonneg ht heb)
  · rintro ⟨w,hw,ha,hb,_⟩
    exact ⟨w,hw,ha,hb⟩
end Boundary

section Reads
variable {Q T : Type} [DecidableEq Q]

def Agrees (f g : Q → ℝ) (R : Finset Q) : Prop := ∀ q∈R, g q=f q
def BadRead (l u f : Q → ℝ) (test : (Q → ℝ) → Prop) (R : Finset Q) : Prop :=
  ∃ g, Box l u g ∧ Agrees f g R ∧ test g

omit [DecidableEq Q] in
theorem bad_down (l u f : Q → ℝ) (test : (Q → ℝ) → Prop)
    (B C : Finset Q) (h : B⊆C) (hb : BadRead l u f test C) :
    BadRead l u f test B := by
  obtain ⟨g,hg,ha,ht⟩ := hb
  exact ⟨g,hg,fun q hq => ha q (h hq),ht⟩

def Local (S : Finset Q) (test : (Q → ℝ) → Prop) : Prop :=
  ∀ g h : Q → ℝ, (∀ q∈S, g q=h q) → (test g ↔ test h)

omit [DecidableEq Q] in
theorem inversion_local {V : Type} [Fintype V] (left right : V → Q)
    (S : Finset Q) (hl : ∀ v,left v∈S) (hr : ∀ v,right v∈S) :
    Local S (Inversion left right) := by
  intro g h he
  have hL : g ∘ left = h ∘ left := funext (fun v => he _ (hl v))
  have hR : g ∘ right = h ∘ right := funext (fun v => he _ (hr v))
  unfold Inversion
  rw [hL,hR]

/-- Independent box completion can be patched by actual values outside
a test support, including all other offered reads. -/
theorem bad_local (l u f : Q → ℝ) (hf : Box l u f)
    (S A R : Finset Q) (hR : R⊆A) (test : (Q → ℝ) → Prop) (hl : Local S test) :
    BadRead l u f test (R∩(S∩A)) ↔ BadRead l u f test R := by
  constructor
  · rintro ⟨g,hg,ha,ht⟩
    let h : Q → ℝ := fun q => if q∈S then g q else f q
    have hbox : Box l u h := by
      intro q
      by_cases hq : q∈S
      · simpa [h,hq] using hg q
      · simpa [h,hq] using hf q
    have hag : Agrees f h R := by
      intro q hq
      by_cases hqs : q∈S
      · simp [h,hqs,ha q (Finset.mem_inter.mpr ⟨hq,Finset.mem_inter.mpr ⟨hqs,hR hq⟩⟩)]
      · simp [h,hqs]
    have he : ∀ q∈S,g q=h q := by
      intro q hq
      simp [h,hq]
    exact ⟨h,hbox,hag,(hl g h he).mp ht⟩
  · exact bad_down l u f test _ _ Finset.inter_subset_left

/-- Integrated budget theorem for a finite list of local geometric
violations of independent-box completions. The only geometric premise
is that the specified test depends on its stated support. -/
theorem minimum_readings (l u f : Q → ℝ) (hf : Box l u f)
    (tests : Finset T) (S : T → Finset Q) (test : T → (Q → ℝ) → Prop)
    (hl : ∀ t, Local (S t) (test t))
    (items : List Q) (cost : Q → ℕ) (budget : ℕ) :
    let O := allClauses tests (fun t => S t∩items.toFinset)
      (fun t => BadRead l u f (test t))
    PersistenceCertificates.Joint.Within
      (PersistenceCertificates.Joint.dp (hit O) cost items O) budget ↔
    ∃ R : Finset Q, R⊆items.toFinset ∧
      (∀ g, Box l u g → Agrees f g R → ∀ t∈tests, ¬ test t g) ∧
      (∑ q∈R,cost q)≤budget := by
  dsimp only
  rw [minimum tests (fun t => S t∩items.toFinset)
    (fun t => BadRead l u f (test t)) (fun t => bad_down l u f (test t))]
  constructor
  · rintro ⟨R,hR,hbad,hc⟩
    refine ⟨R,hR,?_,hc⟩
    intro g hg ha t ht hb
    exact hbad t ht ((bad_local l u f hf (S t) items.toFinset R hR (test t) (hl t)).mpr
      ⟨g,hg,ha,hb⟩)
  · rintro ⟨R,hR,hbad,hc⟩
    refine ⟨R,hR,?_,hc⟩
    intro t ht h
    obtain ⟨g,hg,ha,hb⟩ :=
      (bad_local l u f hf (S t) items.toFinset R hR (test t) (hl t)).mp h
    exact hbad g hg ha t ht hb
end Reads

#print axioms push_boundary
#print axioms triangle_boundary_iff
#print axioms inversion_local
#print axioms bad_local
#print axioms minimum_readings
end PrismUniqueCrossing


namespace PrismUniqueCrossing
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section UpdatedBounds
variable {Q : Type} [DecidableEq Q]

def lower (l f : Q → ℝ) (R : Finset Q) (q : Q) : ℝ := if q∈R then f q else l q
def upper (u f : Q → ℝ) (R : Finset Q) (q : Q) : ℝ := if q∈R then f q else u q

theorem updated_box (l u f g : Q → ℝ) (R : Finset Q) (hf : Box l u f) :
    Box (lower l f R) (upper u f R) g ↔ Box l u g ∧ Agrees f g R := by
  constructor
  · intro h
    constructor
    · intro q
      by_cases hq : q∈R
      · have hh : f q ≤ g q ∧ g q ≤ f q := by simpa [lower,upper,hq] using h q
        rw [le_antisymm hh.2 hh.1]
        exact hf q
      · simpa [lower,upper,hq] using h q
    · intro q hq
      have hh : f q ≤ g q ∧ g q ≤ f q := by simpa [lower,upper,hq] using h q
      exact le_antisymm hh.2 hh.1
  · rintro ⟨hg,ha⟩ q
    by_cases hq : q∈R
    · simp [lower,upper,hq,ha q hq]
    · simpa [lower,upper,hq] using hg q

theorem read_inversion_extrema {V : Type} [Fintype V] (l u f : Q → ℝ)
    (R : Finset Q) (hf : Box l u f) (left right : V → Q) (hd : ∀ v z,left v≠right z) :
    BadRead l u f (Inversion left right) R ↔
    ∃ w : V → ℝ, Weights w ∧ 0 ≤ mix w (upper u f R ∘ left) ∧
      mix w (lower l f R ∘ right) ≤ 0 := by
  have h : ∀ q, lower l f R q ≤ upper u f R q := by
    intro q
    by_cases hq : q∈R
    · simp [lower,upper,hq]
    · simpa [lower,upper,hq] using (hf q).1.trans (hf q).2
  rw [← inversion_extrema _ _ h left right hd]
  constructor
  · rintro ⟨g,hg,ha,hi⟩
    exact ⟨g,(updated_box l u f g R hf).mpr ⟨hg,ha⟩,hi⟩
  · rintro ⟨g,hg,hi⟩
    obtain ⟨hb,ha⟩ := (updated_box l u f g R hf).mp hg
    exact ⟨g,hb,ha,hi⟩
end UpdatedBounds

#print axioms updated_box
#print axioms read_inversion_extrema
end PrismUniqueCrossing
