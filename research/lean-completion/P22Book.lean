import RelationalCertificates

/-! P22: prove hereditary paracompactness on actual subspaces of the square,
not just the ambient minimal-rectangle countability estimate. -/
namespace LeanCompletionP22
open Set Topology MinimalRectangles StarComponents
set_option autoImplicit false
set_option warningAsError true
universe u

theorem square_hereditarily_paracompact
    {T X : Type u} [PartialOrder T] [TopologicalSpace X]
    (C : T → Set X)
    (ho : ∀ t, IsOpen (C t)) (hc : ∀ t, IsClosed (C t))
    (hm : ∀ a b, a≤b → C b ⊆ C a)
    (hmeet : ∀ a b, (C a ∩ C b).Nonempty → a≤b ∨ b≤a)
    (ha : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b → a=b) → A.Countable)
    (hl : ∀ a : T, (Iic a).Countable)
    (hw : WellFounded (fun q p : T × T => q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p))
    (hb : ∀ x : X, ∀ O : Set X, IsOpen O → x∈O → ∃ t, x∈C t ∧ C t⊆O)
    (S : Set (X × X)) : ParacompactSpace S := by
  classical
  constructor
  intro I U hU hcover
  let R (p : T × T) : Set S :=
    (Subtype.val : S → X × X) ⁻¹' (C p.1 ×ˢ C p.2)
  have hRo (p : T × T) : IsOpen (R p) :=
    ((ho p.1).prod (ho p.2)).preimage continuous_subtype_val
  have hRc (p : T × T) : IsClosed (R p) :=
    Topology.IsInducing.isClosed_preimage Topology.IsInducing.subtypeVal (C p.1 ×ˢ C p.2)
      (IsClosed.prod (hc p.1) (hc p.2))
  have hRm (p q : T × T) (h1 : q.1≤p.1) (h2 : q.2≤p.2) : R p⊆R q :=
    fun _ hx => ⟨hm _ _ h1 hx.1,hm _ _ h2 hx.2⟩
  let P (p : T × T) : Prop := ∃ i : I, R p ⊆ U i
  let M : Set (T × T) := {p ∈ MinimalRectangles.Minimal P | (R p).Nonempty}
  have hM : Anti M := fun p hp q hq => minimal_anti P p hp.1 q hq.1
  have hcov (x : S) : ∃ p : M, x∈R p.val := by
    obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp (hU i)
    have hxO : x.val∈O := by
      change x∈(Subtype.val : S → X × X) ⁻¹' O
      rw [hEq]
      exact hxi
    obtain ⟨A,B,hA,hB,hxA,hxB,hAB⟩ := isOpen_prod_iff.mp hO x.val.1 x.val.2 hxO
    obtain ⟨a,hxa,haA⟩ := hb x.val.1 A hA hxA
    obtain ⟨b,hxb,hbB⟩ := hb x.val.2 B hB hxB
    have hp : P (a,b) := by
      refine ⟨i,?_⟩
      intro y hy
      rw [← hEq]
      exact hAB ⟨haA hy.1,hbB hy.2⟩
    obtain ⟨q,hq,hqa,hqb⟩ := minimal_below P hw (a,b) hp
    have hxq : x∈R q := hRm (a,b) q hqa hqb ⟨hxa,hxb⟩
    exact ⟨⟨q,hq,x,hxq⟩,hxq⟩
  have hchoose (p : M) : ∃ i : I, R p.val⊆U i := p.property.1.1
  choose pick hpick using hchoose
  have hcount (p : M) : ({q : M | (R p.val ∩ R q.val).Nonempty} : Set M).Countable := by
    let A := {q ∈ M | Compat p.val q}
    have hA : A.Countable := compatible_neighbors_countable M hM ha ha hl hl p.val p.property
    let B : Set M := {q | (R p.val ∩ R q.val).Nonempty}
    have hi (q : B) : q.val.val∈A := by
      obtain ⟨x,hx,hx'⟩ := q.property
      exact ⟨q.val.property,hmeet _ _ ⟨x.val.1,hx.1,hx'.1⟩,
        hmeet _ _ ⟨x.val.2,hx.2,hx'.2⟩⟩
    let f : B → A := fun q => ⟨q.val.val,hi q⟩
    letI : Countable A := hA.to_subtype
    have hf : Function.Injective f := by
      intro q r he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : A => z.val) he
    letI : Countable B := hf.countable
    exact Set.to_countable B
  obtain ⟨V,hV,hVc,hVlf⟩ := locally_finite_of_shrunk_star_countable
    (fun p : M => R p.val) (fun p : M => U (pick p))
    (fun p => hRo p.val) (fun p => hU (pick p))
    (fun p => p.property.2) hcov
    (fun p => by rw [(hRc p.val).closure_eq]; exact hpick p) hcount
  refine ⟨M,V,fun p => (hV p).1,?_,hVlf,fun p => ⟨pick p,(hV p).2⟩⟩
  exact Set.eq_univ_of_forall (fun x => mem_iUnion.mpr (hVc x))

#print axioms square_hereditarily_paracompact
end LeanCompletionP22

namespace LeanCompletionP22
open Set Topology MinimalRectangles BranchCategory HereditaryCompression SouslinRepair
set_option autoImplicit false
set_option warningAsError true
universe u

/-- Product descent is a consequence of ordinary tree well-foundedness. -/
theorem product_wellFounded {T : Type u} [PartialOrder T]
    (hw : WellFounded ((· < ·) : T → T → Prop)) :
    WellFounded (fun q p : T × T => q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p) := by
  let R := fun q p : T × T => q.1≤p.1 ∧ q.2≤p.2 ∧ q≠p
  have h : ∀ a b : T, Acc R (a,b) := by
    intro a
    induction a using hw.induction with
    | h a iha =>
      intro b
      induction b using hw.induction with
      | h b ihb =>
        apply Acc.intro
        rintro ⟨c,d⟩ ⟨hc,hd,hne⟩
        by_cases he : c=a
        · subst c
          exact ihb d (lt_of_le_of_ne hd (fun he => hne (Prod.ext rfl he)))
        · exact iha c (lt_of_le_of_ne hc he) d
  exact ⟨fun p => h p.1 p.2⟩

def Branch (T : Type) [PartialOrder T] := {M : Set T // MaxChain M}
def Cylinder {T : Type} [PartialOrder T] (t : T) : Set (Branch T) :=
  {b | t∈b.val}

theorem cylinder_mono {T : Type} [PartialOrder T] (hT : TreeLike T)
    (a b : T) (hab : a≤b) : Cylinder b⊆Cylinder a :=
  fun x hx => maximal_downward hT x.property hx hab

theorem cylinder_meet {T : Type} [PartialOrder T] (a b : T)
    (h : (Cylinder a∩Cylinder b).Nonempty) : a≤b ∨ b≤a := by
  obtain ⟨x,hxa,hxb⟩ := h
  exact x.property.1 a hxa b hxb

theorem cylinder_nonempty {T : Type} [PartialOrder T] (t : T) :
    (Cylinder t).Nonempty := by
  obtain ⟨M,hM,ht⟩ := BranchCategory.FiniteMixedSums.chain_through t
  exact ⟨⟨M,hM⟩,ht⟩

/-- A countable dense family of branches would cover all the nodes,
contrary to uncountability, because every individual branch is countable. -/
theorem branch_nonseparable {T : Type} [PartialOrder T] [TopologicalSpace (Branch T)]
    (hu : ¬ Countable T) (ho : ∀ t : T, IsOpen (Cylinder t))
    (hchain : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b ∨ b≤a) → A.Countable) :
    ¬ SeparableWitness (Branch T) := by
  rintro ⟨D,hD,hd⟩
  letI : Countable D := hD.to_subtype
  have hcount : (⋃ b : D, b.val.val).Countable :=
    Set.countable_iUnion (fun b => hchain _ b.val.property.1)
  have he : (⋃ b : D, b.val.val) = (univ : Set T) := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨x,hx⟩ := cylinder_nonempty t
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff.mp (hd x) (Cylinder t) (ho t) hx
    exact mem_iUnion.mpr ⟨⟨y,hyD⟩,hy⟩
  rw [he] at hcount
  exact hu (Set.countable_univ_iff.mp hcount)

/-- Antichains in the tree bound cellularity of the actual branch space. -/
theorem branch_ccc {T : Type} [PartialOrder T] [TopologicalSpace (Branch T)]
    (hT : TreeLike T)
    (ha : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b → a=b) → A.Countable)
    (hb : ∀ x : Branch T, ∀ O : Set (Branch T), IsOpen O → x∈O →
      ∃ t, x∈Cylinder t ∧ Cylinder t⊆O) : ConePruning.CCC (Branch T) := by
  classical
  intro A hA hd
  have hpick (O : A) : ∃ t : T, Cylinder t⊆O.val := by
    obtain ⟨x,hx⟩ := (hA _ O.property).2
    obtain ⟨t,_,ht⟩ := hb x O.val (hA _ O.property).1 hx
    exact ⟨t,ht⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro O P he
    by_contra hn
    have hn' : O.val≠P.val := fun h => hn (Subtype.ext h)
    obtain ⟨x,hx⟩ := cylinder_nonempty (f O)
    exact Set.disjoint_left.mp (hd O.property P.property hn') (hf O hx) (hf P (he ▸ hx))
  have hc : (range f).Countable := ha _ (by
    rintro _ ⟨O,rfl⟩ _ ⟨P,rfl⟩ hOP
    by_contra hn
    have hn' : O.val≠P.val := fun h => hn (congrArg f (Subtype.ext h))
    obtain ⟨x,hx⟩ := cylinder_nonempty (f P)
    exact Set.disjoint_left.mp (hd O.property P.property hn')
      (hf O (cylinder_mono hT _ _ hOP hx)) (hf P hx))
  letI : Countable (range f) := hc.to_subtype
  let g : A → range f := fun O => ⟨f O,mem_range_self O⟩
  letI : Countable A := (show Function.Injective g from
    fun O P h => hinj (congrArg Subtype.val h)).countable
  exact Set.to_countable A

#print axioms product_wellFounded
#print axioms cylinder_mono
#print axioms cylinder_nonempty
#print axioms branch_nonseparable
#print axioms branch_ccc
end LeanCompletionP22

namespace LeanCompletionP22
open Set Topology BranchCategory HereditaryCompression SouslinRepair
set_option autoImplicit false
set_option warningAsError true

theorem cylinder_closed {T : Type} [PartialOrder T] [TopologicalSpace (Branch T)]
    (ho : ∀ t : T, IsOpen (Cylinder t)) (t : T) : IsClosed (Cylinder t) := by
  apply isOpen_compl_iff.mp
  have he : (Cylinder t)ᶜ = ⋃ j : {j : T | ¬ Compatible t j}, Cylinder j.val := by
    ext x
    constructor
    · intro hx
      rcases x.property.2 t with ht | ⟨j,hj,hinc⟩
      · exact False.elim (hx ht)
      · exact mem_iUnion.mpr ⟨⟨j,hinc⟩,hj⟩
    · intro hx ht
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact j.property (x.property.1 t ht j.val hj)
  rw [he]
  exact isOpen_iUnion (fun j => ho j.val)

/-- Abstract Souslin tree: uncountable, with countable chains and
antichains and well-ordered countable predecessor sets. -/
structure SouslinTreeData (T : Type) [PartialOrder T] : Prop where
  tree : TreeLike T
  wf : WellFounded ((· < ·) : T → T → Prop)
  uncountable : ¬ Countable T
  lower : ∀ t : T, (Iic t).Countable
  chain : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b ∨ b≤a) → A.Countable
  anti : ∀ A : Set T, (∀ a∈A, ∀ b∈A, a≤b → a=b) → A.Countable

def SouslinTreeExists : Prop :=
  ∃ (T : Type) (_ : PartialOrder T), SouslinTreeData T

/-- The remaining literature input concerns the ordered branch model,
not paracompactness, cellularity, hereditary Lindelöfness or density.
Those properties are derived below. -/
def NiceBranchModel : Prop :=
  ∃ (T : Type) (_ : PartialOrder T), SouslinTreeData T ∧
    ∃ (_ : LinearOrder (Branch T)) (_ : TopologicalSpace (Branch T)) (_ : T1Space (Branch T)),
      ConvexLocal (Branch T) ∧
      (∀ t : T, IsOpen (Cylinder t)) ∧
      (∀ x : Branch T, ∀ O : Set (Branch T), IsOpen O → x∈O →
        ∃ t, x∈Cylinder t ∧ Cylinder t⊆O)

def OffDiagonalParacompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ S : Set (X × X), (∀ p∈S, p.1≠p.2) → ParacompactSpace S

/-- Chapter 1, Q13 second clause, draft m21 / printed P22.
Souslin space is represented as a nonseparable hereditarily Lindelöf GO-space. -/
def P22Statement : Prop :=
  ∃ (X : Type) (_ : LinearOrder X) (_ : TopologicalSpace X) (_ : T1Space X),
    ConvexLocal X ∧ (∀ A : Set X, LindelofTrace A) ∧
      ¬ SeparableWitness X ∧ OffDiagonalParacompact X

theorem P22_from_model (hModel : NiceBranchModel) : P22Statement := by
  obtain ⟨T,_,hT,_,_,_,hGO,ho,hb⟩ := hModel
  have hccc := branch_ccc hT.tree hT.anti hb
  refine ⟨Branch T,inferInstance,inferInstance,inferInstance,hGO,
    ccc_go_hereditary hGO hccc,branch_nonseparable hT.uncountable ho hT.chain,?_⟩
  intro S _
  exact square_hereditarily_paracompact Cylinder ho (cylinder_closed ho)
    (cylinder_mono hT.tree) cylinder_meet hT.anti hT.lower (product_wellFounded hT.wf) hb S

theorem P22_implies_notSH (h : P22Statement) : ¬ SouslinLOTS.{0} := by
  rintro hSH
  obtain ⟨X,_,_,_,hGO,hHL,hn,_⟩ := h
  exact hn (SH_lots_to_go hSH hGO (hereditary_trace_ccc hHL))

/-- Conditional only on the classical tree/line equivalence and the
integer-sibling ordered branch model construction in Bennett–Lutzer–Rudin
before Proposition 4.3. Not a formal relative consistency proof. -/
theorem P22_book
    (hTreeSH : SouslinTreeExists ↔ ¬ SouslinLOTS.{0})
    (hModify : SouslinTreeExists → NiceBranchModel) :
    P22Statement ↔ SouslinTreeExists :=
  ⟨fun h => hTreeSH.mpr (P22_implies_notSH h),fun h => P22_from_model (hModify h)⟩

#print axioms cylinder_closed
#print axioms P22_from_model
#print axioms P22_implies_notSH
#print axioms P22_book
end LeanCompletionP22
