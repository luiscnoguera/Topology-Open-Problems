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
    ((hc p.1).prod (hc p.2)).preimage continuous_subtype_val
  have hRm (p q : T × T) (h1 : q.1≤p.1) (h2 : q.2≤p.2) : R p⊆R q :=
    fun _ hx => ⟨hm _ _ h1 hx.1,hm _ _ h2 hx.2⟩
  let P (p : T × T) : Prop := ∃ i : I, R p ⊆ U i
  let M : Set (T × T) := {p ∈ Minimal P | (R p).Nonempty}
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
      exact congrArg Subtype.val he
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
