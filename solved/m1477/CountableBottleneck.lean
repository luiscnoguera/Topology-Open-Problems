import Mathlib
open Set Topology
namespace CountableBottleneck
noncomputable section
open Classical

def SpecRel {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → y ∈ U

theorem finiteOmission {X : Type*} [TopologicalSpace X]
    (x : X) (F : Finset X) (h : ∀ y ∈ F, ¬ SpecRel x y) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ F, y ∉ U := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨univ,isOpen_univ,mem_univ x,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨V,hV,hxV,havoid⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hn := h a (Finset.mem_insert_self a F)
    unfold SpecRel at hn
    push_neg at hn
    obtain ⟨W,hW,hxW,haW⟩ := hn
    refine ⟨V ∩ W,hV.inter hW,⟨hxV,hxW⟩,?_⟩
    intro y hy hyVW
    rcases Finset.mem_insert.mp hy with hya | hyF
    · subst y
      exact haW hyVW.2
    · exact havoid y hyF hyVW.1

theorem finiteOpenTrace {X : Type*} [TopologicalSpace X]
    (A : Set X) (B : Finset X) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ SpecRel a b) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ ∀ b ∈ B, b ∉ U := by
  classical
  have hex : ∀ a : A, ∃ U : Set X, IsOpen U ∧ (a : X) ∈ U ∧
      ∀ b ∈ B, b ∉ U := fun a => finiteOmission a.val B (h a.val a.property)
  choose V hVo hVa hVb using hex
  refine ⟨⋃ a : A, V a,isOpen_iUnion hVo,?_,?_⟩
  · intro a ha
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hVa ⟨a,ha⟩⟩
  · intro b hb hbu
    obtain ⟨a,ha⟩ := mem_iUnion.mp hbu
    exact hVb a b hb ha

def UpHull {X : Type*} [TopologicalSpace X] (F : Finset X) : Set X :=
  {y | ∃ a ∈ F, SpecRel a y}

theorem newIncomparable {X : Type*} [TopologicalSpace X]
    (x : X) (U : Set X) (F : Finset X) (hU : IsOpen U) (hx : x ∈ U)
    (hn : ∀ a ∈ F, ¬ SpecRel x a)
    (hfail : x ∉ interior (UpHull (insert x F))) :
    ∃ y ∈ U, ¬ SpecRel x y ∧ ∀ a ∈ F, ¬ SpecRel a y ∧ ¬ SpecRel y a := by
  classical
  obtain ⟨V,hV,hxV,havoid⟩ := finiteOmission x F hn
  have hsub : ¬ U ∩ V ⊆ UpHull (insert x F) := by
    intro h
    exact hfail (interior_maximal h (hU.inter hV) ⟨hx,hxV⟩)
  obtain ⟨y,hy,hyout⟩ := Set.not_subset.mp hsub
  refine ⟨y,hy.1,?_,?_⟩
  · intro hr
    exact hyout ⟨x,Finset.mem_insert_self x F,hr⟩
  · intro a ha
    constructor
    · intro hr
      exact hyout ⟨a,Finset.mem_insert_of_mem ha,hr⟩
    · intro hr
      exact havoid a ha (hr V hV hy.2)

theorem incompatibleForcedBits {X : Type*} [Preorder X] (L U C : Set X)
    (hsep : ∀ l ∈ L, ∀ u ∈ U, l ≤ u)
    (hup : ∀ a ∈ C, ∀ b, a ≤ b → b ∈ C) :
    ¬ ((∃ l ∈ L, l ∈ C) ∧ (∃ u ∈ U, u ∉ C)) := by
  rintro ⟨⟨l,hl,hlC⟩,⟨u,hu,huC⟩⟩
  exact huC (hup l hlC u (hsep l hl u hu))

end
end CountableBottleneck

#print axioms CountableBottleneck.finiteOmission
#print axioms CountableBottleneck.finiteOpenTrace
#print axioms CountableBottleneck.newIncomparable
#print axioms CountableBottleneck.incompatibleForcedBits
