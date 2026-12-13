import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Sequences
open Set Filter Topology
namespace Cleavage
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
abbrev E (X : Type*) := Set (X × X)
def L (s : E X) := Prod.fst '' s
def R (s : E X) := Prod.snd '' s
def Arm (s : Set X) (p : X) :=
  ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 p)
theorem arm (s : Set X) (p : X) : Arm s p ↔ p ∈ closure s :=
  mem_closure_iff_seq_limit.symm
def Test (P : E X → Prop) := ∀ s : E X, Disjoint (L s) (R s) →
  ∃ c : ℕ → E X, s ⊆ ⋃ n, c n ∧ ∀ n, P (c n)
def One (s : E X) := ∀ p ∈ L s, ¬ Arm (R s) p
def Two (s : E X) := ∀ p, Arm (L s) p → ¬ Arm (R s) p
def Divides (X : Type*) [TopologicalSpace X] := ∀ A : Set X,
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ ∀ x ∈ A, ∀ y ∉ A, ∃ n, x ∈ U n ∧ y ∉ U n
def Cleaves (X : Type*) [TopologicalSpace X] := ∀ A : Set X,
  ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ ∀ x ∈ A, ∀ y ∉ A, ∃ n, f n x ≠ f n y
omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem cut (A : Set X) : Disjoint (L (A ×ˢ Aᶜ)) (R (A ×ˢ Aᶜ)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
  exact hv.2 (h.symm ▸ hu.1)
theorem p5 : Divides X ↔ Test (One (X := X)) := by
  constructor
  · intro d s h
    obtain ⟨U,o,k⟩ := d (L s)
    refine ⟨fun n => U n ×ˢ (U n)ᶜ,?_,?_⟩
    · rintro ⟨x,y⟩ e
      obtain ⟨n,a,b⟩ := k x ⟨(x,y),e,rfl⟩ y
        (fun m => Set.disjoint_left.mp h m ⟨(x,y),e,rfl⟩)
      exact mem_iUnion.mpr ⟨n,a,b⟩
    · rintro n _ ⟨u,hu,rfl⟩ ha
      apply closure_minimal (s := R (U n ×ˢ (U n)ᶜ)) _ (o n).isClosed_compl
        ((arm _ _).mp ha) hu.1
      rintro _ ⟨v,hv,rfl⟩
      exact hv.2
  · intro t A
    obtain ⟨c,h,k⟩ := t _ (cut A)
    refine ⟨fun n => (closure (R (c n)))ᶜ,fun _ => isClosed_closure.isOpen_compl,?_⟩
    intro x hx y hy
    obtain ⟨n,e⟩ := mem_iUnion.mp (h (show (x,y) ∈ A ×ˢ Aᶜ from ⟨hx,hy⟩))
    exact ⟨n,fun m => k n x ⟨(x,y),e,rfl⟩ ((arm _ _).mpr m),
      fun m => m (subset_closure ⟨(x,y),e,rfl⟩)⟩
theorem p4 [NormalSpace X] : Cleaves X ↔ Test (Two (X := X)) := by
  constructor
  · intro d s h
    obtain ⟨f,o,k⟩ := d (L s)
    let g : ℕ × Bool → X → ℝ := fun i => if i.2 then f i.1 else -f i.1
    have cg (i) : Continuous (g i) := by
      unfold g
      split
      · exact o _
      · exact (o _).neg
    obtain ⟨e,he⟩ := exists_surjective_nat ((ℕ × Bool) × ℚ × ℚ)
    let B := fun t : (ℕ × Bool) × ℚ × ℚ =>
      {z : X × X | g t.1 z.1 ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) < t.2.2 ∧
        (t.2.2 : ℝ) ≤ g t.1 z.2}
    refine ⟨fun n => B (e n),?_,?_⟩
    · rintro ⟨x,y⟩ a
      obtain ⟨n,b⟩ := k x ⟨(x,y),a,rfl⟩ y
        (fun m => Set.disjoint_left.mp h m ⟨(x,y),a,rfl⟩)
      have ex : ∃ i, g i x < g i y := by
        rcases lt_or_gt_of_ne b with l|l
        · exact ⟨(n,true),l⟩
        · exact ⟨(n,false),neg_lt_neg l⟩
      obtain ⟨i,l⟩ := ex
      obtain ⟨r,a₁,a₂⟩ := exists_rat_btwn l
      obtain ⟨q,b₁,b₂⟩ := exists_rat_btwn a₂
      obtain ⟨j,hj⟩ := he (i,r,q)
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      change (x,y) ∈ B (e j)
      rw [hj]
      exact ⟨a₁.le,b₁,b₂.le⟩
    · intro n p l r
      obtain ⟨u,hu,_⟩ := id l
      obtain ⟨v,hv,_⟩ := hu 0
      have a : g (e n).1 p ≤ ((e n).2.1 : ℝ) := by
        apply closure_minimal _ (isClosed_le (cg _) continuous_const) ((arm _ _).mp l)
        rintro _ ⟨x,hx,rfl⟩
        exact hx.1
      have b : ((e n).2.2 : ℝ) ≤ g (e n).1 p := by
        apply closure_minimal _ (isClosed_le continuous_const (cg _)) ((arm _ _).mp r)
        rintro _ ⟨x,hx,rfl⟩
        exact hx.2.2
      exact (not_lt_of_ge (b.trans a)) hv.2.1
  · intro t A
    obtain ⟨c,h,k⟩ := t _ (cut A)
    have dis (n) : Disjoint (closure (L (c n))) (closure (R (c n))) := by
      exact Set.disjoint_left.mpr fun p a b => k n p ((arm _ _).mpr a) ((arm _ _).mpr b)
    choose f hf using fun n => exists_continuous_zero_one_of_isClosed
      isClosed_closure isClosed_closure (dis n)
    refine ⟨fun n => f n,fun n => (f n).continuous,?_⟩
    intro x hx y hy
    obtain ⟨n,e⟩ := mem_iUnion.mp (h (show (x,y) ∈ A ×ˢ Aᶜ from ⟨hx,hy⟩))
    refine ⟨n,fun eq => zero_ne_one (α := ℝ) ?_⟩
    exact ((hf n).1 (subset_closure ⟨(x,y),e,rfl⟩)).symm.trans
      (eq.trans ((hf n).2.1 (subset_closure ⟨(x,y),e,rfl⟩)))
#print axioms p4
#print axioms p5
#print axioms arm
end Cleavage
