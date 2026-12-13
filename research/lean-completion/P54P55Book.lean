import P54SequentialTransfer

namespace LeanCompletionP54
open Set Topology TopologicalSpace Filter TestSpaceCertificates DirectSplitting SequentialTransfer
set_option autoImplicit false
set_option warningAsError true

universe u

noncomputable def neighborhoodTest {Y : Type u} (B : ℕ → Set Y) (y : Y) (n : ℕ) : Set Y := by
  classical
  exact if y ∈ B n then B n else univ

noncomputable def nestedTests {Y : Type u} (B : ℕ → Set Y) (y : Y) : ℕ → Set Y
  | 0 => neighborhoodTest B y 0
  | n+1 => nestedTests B y n ∩ neighborhoodTest B y (n+1)

theorem nested_open {Y : Type u} [TopologicalSpace Y] (B : ℕ → Set Y)
    (ho : ∀ n, IsOpen (B n)) (y : Y) (n : ℕ) :
    IsOpen (nestedTests B y n) := by
  classical
  have h (k : ℕ) : IsOpen (neighborhoodTest B y k) := by
    unfold neighborhoodTest
    split_ifs <;> first | exact ho k | exact isOpen_univ
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.inter (h (n+1))

theorem nested_mem {Y : Type u} (B : ℕ → Set Y) (y : Y) (n : ℕ) :
    y ∈ nestedTests B y n := by
  classical
  have h (k : ℕ) : y ∈ neighborhoodTest B y k := by
    unfold neighborhoodTest
    split_ifs with hk
    · exact hk
    · exact mem_univ y
  induction n with
  | zero => exact h 0
  | succ n ih => exact ⟨ih,h (n+1)⟩

theorem nested_antitone {Y : Type u} (B : ℕ → Set Y) (y : Y) :
    Antitone (nestedTests B y) :=
  antitone_nat_of_succ_le (fun _ => inter_subset_left)

theorem nested_inside {Y : Type u} (B : ℕ → Set Y) (y : Y) (n : ℕ)
    (hy : y∈B n) : nestedTests B y n ⊆ B n := by
  classical
  have he : neighborhoodTest B y n = B n := by simp [neighborhoodTest,hy]
  cases n with
  | zero => exact he.le
  | succ n => exact inter_subset_right.trans he.le

theorem second_countable_sequence_basis (Y : Type u) [TopologicalSpace Y]
    [SecondCountableTopology Y] :
    ∃ B : ℕ → Set Y, (∀ n, IsOpen (B n)) ∧
      (∀ y V, IsOpen V → y∈V → ∃ n, y∈B n ∧ B n⊆V) := by
  classical
  let F := insert (univ : Set Y) (countableBasis Y)
  have hc : F.Countable := (countable_countableBasis Y).insert _
  obtain ⟨B,hB⟩ := hc.exists_eq_range ⟨univ,mem_insert _ _⟩
  refine ⟨B,?_,?_⟩
  · intro n
    have hm : B n∈F := hB.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hm with h | h
    · rw [h]
      exact isOpen_univ
    · exact isOpen_of_mem_countableBasis h
  · intro y V hV hy
    obtain ⟨U,hU,hyU,hUV⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hV
    have hm : U∈F := mem_insert_of_mem _ hU
    rw [hB] at hm
    obtain ⟨n,rfl⟩ := hm
    exact ⟨n,hyU,hUV⟩

theorem natural_sequential_closed {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [SecondCountableTopology Y] [DiscreteTopology Z] (B : Set C(Y,Z)) :
    (Natural (Concrete Y Z)).IsOpen Bᶜ ↔
      ∀ f : C(Y,Z), ∀ g : ℕ → C(Y,Z),
        (∀ n, g n ∈ B) → Tendsto g atTop (𝓝 f) → f∈B := by
  obtain ⟨base,ho,hb⟩ := second_countable_sequence_basis Y
  exact natural_closed_iff_compact_sequences base ho hb (nestedTests base)
    (nested_open base ho) (nested_mem base) (nested_antitone base)
    (fun y V hV hy => by
      obtain ⟨n,hyn,hn⟩ := hb y V hV hy
      exact ⟨n,(nested_inside base y n hyn).trans hn⟩) B

/-- Schröder (2009), main theorem: the sequentialization of the
compact-open topology on the Baire-to-discrete-natural function space is not regular.
The sequentialization is specified by its closed sets, independently of splitting. -/
def Schroeder2009 : Prop :=
  ∃ t : TopologicalSpace C(ℕ → ℕ,ℕ),
    (∀ B : Set C(ℕ → ℕ,ℕ), t.IsOpen Bᶜ ↔
      ∀ f : C(ℕ → ℕ,ℕ), ∀ g : ℕ → C(ℕ → ℕ,ℕ),
        (∀ n, g n∈B) → Tendsto g atTop (@nhds C(ℕ → ℕ,ℕ) ContinuousMap.compactOpen f) → f∈B) ∧
    ¬ @RegularSpace C(ℕ → ℕ,ℕ) t

theorem baire_splitting_nonregular (h : Schroeder2009) :
    ¬ @RegularSpace C(ℕ → ℕ,ℕ) (Natural (Concrete (ℕ → ℕ) ℕ)) := by
  obtain ⟨t,ht,hn⟩ := h
  have he : t = Natural (Concrete (ℕ → ℕ) ℕ) := by
    apply le_antisymm
    · intro U hU
      have hEq := (ht Uᶜ).trans (natural_sequential_closed (Y := ℕ → ℕ) (Z := ℕ) Uᶜ).symm
      rw [compl_compl] at hEq
      exact hEq.mpr hU
    · intro U hU
      have hEq := (ht Uᶜ).trans (natural_sequential_closed (Y := ℕ → ℕ) (Z := ℕ) Uᶜ).symm
      rw [compl_compl] at hEq
      exact hEq.mp hU
  rw [← he]
  exact hn

theorem P54_book (h : Schroeder2009) :
    ¬ (∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] [RegularSpace Z],
      @RegularSpace C(Y,Z) (Natural (Concrete Y Z))) := by
  intro hAll
  exact baire_splitting_nonregular h (hAll (ℕ → ℕ) ℕ)

theorem P55_book (h : Schroeder2009) :
    ¬ (∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] [T35Space Z],
      @T35Space C(Y,Z) (Natural (Concrete Y Z))) := by
  intro hAll
  letI : TopologicalSpace C(ℕ → ℕ,ℕ) := Natural (Concrete (ℕ → ℕ) ℕ)
  letI : T35Space C(ℕ → ℕ,ℕ) := hAll (ℕ → ℕ) ℕ
  exact baire_splitting_nonregular h (inferInstance : RegularSpace C(ℕ → ℕ,ℕ))

#print axioms second_countable_sequence_basis
#print axioms natural_sequential_closed
#print axioms baire_splitting_nonregular
#print axioms P54_book
#print axioms P55_book
end LeanCompletionP54
