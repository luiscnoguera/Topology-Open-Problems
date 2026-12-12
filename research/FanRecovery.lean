import Mathlib

namespace FanRecovery
open Set Filter Topology

abbrev Fan := Option (ℕ × ℕ)
def pt (i j : ℕ) : Fan := some (i,j)

instance : TopologicalSpace Fan where
  IsOpen U := (none : Fan) ∈ U → ∀ i : ℕ, ∃ N : ℕ, ∀ j ≥ N, pt i j ∈ U
  isOpen_univ := by
    intro _ i
    exact ⟨0,by simp⟩
  isOpen_inter U V hU hV := by
    intro h i
    obtain ⟨n,hn⟩ := hU h.1 i
    obtain ⟨m,hm⟩ := hV h.2 i
    exact ⟨max n m,fun j hj => ⟨hn j ((le_max_left _ _).trans hj),hm j ((le_max_right _ _).trans hj)⟩⟩
  isOpen_sUnion A hA := by
    intro h i
    obtain ⟨U,hU,hm⟩ := mem_sUnion.mp h
    obtain ⟨n,hn⟩ := hA U hU hm i
    exact ⟨n,fun j hj => mem_sUnion.mpr ⟨U,hU,hn j hj⟩⟩

theorem isolated (i j : ℕ) : IsOpen ({pt i j} : Set Fan) := by
  intro h
  cases h

theorem tail (U : Set Fan) (hU : IsOpen U) (hv : (none : Fan) ∈ U) (i : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, pt i j ∈ U := hU hv i

def transversal (I : Set ℕ) (g : ℕ → ℕ) : Set Fan := {x | ∃ i ∈ I, x = pt i (g i)}

theorem transversal_closed (I : Set ℕ) (g : ℕ → ℕ) : IsClosed (transversal I g) := by
  constructor
  intro _ i
  refine ⟨g i+1,?_⟩
  intro j hj
  rintro ⟨k,_,hk⟩
  have he : (i,j) = (k,g k) := Option.some.inj hk
  have hik : i = k := congrArg Prod.fst he
  subst k
  have he' : j = g i := congrArg Prod.snd he
  omega

def support (K : Set Fan) : Set ℕ := {i | ∃ j, pt i j ∈ K}

/-- A compactum cannot meet infinitely many arms, because the corresponding
partial transversal is closed and has a singleton open cover. -/
theorem compact_support (K : Set Fan) (hK : IsCompact K) : (support K).Finite := by
  classical
  let g (i : ℕ) := if h : i ∈ support K then Nat.find h else 0
  let D := transversal (support K) g
  have hDK : D ⊆ K := by
    rintro x ⟨i,hi,rfl⟩
    dsimp [g]
    rw [dif_pos hi]
    exact Nat.find_spec hi
  have hDc : IsCompact D := hK.of_isClosed_subset (transversal_closed _ _) hDK
  have hcov : D ⊆ ⋃ i : ℕ, ({pt i (g i)} : Set Fan) := by
    rintro x ⟨i,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,rfl⟩
  obtain ⟨F,hF⟩ := hDc.elim_finite_subcover (fun i : ℕ => ({pt i (g i)} : Set Fan))
    (fun i => isolated i (g i)) hcov
  refine (Finset.finite_toSet F).subset ?_
  intro i hi
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hF ⟨i,hi,rfl⟩)
  obtain ⟨hkF,he⟩ := mem_iUnion.mp hk
  have eq : (i,g i) = (k,g k) := Option.some.inj he
  have eq' : i = k := congrArg Prod.fst eq
  rw [eq']
  exact hkF

/-- Every proposed q-neighborhood sequence at the vertex admits a selection
having no cluster point, expressed by actual open neighborhoods of all x. -/
theorem no_q_sequence (U : ℕ → Set Fan) (hU : ∀ n, IsOpen (U n))
    (hv : ∀ n, (none : Fan) ∈ U n) :
    ∃ s : ℕ → Fan, (∀ n, s n ∈ U n) ∧
      ∀ x : Fan, ∃ V : Set Fan, IsOpen V ∧ x ∈ V ∧
        ∃ N : ℕ, ∀ n ≥ N, s n ∉ V := by
  classical
  choose g hg using fun n => tail (U n) (hU n) (hv n) n
  let s := fun n => pt n (g n)
  refine ⟨s,fun n => hg n (g n) le_rfl,?_⟩
  intro x
  cases x with
  | none =>
    refine ⟨(transversal univ g)ᶜ,(transversal_closed _ _).isOpen_compl,?_,0,?_⟩
    · rintro ⟨i,_,hi⟩
      cases hi
    · intro n _ hn
      exact hn ⟨n,mem_univ _,rfl⟩
  | some p =>
    rcases p with ⟨i,j⟩
    refine ⟨{pt i j},isolated i j,rfl,i+1,?_⟩
    intro n hn he
    have he' : (n,g n) = (i,j) := Option.some.inj he
    have eq : n = i := congrArg Prod.fst he'
    omega

/-- Countable outer neighborhood lists of compacta containing the vertex
cannot be cofinal. No unproved separation property is hidden in the result. -/
theorem no_countable_character (K : Set Fan) (hK : IsCompact K)
    (hv : (none : Fan) ∈ K) (U : ℕ → Set Fan)
    (hU : ∀ n, IsOpen (U n)) (hKU : ∀ n, K ⊆ U n) :
    ∃ V : Set Fan, IsOpen V ∧ K ⊆ V ∧ ∀ n, ¬ U n ⊆ V := by
  classical
  let F := (compact_support K hK).toFinset
  let M := F.sup id + 1
  have hout (n : ℕ) : M+n ∉ support K := by
    intro h
    have hm : M+n ∈ F := (Set.Finite.mem_toFinset _).mpr h
    have hl := Finset.le_sup (f := id) hm
    dsimp [M] at *
    omega
  choose g hg using fun n => tail (U n) (hU n) (hKU n hv) (M+n)
  let I : Set ℕ := range (fun n : ℕ => M+n)
  let f (i : ℕ) := g (i-M)
  let D := transversal I f
  refine ⟨Dᶜ,(transversal_closed _ _).isOpen_compl,?_,?_⟩
  · intro x hx
    rintro ⟨i,hi,he⟩
    obtain ⟨n,rfl⟩ := hi
    apply hout n
    exact ⟨f (M+n),he ▸ hx⟩
  · intro n hsub
    have hmem : pt (M+n) (f (M+n)) ∈ U n := by
      have he : f (M+n) = g n := by dsimp [f]; congr 1; omega
      rw [he]
      exact hg n (g n) le_rfl
    exact hsub hmem ⟨M+n,⟨n,rfl⟩,rfl⟩

#print axioms compact_support
#print axioms no_q_sequence
#print axioms no_countable_character
end FanRecovery
