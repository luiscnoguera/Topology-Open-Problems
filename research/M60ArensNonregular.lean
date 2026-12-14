import Mathlib

open Set Filter Topology

namespace M60Arens

inductive Pt where
  | inf
  | pt (n k : ℕ)
  deriving DecidableEq

open Pt

def cOpen (U : Set Pt) : Prop :=
  inf ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, ∀ k ≥ K, pt n k ∈ U

def contour : TopologicalSpace Pt where
  IsOpen := cOpen
  isOpen_univ := by
    intro _
    exact ⟨0, fun _ _ => ⟨0, fun _ _ => mem_univ _⟩⟩
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨N,hN⟩ := hU h.1
    obtain ⟨M,hM⟩ := hV h.2
    refine ⟨max N M, fun n hn => ?_⟩
    obtain ⟨K,hK⟩ := hN n (le_trans (le_max_left _ _) hn)
    obtain ⟨L,hL⟩ := hM n (le_trans (le_max_right _ _) hn)
    exact ⟨max K L, fun k hk => ⟨hK k (le_trans (le_max_left _ _) hk),
      hL k (le_trans (le_max_right _ _) hk)⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U,hU,hi⟩ := mem_sUnion.mp h
    obtain ⟨N,hN⟩ := hS U hU hi
    exact ⟨N,fun n hn => by
      obtain ⟨K,hK⟩ := hN n hn
      exact ⟨K,fun k hk => mem_sUnion.mpr ⟨U,hU,hK k hk⟩⟩⟩

theorem cOpen_univ : cOpen univ := contour.isOpen_univ
theorem cOpen_empty : cOpen ∅ := by intro h; exact False.elim h

def row (n : ℕ) : Set Pt := {p | ∃ k : ℕ, p = pt n k}
def cut (n : ℕ) (F : Finset ℕ) : Set Pt := {p | ∃ k ∈ F, p = pt n k}

theorem row_open (n : ℕ) : cOpen (row n) := by
  intro h
  obtain ⟨k,hk⟩ := h
  cases hk

theorem row_compl_open (n : ℕ) : cOpen (row n)ᶜ := by
  intro _
  refine ⟨n+1,fun m hm => ⟨0,fun k _ => ?_⟩⟩
  rintro ⟨l,hl⟩
  have he : m = n := (Pt.pt.inj hl).1
  omega

theorem cut_open (n : ℕ) (F : Finset ℕ) : cOpen (cut n F) := by
  intro h
  obtain ⟨k,_,hk⟩ := h
  cases hk

theorem cut_compl_open (n : ℕ) (F : Finset ℕ) : cOpen (cut n F)ᶜ := by
  intro _
  refine ⟨n+1,fun m hm => ⟨0,fun k _ => ?_⟩⟩
  rintro ⟨l,_,hl⟩
  have he : m = n := (Pt.pt.inj hl).1
  omega

structure Fam where
  carrier : Set (Set Pt)
  opens : ∀ U ∈ carrier, cOpen U
  up : ∀ {U V : Set Pt}, U ∈ carrier → U ⊆ V → cOpen V → V ∈ carrier
  compact : ∀ (u : ℕ → Set Pt), (∀ n, cOpen (u n)) → Monotone u →
    (⋃ n, u n) ∈ carrier → ∃ n, u n ∈ carrier

def allOpen : Fam where
  carrier := {U | cOpen U}
  opens := fun _ h => h
  up := fun _ _ h => h
  compact := fun _ hu _ _ => ⟨0,hu 0⟩

def meet (A B : Fam) : Fam where
  carrier := A.carrier ∩ B.carrier
  opens := fun U h => A.opens U h.1
  up := fun h hsub hV => ⟨A.up h.1 hsub hV,B.up h.2 hsub hV⟩
  compact := by
    intro u hu hm h
    obtain ⟨i,hi⟩ := A.compact u hu hm h.1
    obtain ⟨j,hj⟩ := B.compact u hu hm h.2
    exact ⟨max i j, A.up hi (hm (le_max_left _ _)) (hu _),
      B.up hj (hm (le_max_right _ _)) (hu _)⟩

theorem prefix_hits (u : ℕ → Set Pt) (hm : Monotone u)
    (h : ∀ n : ℕ, ∃ k, pt n k ∈ ⋃ i, u i) (N : ℕ) :
    ∃ j : ℕ, ∀ n < N, ∃ k, pt n k ∈ u j := by
  induction N with
  | zero => exact ⟨0,fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨k,hk⟩ := h N
    obtain ⟨j,hj⟩ := mem_iUnion.mp hk
    refine ⟨max i j,fun n hn => ?_⟩
    by_cases he : n = N
    · subst n
      exact ⟨k,hm (le_max_right _ _) hj⟩
    · obtain ⟨l,hl⟩ := hi n (by omega)
      exact ⟨l,hm (le_max_left _ _) hl⟩

def everyRow : Fam where
  carrier := {U | cOpen U ∧ inf ∈ U ∧ ∀ n : ℕ, ∃ k, pt n k ∈ U}
  opens := fun _ h => h.1
  up := fun h hsub hV => ⟨hV,hsub h.2.1,fun n => by
    obtain ⟨k,hk⟩ := h.2.2 n
    exact ⟨k,hsub hk⟩⟩
  compact := by
    intro u hu hm h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.2.1
    obtain ⟨N,hN⟩ := hu i hi
    obtain ⟨j,hj⟩ := prefix_hits u hm h.2.2 N
    refine ⟨max i j,hu _,hm (le_max_left _ _) hi,fun n => ?_⟩
    by_cases hn : n < N
    · obtain ⟨k,hk⟩ := hj n hn
      exact ⟨k,hm (le_max_right _ _) hk⟩
    · obtain ⟨K,hK⟩ := hN n (by omega)
      exact ⟨K,hm (le_max_left _ _) (hK K le_rfl)⟩

theorem everyRow_univ : (univ : Set Pt) ∈ everyRow.carrier :=
  ⟨cOpen_univ,mem_univ _,fun _ => ⟨0,mem_univ _⟩⟩

theorem finite_bound (F : Finset ℕ) : ∃ K : ℕ, ∀ k ∈ F, k < K := by
  refine ⟨F.sup id + 1,fun k hk => ?_⟩
  have h : k ≤ F.sup id := Finset.le_sup (f := id) hk
  omega

/-- For any compact family containing the full domain, some row allows
every finite deletion. -/
theorem free_row (B : Fam) (hB : (univ : Set Pt) ∈ B.carrier) :
    ∃ n : ℕ, ∀ F : Finset ℕ, (cut n F)ᶜ ∈ B.carrier := by
  classical
  by_contra h
  push_neg at h
  choose F hF using h
  let u : ℕ → Set Pt := fun N => {p | ∀ n ≥ N, ∀ k ∈ F n, p ≠ pt n k}
  have hu : ∀ N, cOpen (u N) := by
    intro N _
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨K,hK⟩ := finite_bound (F n)
    refine ⟨K,fun k hk m _ l hl he => ?_⟩
    obtain ⟨rfl,rfl⟩ := Pt.pt.inj he
    have := hK k hl
    omega
  have hm : Monotone u := by
    intro i j hij p hp n hn k hk
    exact hp n (le_trans hij hn) k hk
  have he : (⋃ N, u N) = univ := by
    ext p
    constructor
    · exact fun _ => mem_univ _
    · intro _
      cases p with
      | inf =>
        exact mem_iUnion.mpr ⟨0,fun _ _ _ _ h => by cases h⟩
      | pt n k =>
        refine mem_iUnion.mpr ⟨n+1,fun m hm' l _ he' => ?_⟩
        have he'' := (Pt.pt.inj he').1
        omega
  obtain ⟨N,hN⟩ := B.compact u hu hm (he.symm ▸ hB)
  apply hF N
  apply B.up hN _ (cut_compl_open _ _)
  intro p hp hc
  obtain ⟨k,hk,he'⟩ := hc
  exact hp N le_rfl k hk he'

def Code := {U : Set Pt // cOpen U ∧ cOpen Uᶜ}

def zero : Code := ⟨∅,cOpen_empty,by simpa using cOpen_univ⟩
def rowCode (n : ℕ) : Code := ⟨row n,row_open n,row_compl_open n⟩
def cutCode (n : ℕ) (F : Finset ℕ) : Code :=
  ⟨cut n F,cut_open n F,cut_compl_open n F⟩

def pos (B : Fam) : Set Code := {U | U.val ∈ B.carrier}
def neg (B : Fam) : Set Code := {U | U.valᶜ ∈ B.carrier}
def generators : Set (Set Code) := {S | ∃ B : Fam, S = pos B ∨ S = neg B}

instance : TopologicalSpace Code := TopologicalSpace.generateFrom generators

/-- Any open neighborhood of zero contains a negative-family subbasic one. -/
theorem zero_basis (S : Set Code) (hS : IsOpen S) (hz : zero ∈ S) :
    ∃ B : Fam, univ ∈ B.carrier ∧ neg B ⊆ S := by
  change TopologicalSpace.GenerateOpen generators S at hS
  induction hS with
  | basic S h =>
    obtain ⟨B,h|h⟩ := h
    · subst S
      refine ⟨allOpen,cOpen_univ,fun U _ => ?_⟩
      exact B.up hz (empty_subset _) U.property.1
    · subst S
      exact ⟨B,by simpa [zero,neg] using hz,Subset.rfl⟩
  | univ => exact ⟨allOpen,cOpen_univ,subset_univ _⟩
  | inter S T _ _ ihS ihT =>
    obtain ⟨A,hA,hAS⟩ := ihS hz.1
    obtain ⟨B,hB,hBT⟩ := ihT hz.2
    exact ⟨meet A B,⟨hA,hB⟩,fun U h => ⟨hAS h.1,hBT h.2⟩⟩
  | sUnion SS _ ih =>
    obtain ⟨T,hT,hzT⟩ := mem_sUnion.mp hz
    obtain ⟨B,hB,hBT⟩ := ih T hT hzT
    exact ⟨B,hB,fun U h => mem_sUnion.mpr ⟨T,hT,hBT h⟩⟩

theorem cut_mono (n : ℕ) {F E : Finset ℕ} (h : F ⊆ E) :
    cut n F ⊆ cut n E := by
  rintro p ⟨k,hk,rfl⟩
  exact ⟨k,h hk,rfl⟩

theorem cut_subset_row (n : ℕ) (F : Finset ℕ) : cut n F ⊆ row n := by
  rintro p ⟨k,_,rfl⟩
  exact ⟨k,rfl⟩

theorem cut_exhausts (n : ℕ) : (⋃ m : ℕ, cut n (Finset.range m)) = row n := by
  ext p
  constructor
  · intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    exact cut_subset_row _ _ hm
  · rintro ⟨k,rfl⟩
    exact mem_iUnion.mpr ⟨k+1,k,Finset.mem_range.mpr (by omega),rfl⟩

/-- The finite cuts in one fixed row approximate the full-row indicator. -/
theorem row_approx (n : ℕ) (S : Set Code) (hS : IsOpen S) (hr : rowCode n ∈ S) :
    ∃ F : Finset ℕ, ∀ E : Finset ℕ, F ⊆ E → cutCode n E ∈ S := by
  classical
  change TopologicalSpace.GenerateOpen generators S at hS
  induction hS with
  | basic S h =>
    obtain ⟨B,h|h⟩ := h
    · subst S
      have hu : (⋃ m : ℕ, cut n (Finset.range m)) ∈ B.carrier := by
        rw [cut_exhausts]
        exact hr
      obtain ⟨m,hm⟩ := B.compact (fun m => cut n (Finset.range m))
        (fun m => cut_open n _) (fun i j hij => cut_mono n (Finset.range_mono hij)) hu
      exact ⟨Finset.range m,fun E hE => B.up hm (cut_mono n hE) (cut_open n E)⟩
    · subst S
      exact ⟨∅,fun E _ => B.up hr (compl_subset_compl.mpr (cut_subset_row n E))
        (cut_compl_open n E)⟩
  | univ => exact ⟨∅,fun _ _ => mem_univ _⟩
  | inter S T _ _ ihS ihT =>
    obtain ⟨F,hF⟩ := ihS hr.1
    obtain ⟨E,hE⟩ := ihT hr.2
    exact ⟨F ∪ E,fun K hK => ⟨hF K (Finset.Subset.trans Finset.subset_union_left hK),
      hE K (Finset.Subset.trans Finset.subset_union_right hK)⟩⟩
  | sUnion SS _ ih =>
    obtain ⟨T,hT,hrT⟩ := mem_sUnion.mp hr
    obtain ⟨F,hF⟩ := ih T hT hrT
    exact ⟨F,fun E hE => mem_sUnion.mpr ⟨T,hT,hF E hE⟩⟩

theorem row_outside (n : ℕ) : rowCode n ∉ neg everyRow := by
  intro h
  obtain ⟨k,hk⟩ := h.2.2 n
  exact hk ⟨k,rfl⟩

theorem zero_inside : zero ∈ neg everyRow := by
  simpa [zero,neg] using everyRow_univ

theorem target_open : IsOpen (neg everyRow) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨everyRow,Or.inr rfl⟩

/-- Every open neighborhood of zero has a point in its closure outside
the fixed open target. This is stronger than failure of regularity. -/
theorem closure_obstruction (S : Set Code) (hS : IsOpen S) (hz : zero ∈ S) :
    ∃ n : ℕ, rowCode n ∈ closure S ∧ rowCode n ∉ neg everyRow := by
  obtain ⟨B,hB,hsub⟩ := zero_basis S hS hz
  obtain ⟨n,hn⟩ := free_row B hB
  refine ⟨n,?_,row_outside n⟩
  by_contra h
  have ho : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨F,hF⟩ := row_approx n _ ho h
  have hcut : cutCode n F ∈ S := hsub (hn F)
  exact hF F (fun _ hx => hx) (subset_closure hcut)

theorem nonregular : ¬ RegularSpace Code := by
  intro h
  letI : RegularSpace Code := h
  obtain ⟨T,hT,hTc,hsub⟩ := exists_mem_nhds_isClosed_subset (target_open.mem_nhds zero_inside)
  obtain ⟨S,hST,hSo,hz⟩ := mem_nhds_iff.mp hT
  obtain ⟨n,hn,hout⟩ := closure_obstruction S hSo hz
  exact hout (hsub ((closure_minimal hST hTc) hn))

end M60Arens

#print axioms M60Arens.free_row
#print axioms M60Arens.everyRow
#print axioms M60Arens.zero_basis
#print axioms M60Arens.row_approx
#print axioms M60Arens.closure_obstruction
#print axioms M60Arens.nonregular
