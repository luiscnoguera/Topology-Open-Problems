import Mathlib

namespace FastScanP42
open Set Filter Topology
universe u v
variable {X : Type u} [TopologicalSpace X]

def star (U : Set (Set X)) (A : Set X) : Set X :=
  {x | ∃ O ∈ U, x ∈ O ∧ (O ∩ A).Nonempty}

def iterStar (U : Set (Set X)) : ℕ → Set X → Set X
  | 0, A => A
  | n+1, A => star U (iterStar U n A)

omit [TopologicalSpace X] in
theorem iterStar_sUnion (U : Set (Set X)) (n : ℕ) (A : Set (Set X)) (x : X) :
    x ∈ iterStar U n (⋃₀ A) ↔ ∃ B ∈ A, x ∈ iterStar U n B := by
  induction n generalizing x with
  | zero => exact mem_sUnion
  | succ n ih =>
    constructor
    · rintro ⟨O,hO,hx,z,hz,hza⟩
      obtain ⟨B,hB,hzB⟩ := (ih z).mp hza
      exact ⟨B,hB,O,hO,hx,z,hz,hzB⟩
    · rintro ⟨B,hB,O,hO,hx,z,hz,hzB⟩
      exact ⟨O,hO,hx,z,hz,(ih z).mpr ⟨B,hB,hzB⟩⟩

theorem iterStar_open (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O)
    (n : ℕ) (A : Set X) : IsOpen (iterStar U (n+1) A) := by
  have he : iterStar U (n+1) A =
      ⋃₀ {O | O ∈ U ∧ (O ∩ iterStar U n A).Nonempty} := by
    ext x
    constructor
    · rintro ⟨O,hO,hx,hi⟩
      exact mem_sUnion.mpr ⟨O,⟨hO,hi⟩,hx⟩
    · intro hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
      exact ⟨O,hO.1,hxO,hO.2⟩
  rw [he]
  exact isOpen_sUnion fun O hO => ho O hO.1

omit [TopologicalSpace X] in
theorem iterStar_shift (U : Set (Set X)) (n : ℕ) (A : Set X) :
    iterStar U (n+1) A = iterStar U n (iterStar U 1 A) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (star U) ih

omit [TopologicalSpace X] in
theorem split_point_any (U : Set (Set X)) (n : ℕ) (x y : X) :
    y ∈ iterStar U (n+1) {x} ↔
      ∃ O ∈ U, x ∈ O ∧ y ∈ iterStar U n O := by
  let T : Set (Set X) := {O | O ∈ U ∧ x ∈ O}
  have hs : iterStar U 1 {x} = ⋃₀ T := by
    ext z
    constructor
    · rintro ⟨O,hO,hz,w,hw,hwx⟩
      have he : w = x := hwx
      exact mem_sUnion.mpr ⟨O,⟨hO,he ▸ hw⟩,hz⟩
    · intro hz
      obtain ⟨O,hO,hzO⟩ := mem_sUnion.mp hz
      exact ⟨O,hO.1,hzO,x,hO.2,rfl⟩
  rw [iterStar_shift, hs, iterStar_sUnion]
  constructor
  · rintro ⟨O,hO,hy⟩
    exact ⟨O,hO.1,hO.2,hy⟩
  · rintro ⟨O,hO,hx,hy⟩
    exact ⟨O,⟨hO,hx⟩,hy⟩

def SplitIndex {I : Type v} (U : Set (Set X)) (p : I → X) :=
  Σ i : I, {O : Set X // O ∈ U ∧ p i ∈ O}

/-- At any integer level at least two, finite center incidence is sufficient for half-step recovery.
The output retains openness, all point coverage, and local finiteness;
it is not merely a set-theoretic union identity. -/
theorem point_finite_any_half_step {I : Type v}
    (n : ℕ)
    (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O)
    (V : I → Set X) (hVo : ∀ i, IsOpen (V i))
    (hLF : LocallyFinite V) (hcov : ∀ x : X, ∃ i, x ∈ V i)
    (p : I → X) (hsub : ∀ i, V i ⊆ iterStar U (n+2) {p i})
    (hpf : ∀ i, {O : Set X | O ∈ U ∧ p i ∈ O}.Finite) :
    ∃ S : SplitIndex U p → Set X, (∀ j, IsOpen (S j)) ∧
      LocallyFinite S ∧ (∀ x : X, ∃ j, x ∈ S j) ∧
      ∀ j, S j ⊆ iterStar U (n+1) j.2.val := by
  classical
  let S (j : SplitIndex U p) : Set X := V j.1 ∩ iterStar U (n+1) j.2.val
  refine ⟨S,fun j => (hVo j.1).inter (iterStar_open U ho n j.2.val),?_,?_,
    fun _ => inter_subset_right⟩
  · intro x
    obtain ⟨N,hN,hfin⟩ := hLF x
    let J (i : I) : Set (SplitIndex U p) :=
      range (fun O : {O : Set X // O ∈ U ∧ p i ∈ O} => (⟨i,O⟩ : SplitIndex U p))
    have hJ (i : I) : (J i).Finite := by
      haveI : Finite {O : Set X // O ∈ U ∧ p i ∈ O} := hpf i
      exact finite_range _
    refine ⟨N,hN,(hfin.biUnion (fun i _ => hJ i)).subset ?_⟩
    rintro ⟨i,O⟩ ⟨z,hzS,hzN⟩
    exact mem_iUnion₂.mpr ⟨i,⟨z,hzS.1,hzN⟩,⟨O,rfl⟩⟩
  · intro x
    obtain ⟨i,hi⟩ := hcov x
    obtain ⟨O,hO,hp,hx⟩ := (split_point_any U (n+1) (p i) x).mp (hsub i hi)
    exact ⟨⟨i,⟨O,hO,hp⟩⟩,hi,hx⟩


omit [TopologicalSpace X] in
theorem iterStar_refines {W U : Set (Set X)}
    (hr : ∀ O ∈ W, ∃ B ∈ U, O ⊆ B) (n : ℕ) {A B : Set X}
    (hAB : A ⊆ B) : iterStar W n A ⊆ iterStar U n B := by
  induction n with
  | zero => exact hAB
  | succ n ih =>
    rintro x ⟨O, hO, hx, y, hy, hya⟩
    obtain ⟨C, hc, hsub⟩ := hr O hO
    exact ⟨C, hc, hsub hx, y, hsub hy, ih hya⟩

/-- For any integer m = n+2, a metacompact refinement lets us descend
from m point-stars to m-1 cover-member stars, i.e. (m-1/2)-sr. -/
theorem metacompact_half_step (n : ℕ) (U : Set (Set X))
    (hrefine : ∃ W : Set (Set X), (∀ O ∈ W, IsOpen O) ∧
      (∀ x : X, ∃ O ∈ W, x ∈ O) ∧
      (∀ x : X, {O : Set X | O ∈ W ∧ x ∈ O}.Finite) ∧
      ∀ O ∈ W, ∃ B ∈ U, O ⊆ B)
    (hpoint : ∀ W : Set (Set X), (∀ O ∈ W, IsOpen O) →
      (∀ x : X, ∃ O ∈ W, x ∈ O) →
      ∃ (ι : Type u) (V : ι → Set X) (p : ι → X),
        (∀ i, IsOpen (V i)) ∧ LocallyFinite V ∧
        (∀ x : X, ∃ i, x ∈ V i) ∧ ∀ i, V i ⊆ iterStar W (n+2) {p i}) :
    ∃ (ι : Type u) (V : ι → Set X),
      (∀ i, IsOpen (V i)) ∧ LocallyFinite V ∧
       (∀ x : X, ∃ i, x ∈ V i) ∧ ∀ i, ∃ B ∈ U, V i ⊆ iterStar U (n+1) B := by
  obtain ⟨W, hWo, hWc, hWf, hWr⟩ := hrefine
  obtain ⟨ι, V, p, ho, hf, hc, hs⟩ := hpoint W hWo hWc
  obtain ⟨S, hSo, hSf, hSc, hSs⟩ :=
    point_finite_any_half_step n W hWo V ho hf hc p hs (fun i => hWf (p i))
  refine ⟨SplitIndex W p, S, hSo, hSf, hSc, ?_⟩
  intro j
  obtain ⟨B, hB, hsub⟩ := hWr j.2.val j.2.property.1
  exact ⟨B, hB, (hSs j).trans (iterStar_refines hWr (n+1) hsub)⟩

#print axioms iterStar_shift
#print axioms split_point_any
#print axioms point_finite_any_half_step
#print axioms metacompact_half_step

end FastScanP42
