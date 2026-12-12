import Mathlib

namespace P42CompactSeam

open Set Filter Topology
universe u
variable {X : Type u}

def Step (U : Set (Set X)) (a b : X) : Prop :=
  ∃ C ∈ U, a ∈ C ∧ b ∈ C

inductive Walk (U : Set (Set X)) : ℕ → X → X → Prop
  | nil (x) : Walk U 0 x x
  | snoc {n a b c} : Walk U n a b → Step U b c → Walk U (n+1) a c

theorem walk_append {U : Set (Set X)} {m n : ℕ} {a b c : X}
    (h : Walk U m a b) (k : Walk U n b c) : Walk U (m+n) a c := by
  induction k with
  | nil => simpa using h
  | snoc _ hs ih => exact Walk.snoc (ih h) hs

theorem walk_reverse {U : Set (Set X)} {n : ℕ} {a b : X}
    (h : Walk U n a b) : Walk U n b a := by
  induction h with
  | nil x => exact Walk.nil x
  | @snoc n a b c _ hs ih =>
    obtain ⟨C,hC,hb,hc⟩ := hs
    have hcb : Walk U 1 c b := Walk.snoc (Walk.nil c) ⟨C,hC,hc,hb⟩
    simpa [Nat.add_comm] using walk_append hcb ih

theorem walk_guard {U : Set (Set X)} (G : ℕ → Set X)
    {n j L : ℕ} {a b : X} (h : Walk U n a b) (ha : a ∈ G j) (hj : j+n ≤ L)
    (hguard : ∀ i < L, ∀ C ∈ U, (C ∩ G i).Nonempty → C ⊆ G (i+1)) :
    b ∈ G (j+n) := by
  induction h with
  | nil => simpa using ha
  | @snoc n a b c _ hs ih =>
    have hb := ih ha (by omega)
    obtain ⟨C,hC,hbC,hcC⟩ := hs
    have hlt : j+n < L := by omega
    exact hguard (j+n) hlt C hC ⟨b,hbC,hb⟩ hcC

def Iter {X : Type*} (U : Set (Set X)) : ℕ → Set X → Set X
  | 0, A => A
  | n+1, A => { x | ∃ C ∈ U, x ∈ C ∧ (C ∩ Iter U n A).Nonempty }

theorem iter_iff_walk {U : Set (Set X)} {n : ℕ} {A : Set X} {b : X} :
    b ∈ Iter U n A ↔ ∃ a ∈ A, Walk U n a b := by
  induction n generalizing b with
  | zero =>
    constructor
    · intro h; exact ⟨b,h,Walk.nil b⟩
    · rintro ⟨a,ha,h⟩; cases h; exact ha
  | succ n ih =>
    constructor
    · rintro ⟨C,hC,hb,c,hc,hcn⟩
      obtain ⟨a,ha,hw⟩ := ih.mp hcn
      exact ⟨a,ha,Walk.snoc hw ⟨C,hC,hc,hb⟩⟩
    · rintro ⟨a,ha,h⟩
      cases h with
      | snoc hw hh =>
        obtain ⟨C,hC,hx,hy⟩ := hh
        exact ⟨C,hC,hy,_,hx,ih.mpr ⟨a,ha,hw⟩⟩

/-- A point-star meeting the first collar cannot extend past collar 2m. -/
theorem point_star_fenced {U : Set (Set X)} (G : ℕ → Set X)
    {m : ℕ} {a : X}
    (hguard : ∀ i < 2*m, ∀ C ∈ U, (C ∩ G i).Nonempty → C ⊆ G (i+1))
    (hhit : (Iter U m {a} ∩ G 0).Nonempty) :
    Iter U m {a} ⊆ G (2*m) := by
  rintro b hb
  obtain ⟨x,hx,hxG⟩ := hhit
  obtain ⟨s,hs,hax⟩ := iter_iff_walk.mp hx
  obtain ⟨t,ht,hab⟩ := iter_iff_walk.mp hb
  have hs' : s = a := mem_singleton_iff.mp hs
  have ht' : t = a := mem_singleton_iff.mp ht
  subst s
  subst t
  have hwalk := walk_append (walk_reverse hax) hab
  have hh : 0+(m+m) ≤ 2*m := by omega
  have hw := walk_guard G hwalk hxG hh hguard
  simpa [Nat.two_mul] using hw

/-- A member-centred star needs one more collar than a point-star. -/
theorem member_star_fenced {U : Set (Set X)} (G : ℕ → Set X)
    {m : ℕ} {A : Set X} (hA : A ∈ U)
    (hguard : ∀ i < 2*m+1, ∀ C ∈ U, (C ∩ G i).Nonempty → C ⊆ G (i+1))
    (hhit : (Iter U m A ∩ G 0).Nonempty) :
    Iter U m A ⊆ G (2*m+1) := by
  rintro b hb
  obtain ⟨x,hx,hxG⟩ := hhit
  obtain ⟨s,hs,hax⟩ := iter_iff_walk.mp hx
  obtain ⟨t,ht,hab⟩ := iter_iff_walk.mp hb
  have hst : Walk U 1 s t := Walk.snoc (Walk.nil s) ⟨A,hA,hs,ht⟩
  have hwalk := walk_append (walk_append (walk_reverse hax) hst) hab
  have hm : 0 + (m+1+m) = 2*m+1 := by omega
  rw [← hm]
  exact walk_guard G hwalk hxG hm.le hguard

-- The compact collar query first needed its neighborhood premise supplied.
theorem compact_seam_collar [TopologicalSpace X] [RegularSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U :=
  IsCompact.exists_isOpen_closure_subset hK (hU.mem_nhdsSet.mpr hKU)

-- Exact replay of the successful two-rule search.
theorem normal_locally_finite_shrink {I : Type*} [TopologicalSpace X] [NormalSpace X]
    {U : I → Set X} (ho : ∀ i, IsOpen (U i)) (hlf : LocallyFinite U) (hc : ⋃ i, U i = univ) :
    ∃ V : I → Set X, iUnion V = univ ∧ (∀ i, IsOpen (V i)) ∧ ∀ i, closure (V i) ⊆ U i :=
  exists_iUnion_eq_closure_subset ho (fun x => LocallyFinite.point_finite hlf x) hc

#print axioms compact_seam_collar
#print axioms normal_locally_finite_shrink
#print axioms walk_guard
#print axioms iter_iff_walk
#print axioms point_star_fenced
#print axioms member_star_fenced
end P42CompactSeam
