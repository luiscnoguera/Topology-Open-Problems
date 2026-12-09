import Mathlib

/-! P1004: extracted rank, metric product certificate, and ordinal descent.
This is not yet the full theorem: the Radul derivative/tree identification,
greedy word automaton, and uniform countable corollary remain separate tasks. -/
namespace P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Rank
variable {A B : Type u} {R : A → A → Prop} {S : B → B → Prop}

noncomputable def rank (h : WellFounded R) (a : A) : Ordinal.{u} :=
  (h.apply a).rank

theorem rank_strict (h : WellFounded R) {a b : A} (e : R a b) :
    rank h a < rank h b := by
  exact Acc.rank_lt_of_rel (h.apply b) e

theorem wf_of_label (p : A → Ordinal.{u})
    (hp : ∀ a b, R a b → p a < p b) : WellFounded R :=
  (InvImage.wf p wellFounded_lt).mono hp

theorem rank_le_label (h : WellFounded R) (p : A → Ordinal.{u})
    (hp : ∀ a b, R a b → p a < p b) (a : A) : rank h a ≤ p a := by
  induction a using h.induction with
  | h a ih =>
    change (h.apply a).rank ≤ p a
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    intro b
    exact succ_le_of_lt ((ih b.val b.property).trans_lt (hp b.val a b.property))

theorem rank_map_le (hR : WellFounded R) (hS : WellFounded S)
    (f : A → B) (hf : ∀ a b, R a b → S (f a) (f b)) (a : A) :
    rank hR a ≤ rank hS (f a) :=
  rank_le_label hR (fun x => rank hS (f x))
    (fun x y e => rank_strict hS (hf x y e)) a

theorem rank_equivalence (hR : WellFounded R) (hS : WellFounded S)
    (f : A → B) (g : B → A) (a : A) (b : B)
    (hf : ∀ x y, R x y → S (f x) (f y))
    (hg : ∀ x y, S x y → R (g x) (g y))
    (hfa : f a = b) (hgb : g b = a) :
    rank hR a = rank hS b := by
  apply le_antisymm
  · simpa only [hfa] using rank_map_le hR hS f hf a
  · simpa only [hgb] using rank_map_le hS hR g hg b

end Rank

section Metric
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Uniform diameter and pointwise weak separation. Empty families allowed. -/
def BoundedFamily (F : Set (Set X)) : Prop :=
  ∃ D : ℝ, ∀ U ∈ F, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D

def SeparatedFamily (r : ℝ) (F : Set (Set X)) : Prop :=
  ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
    ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y

def rectangles (F : Set (Set X)) (G : Set (Set Y)) : Set (Set (X × Y)) :=
  { W | ∃ U ∈ F, ∃ V ∈ G, W = U ×ˢ V }

theorem rectangles_bounded {F : Set (Set X)} {G : Set (Set Y)}
    (hF : BoundedFamily F) (hG : BoundedFamily G) :
    BoundedFamily (rectangles F G) := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨E, hE⟩ := hG
  refine ⟨max D E, ?_⟩
  intro W hW x hx y hy
  obtain ⟨U, hU, V, hV, rfl⟩ := hW
  change x.1 ∈ U ∧ x.2 ∈ V at hx
  change y.1 ∈ U ∧ y.2 ∈ V at hy
  rw [Prod.dist_eq]
  exact max_le_max (hD U hU x.1 hx.1 y.1 hy.1)
    (hE V hV x.2 hx.2 y.2 hy.2)

theorem rectangles_separated {F : Set (Set X)} {G : Set (Set Y)}
    {r e : ℝ} (hre : r ≤ e)
    (hF : SeparatedFamily e F) (hG : SeparatedFamily r G) :
    SeparatedFamily r (rectangles F G) := by
  classical
  intro W hW W' hW' hne x hx y hy
  obtain ⟨U, hU, V, hV, rfl⟩ := hW
  obtain ⟨U', hU', V', hV', rfl⟩ := hW'
  change x.1 ∈ U ∧ x.2 ∈ V at hx
  change y.1 ∈ U' ∧ y.2 ∈ V' at hy
  rw [Prod.dist_eq]
  by_cases h : U = U'
  · have hv : V ≠ V' := by
      intro hv
      exact hne (by rw [h, hv])
    exact (hG V hV V' hV' hv x.2 hx.2 y.2 hy.2).trans (le_max_right _ _)
  · exact (hre.trans (hF U hU U' hU' h x.1 hx.1 y.1 hy.1)).trans
      (le_max_left _ _)

/-- A block certificate: outer cover indexed by endpoints; inner covers
indexed by the scales of each block. For finite index types this is the
metric covering witness in P1004. -/
theorem product_cover {I : Type u} {J : I → Type u}
    (e : I → ℝ) (r : ∀ i, J i → ℝ)
    (F : I → Set (Set X)) (G : ∀ i, J i → Set (Set Y))
    (hscale : ∀ i j, r i j ≤ e i)
    (hFb : ∀ i, BoundedFamily (F i))
    (hGb : ∀ i j, BoundedFamily (G i j))
    (hFs : ∀ i, SeparatedFamily (e i) (F i))
    (hGs : ∀ i j, SeparatedFamily (r i j) (G i j))
    (hFc : ∀ x : X, ∃ i U, U ∈ F i ∧ x ∈ U)
    (hGc : ∀ i (y : Y), ∃ j V, V ∈ G i j ∧ y ∈ V) :
    ∃ P : ∀ i, J i → Set (Set (X × Y)),
      (∀ i j, BoundedFamily (P i j)) ∧
      (∀ i j, SeparatedFamily (r i j) (P i j)) ∧
      (∀ z : X × Y, ∃ i j W, W ∈ P i j ∧ z ∈ W) := by
  refine ⟨fun i j => rectangles (F i) (G i j), ?_, ?_, ?_⟩
  · intro i j
    exact rectangles_bounded (hFb i) (hGb i j)
  · intro i j
    exact rectangles_separated (hscale i j) (hFs i) (hGs i j)
  · intro z
    obtain ⟨i, U, hU, hx⟩ := hFc z.1
    obtain ⟨j, V, hV, hy⟩ := hGc i z.2
    exact ⟨i, j, U ×ˢ V, ⟨U, hU, V, hV, rfl⟩, ⟨hx, hy⟩⟩

end Metric

section OrdinalDescent

noncomputable def potential (b x y : Ordinal.{u}) : Ordinal.{u} :=
  (b + 1) * x + y

theorem interior_descent (b x y y' : Ordinal.{u}) (h : y' < y) :
    potential b x y' < potential b x y := by
  exact add_lt_add_left h _

theorem reset_descent (b x x' y : Ordinal.{u}) (h : x' < x) :
    potential b x' b < potential b x y := by
  unfold potential
  have hs : x' + 1 ≤ x := by
    simpa only [Ordinal.succ_eq_add_one] using (succ_le_of_lt h)
  have hb : b < b + 1 := by
    simpa only [Ordinal.succ_eq_add_one] using (Order.lt_succ b)
  calc
    (b + 1) * x' + b < (b + 1) * x' + (b + 1) := add_lt_add_left hb _
    _ = (b + 1) * (x' + 1) := by rw [mul_add, mul_one]
    _ ≤ (b + 1) * x := mul_le_mul_left' hs _
    _ ≤ (b + 1) * x + y := Ordinal.le_add_right _ _

/-- The two greedy scheduler transitions, abstracted away from words. -/
def Step (b : Ordinal.{u}) (new old : Ordinal.{u} × Ordinal.{u}) : Prop :=
  (new.1 = old.1 ∧ new.2 < old.2) ∨
  (new.1 < old.1 ∧ new.2 = b)

theorem ordinal_descent (b : Ordinal.{u}) {new old : Ordinal.{u} × Ordinal.{u}}
    (h : Step b new old) :
    potential b new.1 new.2 < potential b old.1 old.2 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx]
    exact interior_descent b old.1 old.2 new.2 hy
  · rw [hy]
    exact reset_descent b old.1 new.1 old.2 hx

/-- Quantitative tree bound, conditional only on the scheduler simulation. -/
theorem scheduler_bound {A : Type u} (R : A → A → Prop)
    (b : Ordinal.{u}) (state : A → Ordinal.{u} × Ordinal.{u})
    (h : ∀ a c, R a c → Step b (state a) (state c)) (root : A) :
    ∃ hw : WellFounded R,
      rank hw root ≤ potential b (state root).1 (state root).2 := by
  let p := fun a => potential b (state a).1 (state a).2
  have hp : ∀ a c, R a c → p a < p c :=
    fun a c e => ordinal_descent b (h a c e)
  exact ⟨wf_of_label p hp, rank_le_label (wf_of_label p hp) p hp root⟩

end OrdinalDescent

#print axioms rank_equivalence
#print axioms product_cover
#print axioms ordinal_descent
#print axioms scheduler_bound
end P1004
