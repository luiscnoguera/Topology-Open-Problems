import Mathlib

/-! P1004: quantitative product theorem for transfinite asymptotic dimension.
The finite-scale obstruction recursion, metric block certificate,
ordinal scheduler and countable uniform bound are formalized below. -/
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
    exact Order.succ_le_of_lt ((ih b.val b.property).trans_lt (hp b.val a b.property))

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
    change Order.succ x' ≤ x
    exact Order.succ_le_of_lt h
  have hb : b < b + 1 := by
    change b < Order.succ b
    exact Order.lt_succ b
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


namespace P1004
section Concrete
variable (X : Type*) [MetricSpace X]

/-- Feasibility at a finite set of natural scales. Each family is bounded
uniformly in diameter, and separated at its assigned scale. -/
def Good (s : Finset ℕ) : Prop :=
  ∃ F : ℕ → Set (Set X),
    (∀ r ∈ s, BoundedFamily (F r)) ∧
    (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
    (∀ x : X, ∃ r ∈ s, ∃ U ∈ F r, x ∈ U)

theorem good_mono {s t : Finset ℕ} (h : s ⊆ t) (hg : Good X s) :
    Good X t := by
  classical
  obtain ⟨F, hb, hs, hc⟩ := hg
  refine ⟨fun r => if r ∈ s then F r else ∅, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hmem : r ∈ s
    · simpa only [if_pos hmem] using hb r hmem
    · simp only [if_neg hmem]
      exact ⟨0, fun U hU => (Set.not_mem_empty U hU).elim⟩
  · intro r hr
    by_cases hmem : r ∈ s
    · simpa only [if_pos hmem] using hs r hmem
    · simp only [if_neg hmem]
      exact fun U hU => (Set.not_mem_empty U hU).elim
  · intro x
    obtain ⟨r, hr, U, hU, hx⟩ := hc x
    exact ⟨r, h hr, U, by simpa only [if_pos hr] using hU, hx⟩

/-- Raising every scale cannot turn an obstruction into a good set. -/
theorem good_pullback (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ s, r ≤ f r) (hg : Good X (s.image f)) : Good X s := by
  obtain ⟨F, hb, hs, hc⟩ := hg
  refine ⟨fun r => F (f r), ?_, ?_, ?_⟩
  · intro r hr
    exact hb (f r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  · intro r hr U hU V hV hne x hx y hy
    have hle : (r : ℝ) ≤ (f r : ℝ) := by exact_mod_cast hf r hr
    exact hle.trans (hs (f r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      U hU V hV hne x hx y hy)
  · intro x
    obtain ⟨q, hq, U, hU, hx⟩ := hc x
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨r, hr, U, hU, hx⟩

/-- Radul's singleton derivative edges. Nodes are finite sets of scales;
the empty root is included even for the empty metric space. -/
def Edge (t s : Finset ℕ) : Prop :=
  ∃ r : ℕ, r ∉ s ∧ t = insert r s ∧ ¬ Good X t

/-- Same tree, restricted to successive new maxima. -/
def MaxEdge (t s : Finset ℕ) : Prop :=
  ∃ r : ℕ, (∀ q ∈ s, q < r) ∧ t = insert r s ∧ ¬ Good X t

theorem maxEdge_edge {t s : Finset ℕ} (h : MaxEdge X t s) : Edge X t s := by
  obtain ⟨r, hr, he, hb⟩ := h
  exact ⟨r, fun hmem => (lt_irrefl r) (hr r hmem), he, hb⟩

/-- Residual obstruction family in the original finite-set definition. -/
def Residual (s t : Finset ℕ) : Prop :=
  t.Nonempty ∧ Disjoint s t ∧ ¬ Good X (s ∪ t)

theorem residual_nonempty_iff_child (s : Finset ℕ) :
    (∃ t, Residual X s t) ↔ ∃ t, Edge X t s := by
  constructor
  · rintro ⟨t, ⟨r, hr⟩, hd, hb⟩
    have hn : r ∉ s := fun hs => (Finset.disjoint_left.mp hd) hs hr
    refine ⟨insert r s, r, hn, rfl, ?_⟩
    intro hg
    apply hb
    apply good_mono X _ hg
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_union_right s hr
    · exact Finset.mem_union_left t hq
  · rintro ⟨t, r, hr, rfl, hb⟩
    refine ⟨{r}, by simp, ?_, ?_⟩
    · simpa using hr
    · have heq : s ∪ {r} = insert r s := by
        ext x
        simp [or_comm]
      rw [heq]
      exact hb

end Concrete

section BlockCertificate
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Completed blocks may use only a subset of the requested scales.
Any unused scales receive empty families. -/
theorem finite_block_product (s e : Finset ℕ) (B : ℕ → Finset ℕ)
    (he : Good X e) (hg : ∀ k ∈ e, Good Y (B k))
    (hsub : ∀ k ∈ e, B k ⊆ s)
    (hmax : ∀ k ∈ e, ∀ r ∈ B k, r ≤ k)
    (hdis : ∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)) :
    Good (X × Y) s := by
  classical
  obtain ⟨F, hFb, hFs, hFc⟩ := he
  have hG : ∀ k : ℕ, ∃ G : ℕ → Set (Set Y),
      k ∈ e →
      (∀ r ∈ B k, BoundedFamily (G r)) ∧
      (∀ r ∈ B k, SeparatedFamily (r : ℝ) (G r)) ∧
      (∀ y : Y, ∃ r ∈ B k, ∃ V ∈ G r, y ∈ V) := by
    intro k
    by_cases hk : k ∈ e
    · obtain ⟨G, hb, hs, hc⟩ := hg k hk
      exact ⟨G, fun _ => ⟨hb, hs, hc⟩⟩
    · exact ⟨fun _ => ∅, fun h => (hk h).elim⟩
  choose G hG using hG
  let P : ℕ → Set (Set (X × Y)) := fun r =>
    if h : ∃ k ∈ e, r ∈ B k then rectangles (F (Classical.choose h)) (G (Classical.choose h) r)
    else ∅
  have hP (k : ℕ) (hk : k ∈ e) (r : ℕ) (hr : r ∈ B k) :
      P r = rectangles (F k) (G k r) := by
    have hex : ∃ l ∈ e, r ∈ B l := ⟨k, hk, hr⟩
    have hchoose := Classical.choose_spec hex
    have heq : Classical.choose hex = k := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hdis _ hchoose.1 k hk hn)) hchoose.2 hr
    dsimp [P]
    rw [dif_pos hex, heq]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : ∃ k ∈ e, r ∈ B k
    · obtain ⟨k, hk, hrk⟩ := h
      rw [hP k hk r hrk]
      exact rectangles_bounded (hFb k hk) ((hG k hk).1 r hrk)
    · have hp : P r = ∅ := dif_neg h
      rw [hp]
      exact ⟨0, fun U hU => (Set.not_mem_empty U hU).elim⟩
  · intro r hr
    by_cases h : ∃ k ∈ e, r ∈ B k
    · obtain ⟨k, hk, hrk⟩ := h
      rw [hP k hk r hrk]
      have hle : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmax k hk r hrk
      exact rectangles_separated hle (hFs k hk) ((hG k hk).2.1 r hrk)
    · have hp : P r = ∅ := dif_neg h
      rw [hp]
      exact fun U hU => (Set.not_mem_empty U hU).elim
  · intro z
    obtain ⟨k, hk, U, hU, hx⟩ := hFc z.1
    obtain ⟨r, hr, V, hV, hy⟩ := (hG k hk).2.2 z.2
    refine ⟨r, hsub k hk hr, U ×ˢ V, ?_, ⟨hx, hy⟩⟩
    rw [hP k hk r hr]
    exact ⟨U, hU, V, hV, rfl⟩

end BlockCertificate

section Simulations
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}

/-- Relational simulation, rather than a deterministic global map.
Each source child can be matched by some target child. -/
theorem acc_rank_simulation (M : A → B → Prop)
    (hs : ∀ a b, M a b → ∀ a', R a' a → ∃ b', S b' b ∧ M a' b')
    (b : B) (hb : Acc S b) (a : A) (hm : M a b) :
    ∃ ha : Acc R a, ha.rank ≤ hb.rank := by
  induction hb generalizing a with
  | intro b hchild ih =>
    have hmatch : ∀ a', R a' a → ∃ ha' : Acc R a',
        ∃ b' : B, ∃ e : S b' b, ha'.rank ≤ (hchild b' e).rank := by
      intro a' e
      obtain ⟨b', eb, hm'⟩ := hs a b hm a' e
      obtain ⟨ha', hr⟩ := ih b' eb a' hm'
      exact ⟨ha', b', eb, hr⟩
    let ha : Acc R a := Acc.intro a (fun a' e => (hmatch a' e).choose)
    refine ⟨ha, ?_⟩
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    intro a'
    obtain ⟨ha', b', eb, hle⟩ := hmatch a'.val a'.property
    exact Order.succ_le_of_lt
      (hle.trans_lt (Acc.rank_lt_of_rel (Acc.intro b hchild) eb))

/-- A state-dependent ordinal budget can certify accessibility and its
quantitative rank without assuming well-foundedness of the source. -/
theorem acc_rank_budget (W : A → Ordinal.{0} → Prop)
    (hs : ∀ a p, W a p → ∀ a', R a' a → ∃ q, q < p ∧ W a' q)
    (p : Ordinal.{0}) (a : A) (hw : W a p) :
    ∃ ha : Acc R a, ha.rank ≤ p := by
  have hwf : WellFounded (fun x y : Ordinal.{0} => x < y) := wellFounded_lt
  induction p using hwf.induction generalizing a with
  | h p ih =>
    have hmatch : ∀ a', R a' a → ∃ ha' : Acc R a', ha'.rank < p := by
      intro a' e
      obtain ⟨q, hq, hw'⟩ := hs a p hw a' e
      obtain ⟨ha', hr⟩ := ih q hq a' hw'
      exact ⟨ha', hr.trans_lt hq⟩
    let ha : Acc R a := Acc.intro a (fun a' e => (hmatch a' e).choose)
    refine ⟨ha, ?_⟩
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    intro a'
    exact Order.succ_le_of_lt (hmatch a'.val a'.property).choose_spec

end Simulations

section Maxima
variable (X : Type*) [MetricSpace X]

def Dominates (s t : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, s.image f = t ∧ ∀ r ∈ s, r ≤ f r

theorem dominates_simulation {s t : Finset ℕ} (hm : Dominates s t)
    {s' : Finset ℕ} (he : Edge X s' s) :
    ∃ t', MaxEdge X t' t ∧ Dominates s' t' := by
  classical
  obtain ⟨f, rfl, hf⟩ := hm
  obtain ⟨r, hr, rfl, hb⟩ := he
  let t := s.image f
  let q := max r (t.sup id + 1)
  let g : ℕ → ℕ := fun n => if n = r then q else f n
  have hq : ∀ n ∈ t, n < q := by
    intro n hn
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
    exact (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)
  have hgi : s.image g = s.image f := by
    apply Finset.image_congr
    intro n hn
    have hne : n ≠ r := fun h => hr (h ▸ hn)
    simp [g, hne]
  have hgr : g r = q := by simp [g]
  have hi : (insert r s).image g = insert q t := by
    rw [Finset.image_insert, hgr, hgi]
  have hdom : ∀ n ∈ insert r s, n ≤ g n := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · rw [hgr]
      exact le_max_left _ _
    · have hne : n ≠ r := fun h => hr (h ▸ hn)
      simpa [g, hne] using hf n hn
  refine ⟨insert q t, ⟨q, hq, rfl, ?_⟩, ⟨g, hi, hdom⟩⟩
  intro hg
  apply hb
  apply good_pullback X (insert r s) g hdom
  rwa [hi]

theorem full_rank_le_max_rank (h : Acc (MaxEdge X) (∅ : Finset ℕ)) :
    ∃ ha : Acc (Edge X) (∅ : Finset ℕ), ha.rank ≤ h.rank :=
  acc_rank_simulation Dominates
    (fun _ _ hm _ he => dominates_simulation X hm he) _ h _
    ⟨id, by simp, by simp⟩

end Maxima

#print axioms residual_nonempty_iff_child
#print axioms finite_block_product
#print axioms acc_rank_simulation
#print axioms acc_rank_budget
#print axioms full_rank_le_max_rank
end P1004


namespace P1004

section Root
variable (X : Type*) [MetricSpace X]

/-- Accessibility at the empty root suffices for all finite sets.
Good sets have no children by monotonicity. -/
theorem wf_of_root (h : Acc (Edge X) (∅ : Finset ℕ)) : WellFounded (Edge X) := by
  constructor
  intro s
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert r s hr ih =>
    by_cases hg : Good X (insert r s)
    · constructor
      intro t ht
      obtain ⟨q, _, rfl, hb⟩ := ht
      exact (hb (good_mono X (Finset.subset_insert _ _) hg)).elim
    · exact ih.inv ⟨r, hr, rfl, hg⟩

/-- An inductive presentation of the original ordinal-bound recursion:
a bound p holds iff each singleton derivative admits a smaller bound.
At p=0 this forces the residual family to be empty. -/
inductive RadulLE : Finset ℕ → Ordinal.{0} → Prop
  | intro (s : Finset ℕ) (p : Ordinal.{0})
      (q : ∀ t, Edge X t s → Ordinal.{0})
      (hq : ∀ t e, q t e < p)
      (h : ∀ t e, RadulLE t (q t e)) :
      RadulLE s p

theorem radul_of_acc {s : Finset ℕ} (h : Acc (Edge X) s)
    (p : Ordinal.{0}) (hp : h.rank ≤ p) : RadulLE X s p := by
  induction h generalizing p with
  | intro s hc ih =>
    refine RadulLE.intro s p (fun t ht => (hc t ht).rank) ?_ ?_
    · intro t ht
      exact (Acc.rank_lt_of_rel (Acc.intro s hc) ht).trans_le hp
    · intro t ht
      exact ih t ht _ le_rfl

theorem acc_of_radul {s : Finset ℕ} {p : Ordinal.{0}} (h : RadulLE X s p) :
    ∃ ha : Acc (Edge X) s, ha.rank ≤ p := by
  apply acc_rank_budget (R := Edge X) (RadulLE X) _ p s h
  intro t q ht t' he
  cases ht with
  | intro _ _ q hq hh => exact ⟨q t' he, hq t' he, hh t' he⟩

theorem radul_zero_iff (s : Finset ℕ) :
    RadulLE X s 0 ↔ ¬ ∃ t, Residual X s t := by
  rw [residual_nonempty_iff_child]
  constructor
  · intro h hex
    obtain ⟨t, ht⟩ := hex
    cases h with
    | intro _ _ q hq _ =>
      exact (not_lt_of_ge (Ordinal.zero_le (q t ht))) (hq t ht)
  · intro h
    refine RadulLE.intro s 0 (fun _ _ => 0) ?_ ?_
    · intro t ht
      exact (h ⟨t, ht⟩).elim
    · intro t ht
      exact (h ⟨t, ht⟩).elim

end Root

section Scheduler
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- A completed-block certificate plus the unfinished block. Coverage of
all consumed scales is unnecessary: unused scales receive empty families. -/
structure BlockState (Y : Type*) [MetricSpace Y] (s : Finset ℕ) where
  e : Finset ℕ
  u : Finset ℕ
  B : ℕ → Finset ℕ
  eSub : e ⊆ s
  uSub : u ⊆ s
  good : ∀ k ∈ e, Good Y (B k)
  sub : ∀ k ∈ e, B k ⊆ s
  maxima : ∀ k ∈ e, ∀ r ∈ B k, r ≤ k
  sep : ∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)
  unfinished : ∀ k ∈ e, Disjoint u (B k)

def emptyState (Y : Type*) [MetricSpace Y] : BlockState Y (∅ : Finset ℕ) where
  e := ∅
  u := ∅
  B := fun _ => ∅
  eSub := by simp
  uSub := by simp
  good := by simp
  sub := by simp
  maxima := by simp
  sep := by simp
  unfinished := by simp

/-- Every new-maximum obstruction step either extends the unfinished
block or completes a feasible block and strictly advances the outer tree. -/
theorem blockState_step (hX : WellFounded (Edge X)) (hY : WellFounded (Edge Y))
    {s t : Finset ℕ} (st : BlockState Y s) (ht : MaxEdge (X × Y) t s) :
    ∃ st' : BlockState Y t,
      Step (rank hY ∅) (rank hX st'.e, rank hY st'.u)
        (rank hX st.e, rank hY st.u) := by
  classical
  obtain ⟨r, hr, rfl, hb⟩ := ht
  have hrs : r ∉ s := fun h => (lt_irrefl r) (hr r h)
  have hre : r ∉ st.e := fun h => hrs (st.eSub h)
  have hru : r ∉ st.u := fun h => hrs (st.uSub h)
  have hsub {a : Finset ℕ} (ha : a ⊆ s) : a ⊆ insert r s :=
    fun _ hx => Finset.mem_insert_of_mem (ha hx)
  have hins {a : Finset ℕ} (ha : a ⊆ s) : insert r a ⊆ insert r s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ha hx)
  have hnewdis (k : ℕ) (hk : k ∈ st.e) :
      Disjoint (insert r st.u) (st.B k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hrs (st.sub k hk hy)
    · exact Finset.disjoint_left.mp (st.unfinished k hk) hx hy
  by_cases hg : Good Y (insert r st.u)
  · let B' : ℕ → Finset ℕ := fun k => if k = r then insert r st.u else st.B k
    have hgood : ∀ k ∈ insert r st.e, Good Y (B' k) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [B'] using hg
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        simpa [B', hne] using st.good k hk
    have hbs : ∀ k ∈ insert r st.e, B' k ⊆ insert r s := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [B'] using hins st.uSub
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        simpa [B', hne] using hsub (st.sub k hk)
    have hmax : ∀ k ∈ insert r st.e, ∀ q ∈ B' k, q ≤ k := by
      intro k hk q hq
      rcases Finset.mem_insert.mp hk with hkr | hk
      · subst k
        have hqu : q ∈ insert r st.u := by simpa [B'] using hq
        rcases Finset.mem_insert.mp hqu with rfl | hqu
        · exact le_rfl
        · exact (hr q (st.uSub hqu)).le
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        exact st.maxima k hk q (by simpa [B', hne] using hq)
    have hsep : ∀ k ∈ insert r st.e, ∀ l ∈ insert r st.e,
        k ≠ l → Disjoint (B' k) (B' l) := by
      intro k hk l hl hne
      rcases Finset.mem_insert.mp hk with heq | hk
      · subst k
        rcases Finset.mem_insert.mp hl with heq | hl
        · subst l
          exact (hne rfl).elim
        · simpa [B', Ne.symm hne] using hnewdis l hl
      · have hkr : k ≠ r := fun h => hre (h ▸ hk)
        rcases Finset.mem_insert.mp hl with heq | hl
        · subst l
          simpa [B', hkr] using (hnewdis k hk).symm
        · have hlr : l ≠ r := fun h => hre (h ▸ hl)
          simpa [B', hkr, hlr] using st.sep k hk l hl hne
    let st' : BlockState Y (insert r s) :=
      ⟨insert r st.e, ∅, B', hins st.eSub, by simp, hgood, hbs,
        hmax, hsep, by simp⟩
    have hbad : ¬ Good X (insert r st.e) := by
      intro he
      exact hb (finite_block_product (insert r s) (insert r st.e) B'
        he hgood hbs hmax hsep)
    refine ⟨st', Or.inr ⟨?_, rfl⟩⟩
    exact rank_strict hX ⟨r, hre, rfl, hbad⟩
  · let st' : BlockState Y (insert r s) :=
      ⟨st.e, insert r st.u, st.B, hsub st.eSub, hins st.uSub,
        st.good, fun k hk => hsub (st.sub k hk), st.maxima, st.sep, hnewdis⟩
    refine ⟨st', Or.inl ⟨rfl, ?_⟩⟩
    exact rank_strict hY ⟨r, hru, rfl, hg⟩

/-- Product obstruction rank, with arbitrary finite-scale insertions,
not merely an abstract transition hypothesis. -/
theorem product_root_bound (hX : Acc (Edge X) (∅ : Finset ℕ))
    (hY : Acc (Edge Y) (∅ : Finset ℕ)) :
    ∃ hP : Acc (Edge (X × Y)) (∅ : Finset ℕ),
      hP.rank ≤ (hY.rank + 1) * hX.rank + hY.rank := by
  let wx := wf_of_root X hX
  let wy := wf_of_root Y hY
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    ∃ st : BlockState Y s, p = potential (rank wy ∅) (rank wx st.e) (rank wy st.u)
  have hstep : ∀ s p, W s p → ∀ t, MaxEdge (X × Y) t s →
      ∃ q, q < p ∧ W t q := by
    intro s p hp t ht
    obtain ⟨st, rfl⟩ := hp
    obtain ⟨st', hs⟩ := blockState_step wx wy st ht
    refine ⟨potential (rank wy ∅) (rank wx st'.e) (rank wy st'.u), ?_, ⟨st', rfl⟩⟩
    exact ordinal_descent (rank wy ∅) hs
  have hinit : W ∅ ((hY.rank + 1) * hX.rank + hY.rank) :=
    ⟨emptyState Y, rfl⟩
  obtain ⟨hm, hle⟩ := acc_rank_budget W hstep _ _ hinit
  obtain ⟨hp, hpm⟩ := full_rank_le_max_rank (X × Y) hm
  exact ⟨hp, hpm.trans hle⟩

/-- Uniform function on countable ordinal bounds. -/
noncomputable def uniformBound (xi : Ordinal.{0}) : Ordinal.{0} :=
  (xi + 1) * xi + xi

theorem uniformBound_countable (xi : Ordinal.{0}) (h : xi.card ≤ Cardinal.aleph0) :
    (uniformBound xi).card ≤ Cardinal.aleph0 := by
  unfold uniformBound
  rw [Ordinal.card_add, Ordinal.card_mul, Ordinal.card_add, Ordinal.card_one]
  have h1 : (1 : Cardinal) ≤ Cardinal.aleph0 := by simp
  have ha : xi.card + 1 ≤ Cardinal.aleph0 := Cardinal.add_le_aleph0.mpr ⟨h, h1⟩
  have hm : (xi.card + 1) * xi.card ≤ Cardinal.aleph0 := by
    calc
      _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
      _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
  exact Cardinal.add_le_aleph0.mpr ⟨hm, h⟩

/-- P1004 in the singleton-derivative rank convention. Both factors
have Radul ordinal at most xi; the product has rank at most F(xi). -/
theorem P1004_uniform (xi : Ordinal.{0}) (hc : xi.card ≤ Cardinal.aleph0)
    (hX : RadulLE X ∅ xi) (hY : RadulLE Y ∅ xi) :
    (uniformBound xi).card ≤ Cardinal.aleph0 ∧
      RadulLE (X × Y) ∅ (uniformBound xi) := by
  obtain ⟨hx, hxl⟩ := acc_of_radul X hX
  obtain ⟨hy, hyl⟩ := acc_of_radul Y hY
  obtain ⟨hp, hpl⟩ := product_root_bound hx hy
  refine ⟨uniformBound_countable xi hc, radul_of_acc (X × Y) hp _ ?_⟩
  apply hpl.trans
  unfold uniformBound
  have hmul : (hy.rank + 1) * hx.rank ≤ (xi + 1) * xi :=
    (mul_le_mul_right' (add_le_add_right hyl 1) hx.rank).trans
      (mul_le_mul_left' hxl (xi + 1))
  exact (add_le_add_right hmul hy.rank).trans
    (add_le_add_left hyl ((xi + 1) * xi))

end Scheduler

#print axioms radul_zero_iff
#print axioms radul_of_acc
#print axioms acc_of_radul
#print axioms blockState_step
#print axioms product_root_bound
#print axioms uniformBound_countable
#print axioms P1004_uniform

end P1004


namespace P1004

section ConventionAudit
variable (X : Type*) [MetricSpace X]

/-- The existential derivative recursion is exactly the inductive bound;
the constructor uses a choice function only to satisfy Lean positivity. -/
theorem radul_iff_children (s : Finset ℕ) (p : Ordinal.{0}) :
    RadulLE X s p ↔ ∀ t, Edge X t s → ∃ q : Ordinal.{0}, q < p ∧ RadulLE X t q := by
  classical
  constructor
  · intro h
    cases h with
    | intro _ _ q hq hh => exact fun t e => ⟨q t e, hq t e, hh t e⟩
  · intro h
    exact RadulLE.intro s p (fun t e => Classical.choose (h t e))
      (fun t e => (Classical.choose_spec (h t e)).1)
      (fun t e => (Classical.choose_spec (h t e)).2)

/-- A finite collection of bounded families admits one nonnegative
diameter bound shared by all its members. -/
theorem common_family_bound (s : Finset ℕ) (F : ℕ → Set (Set X))
    (hb : ∀ r ∈ s, BoundedFamily (F r)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ r ∈ s, ∀ U ∈ F r, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert r s hr ih =>
    obtain ⟨D, hD, hd⟩ := ih (fun q hq => hb q (Finset.mem_insert_of_mem hq))
    obtain ⟨E, he⟩ := hb r (Finset.mem_insert_self _ _)
    refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
    intro q hq U hU x hx y hy
    rcases Finset.mem_insert.mp hq with hqr | hqs
    · subst q
      exact (he U hU x hx y hy).trans (le_max_right _ _)
    · exact (hd q hqs U hU x hx y hy).trans (le_max_left _ _)

theorem good_iff_common_bound (s : Finset ℕ) :
    Good X s ↔ ∃ (F : ℕ → Set (Set X)) (D : ℝ),
      0 ≤ D ∧ (∀ r ∈ s, ∀ U ∈ F r, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
      (∀ x : X, ∃ r ∈ s, ∃ U ∈ F r, x ∈ U) := by
  constructor
  · rintro ⟨F, hb, hs, hc⟩
    obtain ⟨D, hD, hd⟩ := common_family_bound X s F hb
    exact ⟨F, D, hD, hd, hs, hc⟩
  · rintro ⟨F, D, _, hd, hs, hc⟩
    exact ⟨F, fun r hr => ⟨D, hd r hr⟩, hs, hc⟩

/-- Positive-scale convention for the natural numbers in the literature. -/
def PositiveEdge (t s : Finset ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ∉ s ∧ t = insert r s ∧ ¬ Good X t

theorem shift_positive_simulation {s t : Finset ℕ}
    (hm : s.image Nat.succ = t) {s' : Finset ℕ} (h : Edge X s' s) :
    ∃ t', PositiveEdge X t' t ∧ s'.image Nat.succ = t' := by
  subst t
  obtain ⟨r, hr, rfl, hb⟩ := h
  refine ⟨insert (Nat.succ r) (s.image Nat.succ),
    ⟨Nat.succ r, Nat.zero_lt_succ r, ?_, rfl, ?_⟩, Finset.image_insert _ _ _⟩
  · intro hmem
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hmem
    exact hr (Nat.succ.inj hqr ▸ hq)
  · intro hg
    apply hb
    apply good_pullback X (insert r s) Nat.succ (fun q _ => Nat.le_succ q)
    rwa [Finset.image_insert]

theorem positive_root_iff (p : Ordinal.{0}) :
    RadulLE X ∅ p ↔ ∃ h : Acc (PositiveEdge X) (∅ : Finset ℕ), h.rank ≤ p := by
  constructor
  · intro h
    obtain ⟨ha, hp⟩ := acc_of_radul X h
    have hsim : ∀ a b : Finset ℕ, a = b → ∀ a', PositiveEdge X a' a →
        ∃ b', Edge X b' b ∧ a' = b' := by
      intro a b hab a' he
      subst b
      obtain ⟨r, _, hr, heq, hb⟩ := he
      exact ⟨a', ⟨r, hr, heq, hb⟩, rfl⟩
    obtain ⟨hpos, hle⟩ := acc_rank_simulation (R := PositiveEdge X) (S := Edge X)
      (fun a b => a = b) hsim ∅ ha ∅ rfl
    exact ⟨hpos, hle.trans hp⟩
  · rintro ⟨hpos, hp⟩
    obtain ⟨ha, hle⟩ := acc_rank_simulation
      (R := Edge X) (S := PositiveEdge X)
      (fun s t => s.image Nat.succ = t)
      (fun _ _ hm _ he => shift_positive_simulation X hm he) ∅ hpos ∅ (by simp)
    exact radul_of_acc X ha p (hle.trans hp)

end ConventionAudit

/-- The original question, with strictly positive integral scales and
one countable function valid uniformly for both metric factors. -/
theorem P1004_positive {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (xi : Ordinal.{0}) (hc : xi.card ≤ Cardinal.aleph0)
    (hX : ∃ h : Acc (PositiveEdge X) (∅ : Finset ℕ), h.rank ≤ xi)
    (hY : ∃ h : Acc (PositiveEdge Y) (∅ : Finset ℕ), h.rank ≤ xi) :
    (uniformBound xi).card ≤ Cardinal.aleph0 ∧
      ∃ h : Acc (PositiveEdge (X × Y)) (∅ : Finset ℕ), h.rank ≤ uniformBound xi := by
  obtain ⟨hcount, hprod⟩ := P1004_uniform xi hc
    ((positive_root_iff X xi).mpr hX) ((positive_root_iff Y xi).mpr hY)
  exact ⟨hcount, (positive_root_iff (X × Y) (uniformBound xi)).mp hprod⟩

/-- Explicit function on the subtype representing omega_1. -/
def CountableOrdinal := {o : Ordinal.{0} // o.card ≤ Cardinal.aleph0}

noncomputable def F1004 (xi : CountableOrdinal) : CountableOrdinal :=
  ⟨uniformBound xi.val, uniformBound_countable xi.val xi.property⟩

theorem P1004_original {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (xi : CountableOrdinal)
    (hx : RadulLE X ∅ xi.val) (hy : RadulLE Y ∅ xi.val) :
    RadulLE (X × Y) ∅ (F1004 xi).val :=
  (P1004_uniform xi.val xi.property hx hy).2

#print axioms radul_iff_children
#print axioms good_iff_common_bound
#print axioms positive_root_iff
#print axioms P1004_positive
#print axioms P1004_original

end P1004
