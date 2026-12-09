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
    · simpa [Finset.union_comm] using hb

end Concrete

section BlockCertificate
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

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
  induction p using wellFounded_lt.induction generalizing a with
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
