import Mathlib

open Set Filter
open scoped BigOperators

namespace ComplementGlobal

def Rect {X : Type*} (R : X → X → Prop) (A B : Set X) (x y : X) : Prop :=
  (∃ z, R x z ∧ R z y) ∨
  (∃ a ∈ A, ∃ b ∈ B, R x a ∧ R b y)

theorem rect_square {X : Type*} (R S : X → X → Prop) (A B : Set X)
    (hs : ∀ x, S x x)
    (hthree : ∀ x a b y, S x a → S a b → S b y → R x y) :
    ∀ x z y, Rect S A B x z → Rect S A B z y → Rect R A B x y := by
  have hsub : ∀ x y, S x y → R x y :=
    fun x y h => hthree x y y y h (hs y) (hs y)
  have htwo : ∀ x a y, S x a → S a y → R x y :=
    fun x a y h h' => hthree x a y y h h' (hs y)
  intro x z y hx hy
  rcases hx with ⟨u,hxu,huz⟩ | ⟨a,ha,b,hb,hxa,hbz⟩
  · rcases hy with ⟨v,hzv,hvy⟩ | ⟨c,hc,d,hd,hzc,hdy⟩
    · exact Or.inl ⟨z,htwo _ _ _ hxu huz,htwo _ _ _ hzv hvy⟩
    · exact Or.inr ⟨c,hc,d,hd,hthree _ _ _ _ hxu huz hzc,hsub _ _ hdy⟩
  · rcases hy with ⟨v,hzv,hvy⟩ | ⟨c,_,d,hd,_,hdy⟩
    · exact Or.inr ⟨a,ha,b,hb,hsub _ _ hxa,hthree _ _ _ _ hbz hzv hvy⟩
    · exact Or.inr ⟨a,ha,d,hd,hsub _ _ hxa,hsub _ _ hdy⟩

theorem rect_contact {X : Type*} (R S : X → X → Prop) (A B : Set X)
    (hr : ∀ x, R x x) (h : ∀ x z y, R x z → R z y → S x y)
    (a0 b0 x y : X) (ha : a0 ∈ A) (hb : b0 ∈ B)
    (h1 : Rect R A B x a0) (h2 : Rect R A B b0 y) :
    (∃ a ∈ A, S x a) ∧ (∃ b ∈ B, S b y) := by
  constructor
  · rcases h1 with ⟨z,hxz,hza⟩ | ⟨a,haa,_,_,hxa,_⟩
    · exact ⟨a0,ha,h _ _ _ hxz hza⟩
    · exact ⟨a,haa,h _ _ _ hxa (hr a)⟩
  · rcases h2 with ⟨z,hbz,hzy⟩ | ⟨_,_,b,hbb,_,hby⟩
    · exact ⟨b0,hb,h _ _ _ hbz hzy⟩
    · exact ⟨b,hbb,h _ _ _ (hr b) hby⟩

theorem forced_member {X : Type*} (R : X → X → Prop) (A B C : Set X)
    (hC : C ⊆ A) (hsep : ∀ x y, x ∈ A → y ∈ B → R x y → x = y)
    (hcontact : ∀ y, ∃ x ∈ C, R x y) : B ⊆ C := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hcontact y
  rwa [← hsep x y (hC hx) hy hxy]

theorem filter_difference_positive {X : Type*} (F : Filter X)
    (A B : Set X) (hA : A ∈ F) (hB : B ∉ F) :
    ∀ C ∈ F, (C ∩ (A \ B)).Nonempty := by
  intro C hC
  by_contra hn
  apply hB
  apply Filter.mem_of_superset (Filter.inter_mem hC hA)
  intro x hx
  by_contra hxb
  exact hn ⟨x,hx.1,hx.2,hxb⟩

def Star {X : Type*} (A B : Set X) (x y : X) : Prop :=
  x = y ∨ y ∈ A ∨ x ∈ B

theorem star_transitive {X : Type*} (A B : Set X)
    (hd : Disjoint A B) : ∀ x y z, Star A B x y → Star A B y z → Star A B x z := by
  intro x y z hxy hyz
  rcases hxy with h | h | h
  · subst y
    exact hyz
  · rcases hyz with h' | h' | h'
    · subst z
      exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h')
    · exact False.elim (Set.disjoint_left.mp hd h h')
  · exact Or.inr (Or.inr h)

theorem star_avoid {X : Type*} (A B A0 B0 : Set X)
    (ha : Disjoint A B0) (hb : Disjoint B A0)
    {x y : X} (hx : x ∈ A0) (hy : y ∈ B0) (hp : Star A B x y) : x = y := by
  rcases hp with h | h | h
  · exact h
  · exact False.elim (Set.disjoint_left.mp ha h hy)
  · exact False.elim (Set.disjoint_left.mp hb h hx)

theorem star_reserve {X : Type*} (A B : Set X) (L : X → X → Prop)
    (hd : Disjoint A B)
    (hend : ∀ x y, L x y → x ∉ A ∧ x ∉ B ∧ y ∉ A ∧ y ∉ B)
    (hn : ∀ x y z, L x y → L y z → False) :
    ∀ x y z, (Star A B x y ∨ L x y) →
      (Star A B y z ∨ L y z) → Star A B x z ∨ L x z := by
  intro x y z hxy hyz
  rcases hxy with hs | hl
  · rcases hyz with ht | hm
    · exact Or.inl (star_transitive A B hd x y z hs ht)
    · rcases hs with h | h | h
      · subst y
        exact Or.inr hm
      · exact False.elim ((hend _ _ hm).1 h)
      · exact Or.inl (Or.inr (Or.inr h))
  · rcases hyz with hs | hm
    · rcases hs with h | h | h
      · subst z
        exact Or.inr hl
      · exact Or.inl (Or.inr (Or.inl h))
      · exact False.elim ((hend _ _ hl).2.2.2 h)
    · exact False.elim (hn _ _ _ hl hm)

def pairMap {X Y : Type*} (f : X → Y) (p : X × X) : Y × Y :=
  (f p.1, f p.2)

/-- Lift any coupling of the image filter to a coupling of the original filter. -/
theorem rk_lift {X Y : Type*} (f : X → Y)
    (F : Ultrafilter X) (p : Ultrafilter (Y × Y))
    (h1 : p.map Prod.fst = F.map f) (h2 : p.map Prod.snd = F.map f) :
    ∃ q : Ultrafilter (X × X),
      q.map Prod.fst = F ∧ q.map Prod.snd = F ∧ q.map (pairMap f) = p := by
  let H : Filter (X × X) :=
    (Filter.comap Prod.fst (F : Filter X) ⊓ Filter.comap Prod.snd (F : Filter X)) ⊓
      Filter.comap (pairMap f) (p : Filter (Y × Y))
  have hnb : NeBot H := by
    refine Filter.neBot_iff.mpr ?_
    intro hb
    have he : (∅ : Set (X × X)) ∈ H := Filter.empty_mem_iff_bot.mpr hb
    obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_inf_iff.mp he
    obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_inf_iff.mp hS
    obtain ⟨A,hA,hAU⟩ := Filter.mem_comap.mp hU
    obtain ⟨B,hB,hBV⟩ := Filter.mem_comap.mp hV
    obtain ⟨C,hC,hCT⟩ := Filter.mem_comap.mp hT
    have ha : f '' A ∈ F.map f := Filter.image_mem_map hA
    have hb' : f '' B ∈ F.map f := Filter.image_mem_map hB
    rw [← h1] at ha
    rw [← h2] at hb'
    change Prod.fst ⁻¹' (f '' A) ∈ (p : Filter (Y × Y)) at ha
    change Prod.snd ⁻¹' (f '' B) ∈ (p : Filter (Y × Y)) at hb'
    obtain ⟨z,hz,hza,hzb⟩ := p.nonempty_of_mem (Filter.inter_mem hC (Filter.inter_mem ha hb'))
    obtain ⟨x,hx,hxe⟩ := hza
    obtain ⟨y,hy,hye⟩ := hzb
    have hp : pairMap f (x,y) = z := Prod.ext hxe hye
    have hu : (x,y) ∈ U := hAU hx
    have hv : (x,y) ∈ V := hBV hy
    have hs : (x,y) ∈ S := by rw [hUV]; exact ⟨hu,hv⟩
    have ht : (x,y) ∈ T := hCT (by change pairMap f (x,y) ∈ C; rw [hp]; exact hz)
    have hst : (x,y) ∈ S ∩ T := ⟨hs,ht⟩
    rw [← hST] at hst
    exact hst
  letI : NeBot H := hnb
  let q := Ultrafilter.of H
  have hq : (q : Filter (X × X)) ≤ H := Ultrafilter.of_le _
  refine ⟨q, ?_, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    change Filter.map Prod.fst (q : Filter (X × X)) ≤ (F : Filter X)
    exact Filter.map_le_iff_le_comap.mpr (hq.trans (inf_le_left.trans inf_le_left))
  · apply Ultrafilter.eq_of_le
    change Filter.map Prod.snd (q : Filter (X × X)) ≤ (F : Filter X)
    exact Filter.map_le_iff_le_comap.mpr (hq.trans (inf_le_left.trans inf_le_right))
  · apply Ultrafilter.eq_of_le
    change Filter.map (pairMap f) (q : Filter (X × X)) ≤ (p : Filter (Y × Y))
    exact Filter.map_le_iff_le_comap.mpr (hq.trans inf_le_right)

/-- Strict orientations and fibre equality are jointly preserved. -/
theorem vertical_comp {X Y : Type*} [LinearOrder X] (f : X → Y)
    {x y z : X} (h1 : f x = f y ∧ x < y) (h2 : f y = f z ∧ y < z) :
    f x = f z ∧ x < z := ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

theorem chain_budget {X : Type*} (e : X → X → ℝ) (x : ℕ → X)
    (hrefl : ∀ z, e z z = 0)
    (htri : ∀ a b c, e a c ≤ e a b + e b c) (n : ℕ) :
    e (x 0) (x n) ≤ ∑ i ∈ Finset.range n, e (x i) (x (i+1)) := by
  induction n with
  | zero => simp [hrefl]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (htri _ _ _).trans (add_le_add_right ih _)

theorem finite_budget {X : Type*} (e : X → X → ℝ) (x : ℕ → X)
    (w : ℕ → ℝ) (j : ℕ → ℕ) (n : ℕ) (δ : ℝ)
    (hrefl : ∀ z, e z z = 0)
    (htri : ∀ a b c, e a c ≤ e a b + e b c)
    (hinj : Set.InjOn j (↑(Finset.range n) : Set ℕ))
    (hbound : ∀ i < n, e (x i) (x (i+1)) ≤ w (j i))
    (hsum : ∀ s : Finset ℕ, ∑ i ∈ s, w i ≤ δ) :
    e (x 0) (x n) ≤ δ := by
  classical
  calc
    e (x 0) (x n) ≤ ∑ i ∈ Finset.range n, e (x i) (x (i+1)) :=
      chain_budget e x hrefl htri n
    _ ≤ ∑ i ∈ Finset.range n, w (j i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hbound i (Finset.mem_range.mp hi)
    _ = ∑ i ∈ (Finset.range n).image j, w i := by
      symm
      apply Finset.sum_image
      exact hinj
    _ ≤ δ := hsum _

#print axioms rect_square
#print axioms rect_contact
#print axioms forced_member
#print axioms filter_difference_positive
#print axioms star_transitive
#print axioms star_avoid
#print axioms star_reserve
#print axioms rk_lift
#print axioms vertical_comp
#print axioms chain_budget
#print axioms finite_budget

end ComplementGlobal
