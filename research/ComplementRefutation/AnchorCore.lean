import Mathlib

open Set

namespace ComplementRefutation

/-- A preorder assembled from sources, middles, sinks and separated corridors. -/
def Arrow {X : Type*} (A B : Set X) (s t : X → X) (C : X → X → Prop)
    (x y : X) : Prop :=
  x = y ∨ (x ∈ A ∧ y ∈ B) ∨
  (y ∉ A ∪ B ∧ x = s y) ∨ (x ∉ A ∪ B ∧ y = t x) ∨ C x y

theorem corridor_transitive {X : Type*} (A B : Set X)
    (s t : X → X) (C : X → X → Prop)
    (hAB : Disjoint A B)
    (hs : ∀ x, s x ∈ A) (ht : ∀ x, t x ∈ B)
    (hc : ∀ x y, C x y → x ∉ A ∪ B ∧ y ∉ A ∪ B ∧
      s x = s y ∧ t x = t y)
    (hcc : ∀ x y z, C x y → C y z → False) :
    ∀ x y z, Arrow A B s t C x y → Arrow A B s t C y z →
      Arrow A B s t C x z := by
  have ha : ∀ x ∈ A, x ∉ B := fun x hx hy => Set.disjoint_left.mp hAB hx hy
  have hb : ∀ x ∈ B, x ∉ A := fun x hx hy => ha x hy hx
  intro x y z hxy hyz
  rcases hxy with h | h | h | h | h
  · subst y
    exact hyz
  · rcases hyz with h' | h' | h' | h' | h'
    · subst z
      exact Or.inr (Or.inl h)
    · exact False.elim (hb y h.2 h'.1)
    · exact False.elim (hb y h.2 (h'.2.symm ▸ hs z))
    · exact False.elim (h'.1 (Or.inr h.2))
    · exact False.elim ((hc _ _ h').1 (Or.inr h.2))
  · rcases hyz with h' | h' | h' | h' | h'
    · subst z
      exact Or.inr (Or.inr (Or.inl h))
    · exact False.elim (h.1 (Or.inl h'.1))
    · exact False.elim (h.1 (Or.inl (h'.2.symm ▸ hs z)))
    · exact Or.inr (Or.inl ⟨h.2.symm ▸ hs y,h'.2.symm ▸ ht y⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(hc _ _ h').2.1,h.2.trans (hc _ _ h').2.2.1⟩))
  · rcases hyz with h' | h' | h' | h' | h'
    · subst z
      exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact False.elim (hb y (h.2.symm ▸ ht x) h'.1)
    · exact False.elim (hb y (h.2.symm ▸ ht x) (h'.2.symm ▸ hs z))
    · exact False.elim (h'.1 (Or.inr (h.2.symm ▸ ht x)))
    · exact False.elim ((hc _ _ h').1 (Or.inr (h.2.symm ▸ ht x)))
  · rcases hyz with h' | h' | h' | h' | h'
    · subst z
      exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact False.elim ((hc _ _ h).2.1 (Or.inl h'.1))
    · exact False.elim ((hc _ _ h).2.1 (Or.inl (h'.2.symm ▸ hs z)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hc _ _ h).1,
        h'.2.trans (hc _ _ h).2.2.2.symm⟩)))
    · exact False.elim (hcc _ _ _ h h')

/-- Distinct centre neighbourhoods cannot overlap under three-step separation. -/
theorem separate_corridor {X : Type*} (R : X → X → Prop)
    (a b x y : X) (ha : R a x) (hb : R y b)
    (h : ¬ ∃ u v, R a u ∧ R u v ∧ R v b) :
    ¬ R x y := fun hxy => h ⟨x,y,ha,hxy,hb⟩

/-- A reserve between disjoint colour sets forms a preorder. -/
theorem colour_reserve {X I : Type*} (c : X → I) (A B : Set I)
    (L : I → I → Prop) (hd : Disjoint A B)
    (hL : ∀ i j, L i j → i ∈ A ∧ j ∈ B) :
    ∀ x y z, (c x = c y ∨ L (c x) (c y)) →
      (c y = c z ∨ L (c y) (c z)) →
      c x = c z ∨ L (c x) (c z) := by
  intro x y z h1 h2
  rcases h1 with h1 | h1
  · rw [h1]; exact h2
  · rcases h2 with h2 | h2
    · rw [← h2]; exact Or.inr h1
    · exact False.elim (Set.disjoint_left.mp hd (hL _ _ h2).1 (hL _ _ h1).2)

theorem star_five_steps {X I : Type*} (c : X → I) (o : I)
    (R : X → X → Prop)
    (hs : ∀ x y, R x y → R y x)
    (h : ∀ i, ∃ a b, c a = i ∧ c b = o ∧ R a b) :
    ∀ x y, ∃ a b d e,
      c x = c a ∧ R a b ∧ c b = c d ∧ R d e ∧ c e = c y := by
  intro x y
  obtain ⟨a,b,ha,hb,hab⟩ := h (c x)
  obtain ⟨e,d,he,hd,hed⟩ := h (c y)
  exact ⟨a,b,d,e,ha.symm,hab,hb.trans hd.symm,hs _ _ hed,he⟩

theorem reserve_reflect {X I : Type*} (c : X → I) (hc : Function.Surjective c)
    (C D : Set (I × I))
    (hC : ∀ p ∈ C, p.1 ≠ p.2)
    (h : ∀ x y, (c x = c y ∨ (c x,c y) ∈ C) →
      c x = c y ∨ (c x,c y) ∈ D) : C ⊆ D := by
  rintro ⟨i,j⟩ hij
  obtain ⟨x,hx⟩ := hc i
  obtain ⟨y,hy⟩ := hc j
  have h' := h x y (Or.inr (by rw [hx,hy]; exact hij))
  rw [hx,hy] at h'
  rcases h' with he | he
  · exact False.elim (hC _ hij he)
  · exact he

/-- Abstract order reflection: a separating profile witnesses each failed inclusion. -/
theorem profile_order_reflect {E M : Type*} (leE : E → E → Prop)
    (P : E → M → Prop)
    (hw : ∀ e g, ¬ leE e g → ∃ m, P e m ∧ ¬ P g m)
    (e g : E) (h : ∀ m, P e m → P g m) : leE e g := by
  by_contra hn
  obtain ⟨m,hm,hnm⟩ := hw e g hn
  exact hnm (h m hm)

theorem profile_meet {E M : Type*} (meet : E → E → E)
    (P : E → M → Prop)
    (h : ∀ e g m, P (meet e g) m ↔ P e m ∧ P g m)
    (e g : E) : {m | P (meet e g) m} = {m | P e m} ∩ {m | P g m} := by
  ext m
  exact h e g m

theorem quotient_direction_transitive {X I : Type*} [Preorder I]
    (E : X → X → Prop) (f : X → I)
    (hE : ∀ x y z, E x y → E y z → E x z)
    {x y z : X} (h1 : E x y ∧ f x < f y)
    (h2 : E y z ∧ f y < f z) : E x z ∧ f x < f z :=
  ⟨hE _ _ _ h1.1 h2.1,h1.2.trans h2.2⟩

#print axioms corridor_transitive
#print axioms separate_corridor
#print axioms colour_reserve
#print axioms star_five_steps
#print axioms reserve_reflect
#print axioms profile_order_reflect
#print axioms profile_meet
#print axioms quotient_direction_transitive

end ComplementRefutation
