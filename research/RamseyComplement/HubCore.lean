import Mathlib

open Set

namespace HubCompression

def Hub {X : Type*} (R : X → X → Prop) (A : Set X) (x y : X) : Prop :=
  (∃ z, R x z ∧ R z y) ∨
  (∃ a ∈ A, ∃ b ∈ A, R x a ∧ R b y)

/-- A single equivalence block absorbs repeated visits to that block. -/
theorem hub_square {X : Type*} (R S : X → X → Prop) (A : Set X)
    (hs : ∀ x, S x x)
    (hthree : ∀ x a b y, S x a → S a b → S b y → R x y) :
    ∀ x z y, Hub S A x z → Hub S A z y → Hub R A x y := by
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

theorem hub_contains {X : Type*} (R : X → X → Prop) (A : Set X)
    (hr : ∀ x, R x x) {x y : X} :
    (R x y ∨ (x ∈ A ∧ y ∈ A)) → Hub R A x y := by
  intro h
  rcases h with h | ⟨hx,hy⟩
  · exact Or.inl ⟨y,h,hr y⟩
  · exact Or.inr ⟨x,hx,y,hy,hr x,hr y⟩

theorem contact_from_hub {X : Type*} (R : X → X → Prop) (A : Set X)
    (hr : ∀ x, R x x) (a0 b : X) (ha : a0 ∈ A)
    (hout : Hub R A a0 b) (hin : Hub R A b a0) :
    (∃ a ∈ A, ∃ z, R a z ∧ R z b) ∧
    (∃ a ∈ A, ∃ z, R b z ∧ R z a) := by
  constructor
  · rcases hout with ⟨z,h,h'⟩ | ⟨_,_,a,ha',_,hab⟩
    · exact ⟨a0,ha,z,h,h'⟩
    · exact ⟨a,ha',b,hab,hr b⟩
  · rcases hin with ⟨z,h,h'⟩ | ⟨a,ha',_,_,hba,_⟩
    · exact ⟨a0,ha,z,h,h'⟩
    · exact ⟨a,ha',a,hba,hr a⟩

/-- If short paths cannot create a distinct pair within A, each vertex
with both contacts has a uniquely forced anchor. -/
theorem unique_contact {X : Type*} (S : X → X → Prop) (A : Set X)
    (h : ∀ a b c, a ∈ A → c ∈ A → S a b → S b c → a=c)
    {a b c : X} (ha : a ∈ A) (hc : c ∈ A)
    (hab : S a b) (hbc : S b c) : a=c :=
  h _ _ _ ha hc hab hbc

theorem same_anchor_of_edge {X : Type*} (S : X → X → Prop) (A : Set X)
    (h : ∀ a x y b, a ∈ A → b ∈ A →
      S a x → S x y → S y b → a=b)
    {a x y b : X} (ha : a ∈ A) (hb : b ∈ A)
    (hax : S a x) (hxy : S x y) (hyb : S y b) : a=b :=
  h _ _ _ _ ha hb hax hxy hyb

#print axioms hub_square
#print axioms hub_contains
#print axioms contact_from_hub
#print axioms unique_contact
#print axioms same_anchor_of_edge

end HubCompression
