import Mathlib
open Set
namespace SelectorRecovery
variable {I J A : Type*} (p : I → J) (B : A → Set I)
def Selector (B : A → Set I) : Prop :=
  ∀ F : A → Set I, (∀ a, (F a).Finite) →
    ∃ S : Set I, ∀ a, (S ∩ B a).Finite ∧ (∃ x, x ∈ S ∧ x ∈ B a ∧ x ∉ F a)
theorem selector_pullback
    (hfin : ∀ T : Set J, T.Finite → (p ⁻¹' T).Finite)
    (h : Selector (fun a => p '' B a)) : Selector B := by
  intro F hF
  obtain ⟨T,hT⟩ := h (fun a => p '' F a) (fun a => (hF a).image p)
  refine ⟨p ⁻¹' T,fun a => ⟨?_,?_⟩⟩
  · exact (hfin _ (hT a).1).subset (by intro x hx; exact ⟨hx.1,mem_image_of_mem p hx.2⟩)
  · obtain ⟨y,hy,⟨x,hx,rfl⟩,hbad⟩ := (hT a).2
    exact ⟨x,hy,hx,fun h => hbad (mem_image_of_mem p h)⟩
theorem selector_pushforward
    (hfin : ∀ T : Set J, T.Finite → (p ⁻¹' T).Finite)
    (hsat : ∀ a, (p ⁻¹' (p '' B a) \ B a).Finite)
    (h : Selector B) : Selector (fun a => p '' B a) := by
  intro F hF
  obtain ⟨S,hS⟩ := h (fun a => p ⁻¹' F a) (fun a => hfin _ (hF a))
  refine ⟨p '' S,fun a => ⟨?_,?_⟩⟩
  · apply (((hS a).1.union (hsat a)).image p).subset
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,?_,rfl⟩
    by_cases hb : x ∈ B a
    · exact Or.inl ⟨hx,hb⟩
    · exact Or.inr ⟨hy,hb⟩
  · obtain ⟨x,hx,hb,hf⟩ := (hS a).2
    exact ⟨p x,mem_image_of_mem p hx,mem_image_of_mem p hb,hf⟩
theorem selector_iff
    (hfin : ∀ T : Set J, T.Finite → (p ⁻¹' T).Finite)
    (hsat : ∀ a, (p ⁻¹' (p '' B a) \ B a).Finite) :
    Selector B ↔ Selector (fun a => p '' B a) :=
  ⟨selector_pushforward p B hfin hsat,selector_pullback p B hfin⟩
def CP (B : A → Set I) : Prop :=
  ∀ g : A → ℕ, ∃ E : ℕ → Set I, Antitone E ∧
    ∀ a, (B a \ E (g a)).Finite ∧ ∃ n, (B a ∩ E n).Finite
theorem cp_pullback
    (hfin : ∀ T : Set J, T.Finite → (p ⁻¹' T).Finite)
    (h : CP (fun a => p '' B a)) : CP B := by
  intro g
  obtain ⟨E,he,hE⟩ := h g
  refine ⟨fun n => p ⁻¹' E n,fun n m hnm x hx => he hnm hx,fun a => ⟨?_,?_⟩⟩
  · exact (hfin _ (hE a).1).subset (by intro x hx; exact ⟨mem_image_of_mem p hx.1,hx.2⟩)
  · obtain ⟨n,hn⟩ := (hE a).2
    exact ⟨n,(hfin _ hn).subset (by intro x hx; exact ⟨mem_image_of_mem p hx.1,hx.2⟩)⟩
theorem cp_pushforward
    (hsat : ∀ a, (p ⁻¹' (p '' B a) \ B a).Finite)
    (h : CP B) : CP (fun a => p '' B a) := by
  intro g
  obtain ⟨E,he,hE⟩ := h g
  refine ⟨fun n => p '' E n,fun n m hnm => image_mono (he hnm),fun a => ⟨?_,?_⟩⟩
  · apply ((hE a).1.image p).subset
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,fun h => hy (mem_image_of_mem p h)⟩,rfl⟩
  · obtain ⟨n,hn⟩ := (hE a).2
    refine ⟨n,((hn.union (hsat a)).image p).subset ?_⟩
    rintro y ⟨hy,⟨x,hx,rfl⟩⟩
    refine ⟨x,?_,rfl⟩
    by_cases hb : x ∈ B a
    · exact Or.inl ⟨hb,hx⟩
    · exact Or.inr ⟨hy,hb⟩
theorem cp_iff
    (hfin : ∀ T : Set J, T.Finite → (p ⁻¹' T).Finite)
    (hsat : ∀ a, (p ⁻¹' (p '' B a) \ B a).Finite) :
    CP B ↔ CP (fun a => p '' B a) :=
  ⟨cp_pushforward p B hsat,cp_pullback p B hfin⟩
#print axioms selector_iff
#print axioms cp_iff
end SelectorRecovery
