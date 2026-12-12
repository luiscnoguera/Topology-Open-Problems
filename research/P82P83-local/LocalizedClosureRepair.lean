import ExceptionalClosures

open Set Filter Topology NetworkCompression ExceptionalClosures
namespace LocalizedClosureRepair
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Group equal closures, and at exceptional points keep exactly the original
incidences contributed by that group. -/
def label (B : Set X) (P : Set (Set X)) (C : Set X) : Set X :=
  (C \ B) ∪ (B ∩ ⋃ A ∈ {A ∈ P | closure A = C}, A)

theorem original_subset_label (B : Set X) (P : Set (Set X))
    {A : Set X} (hA : A ∈ P) : A ⊆ label B P (closure A) := by
  intro x hx
  by_cases hb : x ∈ B
  · exact Or.inr ⟨hb,mem_iUnion₂.mpr ⟨A,⟨hA,rfl⟩,hx⟩⟩
  · exact Or.inl ⟨subset_closure hx,hb⟩

theorem label_subset_closed_label (B : Set X) (P : Set (Set X)) (C : Set X) :
    label B P C ⊆ C := by
  rintro x (h | ⟨_,h⟩)
  · exact h.1
  · obtain ⟨A,⟨_,hAC⟩,hx⟩ := mem_iUnion₂.mp h
    exact hAC ▸ subset_closure hx

theorem label_at_exception (B : Set X) (P : Set (Set X)) (C : Set X)
    {x : X} (hx : x ∈ B) :
    x ∈ label B P C ↔ ∃ A ∈ P, closure A = C ∧ x ∈ A := by
  constructor
  · rintro (h | ⟨_,h⟩)
    · exact False.elim (h.2 hx)
    · obtain ⟨A,⟨hA,hC⟩,hxA⟩ := mem_iUnion₂.mp h
      exact ⟨A,hA,hC,hxA⟩
  · rintro ⟨A,hA,rfl,hxA⟩
    exact original_subset_label B P hA hxA

theorem pointCountable_by_closure_classes (B : Set X) (P : Set (Set X))
    (hpc : PointCountable P)
    (hGood : ∀ x ∉ B, {C ∈ closure '' P | x ∈ C}.Countable) :
    PointCountable (label B P '' (closure '' P)) := by
  intro x
  by_cases hx : x ∈ B
  · have h := ((hpc x).image closure).image (label B P)
    refine h.mono ?_
    rintro S ⟨⟨C,_,rfl⟩,hxS⟩
    obtain ⟨A,hA,rfl,hxA⟩ := (label_at_exception B P C hx).mp hxS
    exact ⟨closure A,⟨A,⟨hA,hxA⟩,rfl⟩,rfl⟩
  · refine ((hGood x hx).image (label B P)).mono ?_
    rintro S ⟨⟨C,hC,rfl⟩,hxS⟩
    exact ⟨C,⟨hC,label_subset_closed_label B P C hxS⟩,rfl⟩

theorem grouped_labels_catch_outside (B : Set X) (P : Set (Set X))
    (hP : KNetwork P) (shrink : regularShrink X)
    (g : ℕ → X) (x : X) (hxB : x ∉ B) (hg : Tendsto g atTop (𝓝 x))
    (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ S ∈ label B P '' (closure '' P),
      x ∈ S ∧ S ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ S := by
  obtain ⟨A,hA,hxA,hAU,hseq⟩ := original_terms_closed_label P hP shrink g x hg U hU hxU
  refine ⟨label B P (closure A),⟨closure A,⟨A,hA,rfl⟩,rfl⟩,
    Or.inl ⟨hxA,hxB⟩,(label_subset_closed_label B P _).trans hAU,?_⟩
  intro n
  obtain ⟨m,hm,hgm⟩ := hseq n
  exact ⟨m,hm,original_subset_label B P hA hgm⟩

variable {I : Type v}

def repairs (E W : I → Set X) (N : X → Set (Set X)) : Set (Set X) :=
  ⋃ i, ⋃ x ∈ E i, {C ∈ closure '' N x | C ⊆ W i}

theorem repairs_pointCountable (E W : I → Set X) (N : X → Set (Set X))
    (hE : ∀ i, (E i).Countable) (hN : ∀ x, (N x).Countable)
    (hW : ∀ y, {i | y ∈ W i}.Countable) :
    PointCountable (repairs E W N) := by
  intro y
  have h : (⋃ i ∈ {i | y ∈ W i}, ⋃ x ∈ E i, closure '' N x).Countable :=
    (hW y).biUnion (fun i _ => (hE i).biUnion (fun x _ => (hN x).image closure))
  refine h.mono ?_
  rintro C ⟨hc,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  obtain ⟨x,hx,hC,hsub⟩ := mem_iUnion₂.mp hi
  exact mem_iUnion₂.mpr ⟨i,hsub hy,mem_iUnion₂.mpr ⟨x,hx,hC⟩⟩

theorem local_repair_catches (E W : I → Set X) (N : X → Set (Set X))
    (hW : ∀ i, IsOpen (W i)) (shrink : regularShrink X)
    (i : I) (x : X) (hxE : x ∈ E i) (hxW : x ∈ W i)
    (hLocal : ∀ (g : ℕ → X), Tendsto g atTop (𝓝 x) → ∀ U,
      IsOpen U → x ∈ U → ∃ A ∈ N x, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A)
    (g : ℕ → X) (hg : Tendsto g atTop (𝓝 x))
    (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ A ∈ {C ∈ closure '' N x | C ⊆ W i},
      A ∈ repairs E W N ∧ x ∈ A ∧ A ⊆ U ∧ (∀ n, ∃ m ≥ n, g m ∈ A) := by
  obtain ⟨V,hV,hxV,hVU⟩ := shrink x (U ∩ W i) (hU.inter (hW i)) ⟨hxU,hxW⟩
  obtain ⟨A,hA,hxA,hAV,ht⟩ := hLocal g hg V hV hxV
  let C := closure A
  have hC : C ⊆ U ∩ W i := (closure_mono hAV).trans hVU
  have hm : C ∈ {C ∈ closure '' N x | C ⊆ W i} := ⟨⟨A,hA,rfl⟩,fun y hy => (hC hy).2⟩
  refine ⟨C,hm,mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,hxE,hm⟩⟩,
    subset_closure hxA,fun y hy => (hC hy).1,?_⟩
  intro n
  obtain ⟨m,hm',hgm⟩ := ht n
  exact ⟨m,hm',subset_closure hgm⟩

theorem localized_csStar (B : Set X) (P : Set (Set X)) (hP : KNetwork P)
    (hpc : PointCountable P) (shrink : regularShrink X)
    (hGood : ∀ x ∉ B, {C ∈ closure '' P | x ∈ C}.Countable)
    (E W : I → Set X) (N : X → Set (Set X))
    (hE : ∀ i, (E i).Countable) (hN : ∀ x, (N x).Countable)
    (hW : ∀ i, IsOpen (W i)) (hWpc : ∀ y, {i | y ∈ W i}.Countable)
    (hCov : ∀ x ∈ B, ∃ i, x ∈ E i ∧ x ∈ W i)
    (hLocal : ∀ x ∈ B, ∀ (g : ℕ → X), Tendsto g atTop (𝓝 x) → ∀ U,
      IsOpen U → x ∈ U → ∃ A ∈ N x, x ∈ A ∧ A ⊆ U ∧ ∀ n, ∃ m ≥ n, g m ∈ A) :
    ∃ Q : Set (Set X), PointCountable Q ∧ CSStar Q := by
  refine ⟨(label B P '' (closure '' P)) ∪ repairs E W N,?_,?_⟩
  · intro x
    refine ((pointCountable_by_closure_classes B P hpc hGood x).union
      (repairs_pointCountable E W N hE hN hWpc x)).mono ?_
    rintro C ⟨hc,hx⟩
    exact hc.elim (fun h => Or.inl ⟨h,hx⟩) (fun h => Or.inr ⟨h,hx⟩)
  · intro g x hg U hU hxU
    by_cases hxB : x ∈ B
    · obtain ⟨i,hi,hw⟩ := hCov x hxB
      obtain ⟨A,_,hA,hxA,hAU,hs⟩ :=
        local_repair_catches E W N hW shrink i x hi hw (hLocal x hxB) g hg U hU hxU
      exact ⟨A,Or.inr hA,hxA,hAU,hs⟩
    · obtain ⟨A,hA,hxA,hAU,hs⟩ := grouped_labels_catch_outside B P hP shrink g x hxB hg U hU hxU
      exact ⟨A,Or.inl hA,hxA,hAU,hs⟩

#print axioms original_subset_label
#print axioms label_subset_closed_label
#print axioms label_at_exception
#print axioms pointCountable_by_closure_classes
#print axioms grouped_labels_catch_outside
#print axioms repairs_pointCountable
#print axioms local_repair_catches
#print axioms localized_csStar
end LocalizedClosureRepair
