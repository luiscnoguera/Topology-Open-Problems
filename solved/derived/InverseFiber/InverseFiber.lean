import Mathlib

/-! Countable fiber transfer for P1011(c).
The algebra uses the identities of an inverse semigroup, without
assuming the maximal Clifford subsemigroup contains every maximal group.
The countability hypothesis is on the idempotents themselves, not just
on a dense subset of the semilattice. -/
namespace InverseFiber
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {S : Type u}

def RelSep [TopologicalSpace S] (A : Set S) : Prop :=
  ∃ D : Set S, D ⊆ A ∧ D.Countable ∧ A ⊆ closure D

def HerRelSep [TopologicalSpace S] (A : Set S) : Prop :=
  ∀ B : Set S, B ⊆ A → RelSep B

section General
variable [TopologicalSpace S]
theorem relSep_image {T : Type v} [TopologicalSpace T] (f : S → T)
    (hf : Continuous f) (A : Set S) (h : RelSep A) : RelSep (f '' A) := by
  obtain ⟨D,hDA,hcount,hcl⟩ := h
  refine ⟨f '' D,Set.image_mono hDA,hcount.image f,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact image_closure_subset_closure_image hf ⟨x,hcl hx,rfl⟩

theorem relSep_iUnion {I : Type v} [Countable I] (A : I → Set S)
    (h : ∀ i, RelSep (A i)) : RelSep (⋃ i, A i) := by
  classical
  choose D hDA hcount hcl using h
  refine ⟨⋃ i, D i,?_,Set.countable_iUnion hcount,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,hDA i hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact closure_mono (Set.subset_iUnion D i) (hcl i hi)

theorem herRelSep_image {T : Type v} [TopologicalSpace T] (f : S → T)
    (hf : Continuous f) (A : Set S) (h : HerRelSep A) : HerRelSep (f '' A) := by
  intro B hB
  let P := A ∩ f ⁻¹' B
  have hp : P ⊆ A := Set.inter_subset_left
  have he : f '' P = B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := hB hy
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  rw [← he]
  exact relSep_image f hf P (h P hp)
end General

section Algebra
variable [Semigroup S]
structure InverseData (S : Type u) [Semigroup S] where
  inv : S → S
  invol : ∀ x, inv (inv x)=x
  rev : ∀ x y, inv (x*y)=inv y*inv x
  regular : ∀ x, x*inv x*x=x

def source (D : InverseData S) (x : S) : S := D.inv x*x
def target (D : InverseData S) (x : S) : S := x*D.inv x
def Idem (S : Type u) [Semigroup S] := {e : S // e*e=e}

theorem source_idem (D : InverseData S) (x : S) :
    source D x*source D x=source D x := by
  unfold source
  rw [mul_assoc,← mul_assoc x, D.regular]

theorem target_idem (D : InverseData S) (x : S) :
    target D x*target D x=target D x := by
  unfold target
  rw [← mul_assoc,D.regular]

def targetIndex (D : InverseData S) (x : S) : Idem S := ⟨target D x,target_idem D x⟩
def sourceIndex (D : InverseData S) (x : S) : Idem S := ⟨source D x,source_idem D x⟩

def Fiber (D : InverseData S) (e f : S) : Set S :=
  {x | target D x=e ∧ source D x=f}

theorem regular_right (D : InverseData S) (x : S) : x*(D.inv x*x)=x := by
  rw [← mul_assoc,D.regular]

theorem to_diagonal (D : InverseData S) (a x : S)
    (hx : x ∈ Fiber D (target D a) (source D a)) :
    x*D.inv a ∈ Fiber D (target D a) (target D a) := by
  rcases hx with ⟨hp,hq⟩
  change target D x = target D a at hp
  change source D x = source D a at hq
  refine ⟨?_,?_⟩
  · change target D (x*D.inv a)=target D a
    unfold target at hp ⊢
    unfold source at hq
    calc
      _ = x*(D.inv a*a)*D.inv x := by simp only [D.rev,D.invol,mul_assoc]
      _ = x*(D.inv x*x)*D.inv x := by rw [hq]
      _ = a*D.inv a := by rw [regular_right D x,hp]
  · change source D (x*D.inv a)=target D a
    unfold source at hq ⊢
    unfold target
    calc
      _ = a*(D.inv x*x)*D.inv a := by simp only [D.rev,D.invol,mul_assoc]
      _ = a*(D.inv a*a)*D.inv a := by rw [hq]
      _ = a*D.inv a := by rw [regular_right D a]

theorem from_diagonal (D : InverseData S) (a g : S)
    (hg : g ∈ Fiber D (target D a) (target D a)) :
    g*a ∈ Fiber D (target D a) (source D a) := by
  rcases hg with ⟨hp,hq⟩
  change target D g = target D a at hp
  change source D g = target D a at hq
  refine ⟨?_,?_⟩
  · change target D (g*a)=target D a
    unfold target at hp ⊢
    unfold source target at hq
    calc
      _ = g*(a*D.inv a)*D.inv g := by simp only [D.rev,mul_assoc]
      _ = g*(D.inv g*g)*D.inv g := by rw [hq]
      _ = a*D.inv a := by rw [regular_right D g,hp]
  · change source D (g*a)=source D a
    unfold source at hq ⊢
    unfold target at hq
    calc
      _ = D.inv a*(D.inv g*g)*a := by simp only [D.rev,mul_assoc]
      _ = D.inv a*(a*D.inv a)*a := by rw [hq]
      _ = D.inv a*a := by simp only [mul_assoc,regular_right D a]

theorem fiber_image (D : InverseData S) (a : S) :
    (fun g => g*a) '' Fiber D (target D a) (target D a) =
      Fiber D (target D a) (source D a) := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact from_diagonal D a g hg
  · intro hx
    refine ⟨x*D.inv a,to_diagonal D a x hx,?_⟩
    have hq : D.inv x*x=D.inv a*a := hx.2
    change (x*D.inv a)*a=x
    rw [mul_assoc,← hq,regular_right D x]

theorem fiber_cover (D : InverseData S) :
    (⋃ i : Idem S × Idem S, Fiber D i.1.val i.2.val)=Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    exact Set.mem_iUnion.mpr ⟨(targetIndex D x,sourceIndex D x),rfl,rfl⟩

section Topology
variable [TopologicalSpace S] [ContinuousMul S]

theorem fiber_relSep (D : InverseData S) (e f : S)
    (h : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (Fiber D e f) := by
  by_cases hne : (Fiber D e f).Nonempty
  · obtain ⟨a,ha⟩ := hne
    have he : target D a=e := ha.1
    have hf : source D a=f := ha.2
    rw [← he,← hf,← fiber_image D a]
    exact relSep_image (fun g => g*a) (continuous_id.mul continuous_const) _ (h a)
  · have he : Fiber D e f = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [he]
    exact ⟨∅,Set.Subset.rfl,Set.countable_empty,Set.empty_subset _⟩

theorem fiber_herRelSep (D : InverseData S) (e f : S)
    (h : ∀ a : S, HerRelSep (Fiber D (target D a) (target D a))) :
    HerRelSep (Fiber D e f) := by
  by_cases hne : (Fiber D e f).Nonempty
  · obtain ⟨a,ha⟩ := hne
    have he : target D a=e := ha.1
    have hf : source D a=f := ha.2
    rw [← he,← hf,← fiber_image D a]
    exact herRelSep_image (fun g => g*a) (continuous_id.mul continuous_const) _ (h a)
  · have he : Fiber D e f = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [he]
    intro B hB
    have hb : B = ∅ := Set.eq_empty_of_subset_empty hB
    rw [hb]
    exact ⟨∅,Set.Subset.rfl,Set.countable_empty,Set.empty_subset _⟩

theorem countable_idem_separable [Countable (Idem S)] (D : InverseData S)
    (h : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (Set.univ : Set S) := by
  rw [← fiber_cover D]
  exact relSep_iUnion _ (fun i => fiber_relSep D i.1.val i.2.val h)

theorem countable_idem_hereditary [Countable (Idem S)] (D : InverseData S)
    (h : ∀ a : S, HerRelSep (Fiber D (target D a) (target D a))) :
    HerRelSep (Set.univ : Set S) := by
  intro B _
  let F : Idem S × Idem S → Set S := fun i => B ∩ Fiber D i.1.val i.2.val
  have he : (⋃ i, F i) = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      exact Set.mem_iUnion.mpr ⟨(targetIndex D x,sourceIndex D x),hx,rfl,rfl⟩
  rw [← he]
  exact relSep_iUnion F (fun i => fiber_herRelSep D i.1.val i.2.val h _ Set.inter_subset_right)

end Topology
end Algebra
#print axioms fiber_image
#print axioms countable_idem_separable
#print axioms countable_idem_hereditary
end InverseFiber


namespace InverseFiber
section DenseFibers
variable {S : Type u} [TopologicalSpace S] {T : Type v}

/-- The exact missing global hypothesis for passing separability
from fibers to the whole space. No topology on the index set is needed. -/
def CountableDenseFibers (f : S → T) : Prop :=
  ∃ J : Set T, J.Countable ∧ Dense (f ⁻¹' J)

theorem relSep_iff_countableDenseFibers (f : S → T)
    (h : ∀ t : T, RelSep (f ⁻¹' {t})) :
    RelSep (Set.univ : Set S) ↔ CountableDenseFibers f := by
  constructor
  · rintro ⟨D,_,hc,hd⟩
    refine ⟨f '' D,hc.image f,?_⟩
    intro x
    have hs : D ⊆ f ⁻¹' (f '' D) := by
      intro y hy
      exact ⟨y,hy,rfl⟩
    exact closure_mono hs (hd (Set.mem_univ x))
  · rintro ⟨J,hJ,hd⟩
    letI : Countable J := hJ.to_subtype
    let A : J → Set S := fun t => f ⁻¹' {t.val}
    have he : (⋃ t, A t) = f ⁻¹' J := by
      ext x
      constructor
      · intro hx
        obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
        change f x=t.val at ht
        change f x ∈ J
        rw [ht]
        exact t.property
      · intro hx
        exact Set.mem_iUnion.mpr ⟨⟨f x,hx⟩,rfl⟩
    obtain ⟨D,_,hc,hcl⟩ := relSep_iUnion A (fun t => h t.val)
    rw [he] at hcl
    refine ⟨D,Set.subset_univ _,hc,?_⟩
    intro x _
    exact (closure_minimal hcl isClosed_closure) (hd x)

/-- With an open projection onto a separable index space, a countable
dense collection of fibers follows automatically. -/
theorem openMap_denseFibers [TopologicalSpace T] (f : S → T)
    (hf : IsOpenMap f) (J : Set T) (hJ : J.Countable) (hd : Dense J) :
    CountableDenseFibers f := by
  refine ⟨J,hJ,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨y,hy,hJy⟩ := (mem_closure_iff.mp (hd (f x))) (f '' U) (hf U hU) ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z,hz,hJy⟩

end DenseFibers
#print axioms relSep_iff_countableDenseFibers
#print axioms openMap_denseFibers
end InverseFiber
