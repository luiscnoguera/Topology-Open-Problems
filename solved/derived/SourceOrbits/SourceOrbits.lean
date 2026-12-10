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


namespace InverseFiber
section SourceOrbits
open Set
variable {S : Type u} [Semigroup S]

theorem target_inv (D : InverseData S) (x : S) :
    target D (D.inv x) = source D x := by
  simp only [target,source,D.invol]

theorem source_inv (D : InverseData S) (x : S) :
    source D (D.inv x) = target D x := by
  simp only [target,source,D.invol]

theorem right_group_transport (D : InverseData S) (z g : S)
    (hg : g ∈ Fiber D (source D z) (source D z)) :
    z*g ∈ Fiber D (target D z) (source D z) := by
  have h1 : g * D.inv g = D.inv z * z := hg.1
  have h2 : D.inv g * g = D.inv z * z := hg.2
  refine ⟨?_,?_⟩
  · change (z*g)*D.inv (z*g)=z*D.inv z
    rw [D.rev]
    calc
      _ = z*(g*D.inv g)*D.inv z := by simp only [mul_assoc]
      _ = z*D.inv z := by rw [h1,regular_right D z]
  · change D.inv (z*g)*(z*g)=D.inv z*z
    rw [D.rev]
    calc
      _ = D.inv g*(D.inv z*z)*g := by simp only [mul_assoc]
      _ = D.inv g*(g*D.inv g)*g := by rw [h1]
      _ = D.inv g*g := by rw [mul_assoc,D.regular]
      _ = D.inv z*z := h2

theorem same_fiber_transporter (D : InverseData S) (x y : S)
    (hs : source D x=source D y) (ht : target D x=target D y) :
    ∃ g : S, g ∈ Fiber D (source D x) (source D x) ∧ x*g=y := by
  have hi : D.inv x ∈ Fiber D (target D (D.inv y)) (source D (D.inv y)) := by
    change target D (D.inv x)=target D (D.inv y) ∧
      source D (D.inv x)=source D (D.inv y)
    simpa only [target_inv,source_inv] using And.intro hs ht
  have hg := to_diagonal D (D.inv y) (D.inv x) hi
  have hg' : D.inv x*y ∈ Fiber D (source D x) (source D x) := by
    simpa only [D.invol,target_inv,hs] using hg
  refine ⟨D.inv x*y,hg',?_⟩
  calc
    x*(D.inv x*y) = target D x*y := (mul_assoc _ _ _).symm
    _ = target D y*y := by rw [ht]
    _ = y := D.regular y

section Topology
variable [TopologicalSpace S] [ContinuousMul S] [T2Space S] [CompactSpace S]

/-- Relative openness of the target map on a fixed source fiber.
Right multiplication by a group element transports all members of a fiber.
Compactness makes the target quotient closed. -/
theorem source_orbit_relative_open (D : InverseData S) (hc : Continuous D.inv)
    (e : S) (U : Set S) (hU : IsOpen U) :
    ∃ V : Set S, IsOpen V ∧
      V ∩ (target D '' {x | source D x=e}) =
        target D '' (U ∩ {x | source D x=e}) := by
  let A : Set S := {x | source D x=e}
  let W : Set S := {x | target D x ∈ target D '' (U∩A)}
  have hs : Continuous (source D) := hc.mul continuous_id
  have ht : Continuous (target D) := continuous_id.mul hc
  have hA : IsClosed A := isClosed_eq hs continuous_const
  have hloc : ∀ x ∈ A, x∈W → ∃ V : Set S, IsOpen V ∧ x∈V ∧ V∩A ⊆ W := by
    intro x hx hxW
    obtain ⟨y,hy,hyx⟩ := hxW
    have hxs : source D x=e := hx
    have hys : source D y=e := hy.2
    obtain ⟨g,hg,hxy⟩ := same_fiber_transporter D x y (hxs.trans hys.symm) hyx.symm
    let V : Set S := (fun z => z*g) ⁻¹' U
    refine ⟨V,hU.preimage (continuous_id.mul continuous_const),?_,?_⟩
    · change x*g ∈ U
      rw [hxy]
      exact hy.1
    · intro z hz
      have hzs : source D z=e := hz.2
      have hg' : g ∈ Fiber D (source D z) (source D z) := by
        rw [hxs] at hg
        rwa [hzs]
      have hzg := right_group_transport D z g hg'
      have hzgT : target D (z*g)=target D z := hzg.1
      have hzgS : source D (z*g)=source D z := hzg.2
      exact ⟨z*g,⟨hz.1,hzgS.trans hzs⟩,hzgT⟩
  have hbad : IsClosed (A \ W) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases ha : x∈A
    · have hw : x∈W := by
        by_contra h
        exact hx ⟨ha,h⟩
      obtain ⟨V,hV,hxV,hsub⟩ := hloc x ha hw
      apply Filter.mem_of_superset (hV.mem_nhds hxV)
      intro z hz hbad
      exact hbad.2 (hsub ⟨hz,hbad.1⟩)
    · apply Filter.mem_of_superset (hA.isOpen_compl.mem_nhds ha)
      intro z hz hbad
      exact hz hbad.1
  let V : Set S := (target D '' (A \ W))ᶜ
  refine ⟨V,(hbad.isCompact.image ht).isClosed.isOpen_compl,?_⟩
  change V ∩ target D '' A = target D '' (U∩A)
  ext t
  constructor
  · rintro ⟨htV,x,hx,rfl⟩
    by_contra h
    exact htV ⟨x,⟨hx,h⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,⟨x,hx.2,rfl⟩⟩
    rintro ⟨z,hz,he⟩
    exact hz.2 ⟨x,hx,he.symm⟩

/-- Fixed source fibers are separable when the target orbit and
maximal groups are separable. No openness of the full pair map is assumed. -/
theorem source_orbit_separable (D : InverseData S) (hc : Continuous D.inv)
    (e : S) (hOrbit : RelSep (target D '' {x | source D x=e}))
    (hGroup : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep {x | source D x=e} := by
  obtain ⟨J,hJsub,hJcount,hJcl⟩ := hOrbit
  letI : Countable J := hJcount.to_subtype
  let F : J → Set S := fun t => Fiber D t.val e
  obtain ⟨K,hKsub,hKcount,hKcl⟩ :=
    relSep_iUnion F (fun t => fiber_relSep D t.val e hGroup)
  refine ⟨K,?_,hKcount,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hKsub hx)
    exact ht.2
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨V,hV,hEq⟩ := source_orbit_relative_open D hc e U hU
    have hxIm : target D x ∈ target D '' (U∩{z | source D z=e}) :=
      ⟨x,⟨hxU,hx⟩,rfl⟩
    rw [← hEq] at hxIm
    obtain ⟨t,htV,htJ⟩ := mem_closure_iff.mp
      (hJcl hxIm.2) V hV hxIm.1
    have htIm : t ∈ target D '' (U∩{z | source D z=e}) := by
      rw [← hEq]
      exact ⟨htV,hJsub htJ⟩
    obtain ⟨z,hz,hzt⟩ := htIm
    have hzcl : z∈closure K :=
      hKcl (mem_iUnion.mpr ⟨⟨t,htJ⟩,hzt,hz.2⟩)
    exact mem_closure_iff.mp hzcl U hU hz.1

omit [T2Space S] [CompactSpace S] in
/-- Lower witnesses in a countable set of idempotents yield dense
source fibers, via multiplication on the right. -/
theorem dense_source_from_lower (D : InverseData S) (J : Set S)
    (h : ∀ x : S, source D x ∈ closure
      {e | e∈J ∧ D.inv e=e ∧ e*e=e ∧ source D x*e=e}) :
    Dense (source D ⁻¹' J) := by
  intro x
  let A : Set S := {e | e∈J ∧ D.inv e=e ∧ e*e=e ∧ source D x*e=e}
  have hx : x∈closure ((fun e => x*e) '' A) :=
    image_closure_subset_closure_image (continuous_const.mul continuous_id)
      ⟨source D x,h x,regular_right D x⟩
  apply closure_mono _ hx
  rintro z ⟨e,he,rfl⟩
  change source D (x*e)∈J
  have heq : source D (x*e)=e := by
    change D.inv (x*e)*(x*e)=e
    rw [D.rev,he.2.1]
    calc
      _ = e*(source D x*e) := by simp only [source,mul_assoc]
      _ = e := by rw [he.2.2.2,he.2.2.1]
  rw [heq]
  exact he.1

theorem separable_of_lower_source (D : InverseData S) (hc : Continuous D.inv)
    (J : Set S) (hJ : J.Countable)
    (h : ∀ x : S, source D x ∈ closure
      {e | e∈J ∧ D.inv e=e ∧ e*e=e ∧ source D x*e=e})
    (hOrbit : ∀ e : S, RelSep (target D '' {x | source D x=e}))
    (hGroup : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (univ : Set S) := by
  apply (relSep_iff_countableDenseFibers (source D) _).mpr
  · exact ⟨J,hJ,dense_source_from_lower D J h⟩
  · intro e
    exact source_orbit_separable D hc e (hOrbit e) hGroup

end Topology
end SourceOrbits
#print axioms right_group_transport
#print axioms same_fiber_transporter
#print axioms source_orbit_relative_open
#print axioms source_orbit_separable
#print axioms dense_source_from_lower
#print axioms separable_of_lower_source
end InverseFiber


/-! Obstruction to the lower-witness route. A countable lower-dense
family cannot meet uncountably many isolated-from-below atoms. -/
namespace LowerWitnessObstruction
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {I : Type u} {E : Type v} [TopologicalSpace E] [Preorder E]

theorem atom_obstruction (a : I → E) (ha : Function.Injective a)
    (hiso : ∀ i : I, ∃ U : Set E, IsOpen U ∧ a i ∈ U ∧
      ∀ x ∈ U, x ≤ a i → x = a i)
    (J : Set E) (hJ : J.Countable)
    (hLower : ∀ x : E, x ∈ closure {y | y ∈ J ∧ y ≤ x}) :
    Countable I := by
  have hj (i : I) : a i ∈ J := by
    obtain ⟨U,hU,haU,hu⟩ := hiso i
    obtain ⟨x,hx,hxJ⟩ := mem_closure_iff.mp (hLower (a i)) U hU haU
    exact (hu x hx hxJ.2) ▸ hxJ.1
  let f : I → J := fun i => ⟨a i,hj i⟩
  letI : Countable J := hJ.to_subtype
  exact (show Function.Injective f from fun i j h => ha (congrArg Subtype.val h)).countable

/-- Unit coordinate vectors in the product of real lines are isolated
from below inside their principal lower cones only after restricting to
binary values. Model that restriction explicitly. -/
abbrev BinaryCube (I : Type u) := {f : I → ℝ // ∀ i, f i = 0 ∨ f i = 1}

noncomputable def atom (i : I) : BinaryCube I := by
  classical
  exact ⟨fun j => if j=i then 1 else 0,fun j => by by_cases h : j=i <;> simp [h]⟩

theorem atom_inj : Function.Injective (atom : I → BinaryCube I) := by
  classical
  intro i j h
  by_contra hn
  have he := congrArg (fun f : BinaryCube I => f.val i) h
  simp [atom,hn] at he

theorem binary_cube_no_lower_countable (hI : ¬ Countable I)
    (J : Set (BinaryCube I)) (hJ : J.Countable) :
    ¬ ∀ x : BinaryCube I, x ∈ closure {y | y ∈ J ∧ y ≤ x} := by
  classical
  intro h
  apply hI
  apply atom_obstruction atom atom_inj _ J hJ h
  intro i
  let U : Set (BinaryCube I) := {f | (0:ℝ) < f.val i}
  refine ⟨U,isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val),?_,?_⟩
  · simp [U,atom]
  · intro x hx hle
    apply Subtype.ext
    funext j
    by_cases hj : j=i
    · subst j
      have hxpos : 0 < x.val i := hx
      rcases x.property i with he | he
      · linarith
      · simpa [atom] using he
    · have hzero : x.val j ≤ 0 := by
        have hh : x.val j ≤ (atom i).val j := hle j
        simpa [atom,hj] using hh
      rcases x.property j with he | he
      · simpa [atom,hj] using he
      · linarith

#print axioms atom_obstruction
#print axioms binary_cube_no_lower_countable
end LowerWitnessObstruction


namespace LowerCertificate
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u
variable {E : Type u} [TopologicalSpace E] [SemilatticeInf E]

/-- Compact nonempty meet-closed sets have a minimum, by finite
intersection of the closed principal lower cones. -/
theorem compact_meet_min (K : Set E) (hK : IsCompact K) (hne : K.Nonempty)
    (hmeet : ∀ x∈K, ∀ y∈K, x ⊓ y ∈ K)
    (hclosed : ∀ x : E, IsClosed (Iic x)) :
    ∃ m∈K, ∀ x∈K, m ≤ x := by
  classical
  by_contra hn
  have hcover : K ⊆ ⋃ x : K, (Iic x.val)ᶜ := by
    intro m hm
    by_contra hnot
    apply hn
    refine ⟨m,hm,?_⟩
    intro x hx
    by_contra hle
    exact hnot (mem_iUnion.mpr ⟨⟨x,hx⟩,hle⟩)
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover
    (fun x : K => (Iic x.val)ᶜ) (fun x => (hclosed x.val).isOpen_compl) hcover
  have hw (s : Finset K) : ∃ m∈K, ∀ x∈s, m ≤ x.val := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨m,hm⟩ := hne
      exact ⟨m,hm,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨m,hm,hml⟩ := ih
      refine ⟨a.val ⊓ m,hmeet _ a.property _ hm,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hs
      · subst x
        exact inf_le_left
      · exact inf_le_right.trans (hml x hs)
  obtain ⟨m,hm,hl⟩ := hw t
  obtain ⟨x,hx⟩ := mem_iUnion.mp (ht hm)
  obtain ⟨hxt,hnle⟩ := mem_iUnion.mp hx
  exact hnle (hl x hxt)

/-- Countable local lower witnesses follow from a second-countable
base and compact meet certificates inside every neighborhood.
The latter are supplied by compact Hausdorff Lawson semilattices. -/
theorem countable_lower_of_local_compact [SecondCountableTopology E]
    (hclosed : ∀ x : E, IsClosed (Iic x))
    (hlocal : ∀ x : E, ∀ U : Set E, IsOpen U → x∈U →
      ∃ V K : Set E, IsOpen V ∧ x∈V ∧ V⊆K ∧ K⊆U ∧
        IsCompact K ∧ ∀ a∈K, ∀ b∈K, a ⊓ b ∈ K) :
    ∃ J : Set E, J.Countable ∧ ∀ x : E, x∈closure {y | y∈J ∧ y≤x} := by
  classical
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis E
  have hw (U : B) (x : U.val) : ∃ V : Set E, ∃ m : E,
      IsOpen V ∧ x.val∈V ∧ m∈U.val ∧ ∀ y∈V, m≤y := by
    obtain ⟨V,K,hV,hx,hVK,hKU,hK,hmeet⟩ :=
      hlocal x.val U.val (hb.isOpen U.property) x.property
    obtain ⟨m,hm,hmin⟩ := compact_meet_min K hK ⟨x.val,hVK hx⟩ hmeet hclosed
    exact ⟨V,m,hV,hx,hKU hm,fun y hy => hmin y (hVK hy)⟩
  choose V m hV hx hm hmin using hw
  have hcompress (U : B) : ∃ A : Set U.val, A.Countable ∧
      (⋃ x∈A, V U x) = ⋃ x : U.val, V U x :=
    isOpen_iUnion_countable (V U) (hV U)
  choose A hA hEq using hcompress
  let J : Set E := ⋃ U : B, m U '' A U
  letI : Countable B := hB.to_subtype
  have hJ : J.Countable := Set.countable_iUnion (fun U : B => (hA U).image (m U))
  refine ⟨J,hJ,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro O hO hxO
  obtain ⟨U,hUB,hxU,hUO⟩ := hb.exists_subset_of_mem_open hxO hO
  let u : B := ⟨U,hUB⟩
  let a : u.val := ⟨x,hxU⟩
  have hmem : x∈⋃ y : u.val, V u y := mem_iUnion.mpr ⟨a,hx u a⟩
  rw [← hEq u] at hmem
  obtain ⟨y,hy⟩ := mem_iUnion.mp hmem
  obtain ⟨hyA,hyV⟩ := mem_iUnion.mp hy
  refine ⟨m u y,hUO (hm u y),?_,hmin u y x hyV⟩
  exact mem_iUnion.mpr ⟨u,⟨y,hyA,rfl⟩⟩

#print axioms compact_meet_min
#print axioms countable_lower_of_local_compact
end LowerCertificate


namespace InverseFiber
section IdealCompression
open Set Topology
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

/-- Countable compression by right translations, without requiring
the parameter to lie below the source of the element. -/
theorem dense_right_ideals (D : InverseData S) (J : Set S)
    (hJ : ∀ x : S, source D x ∈ closure J) :
    Dense (⋃ d : J, (fun x : S => x*d.val) '' (univ : Set S)) := by
  intro x
  have hx : x ∈ closure ((fun d : S => x*d) '' J) :=
    image_closure_subset_closure_image (continuous_const.mul continuous_id)
      ⟨source D x,hJ x,regular_right D x⟩
  apply closure_mono _ hx
  rintro z ⟨d,hd,rfl⟩
  exact mem_iUnion.mpr ⟨⟨d,hd⟩,x,mem_univ _,rfl⟩

/-- Exact separability reduction to countably many principal right
translation images. The backward implication uses dense observations;
the forward implication uses continuity. -/
theorem separable_iff_translation_images (D : InverseData S)
    (J : Set S) (hcount : J.Countable)
    (hJ : ∀ x : S, source D x ∈ closure J) :
    RelSep (univ : Set S) ↔
      ∀ d ∈ J, RelSep ((fun x : S => x*d) '' (univ : Set S)) := by
  constructor
  · intro h d _
    exact relSep_image (fun x => x*d) (continuous_id.mul continuous_const) _ h
  · intro h
    letI : Countable J := hcount.to_subtype
    let F : J → Set S := fun d => (fun x : S => x*d.val) '' (univ : Set S)
    obtain ⟨W,_,hW,hcl⟩ := relSep_iUnion F (fun d => h d.val d.property)
    refine ⟨W,subset_univ _,hW,?_⟩
    intro x _
    exact (closure_minimal hcl isClosed_closure) (dense_right_ideals D J hJ x)

end IdealCompression
#print axioms dense_right_ideals
#print axioms separable_iff_translation_images
end InverseFiber


namespace LowerCertificate
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u
variable {E : Type u} [TopologicalSpace E] [SemilatticeInf E]

/-- Closing a meet-closed subset preserves its algebraic structure. -/
theorem meet_closed_closure
    (hc : Continuous (fun p : E × E => p.1 ⊓ p.2))
    (A : Set E) (hA : ∀ x∈A, ∀ y∈A, x ⊓ y ∈ A) :
    ∀ x∈closure A, ∀ y∈closure A, x ⊓ y ∈ closure A := by
  intro x hx y hy
  have hleft (a : E) (ha : a∈A) : a ⊓ y ∈ closure A := by
    have hcont : Continuous (fun b : E => a ⊓ b) :=
      hc.comp (continuous_const.prodMk continuous_id)
    have hsub : A ⊆ (fun b : E => a ⊓ b) ⁻¹' closure A :=
      fun b hb => subset_closure (hA a ha b hb)
    exact closure_minimal hsub (isClosed_closure.preimage hcont) hy
  have hcont : Continuous (fun a : E => a ⊓ y) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact closure_minimal (fun a ha => hleft a ha)
    (isClosed_closure.preimage hcont) hx

theorem closed_lower_cone [T2Space E]
    (hc : Continuous (fun p : E × E => p.1 ⊓ p.2)) (e : E) :
    IsClosed (Iic e) := by
  have hcont : Continuous (fun x : E => x ⊓ e) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have he : Iic e = {x | x ⊓ e = x} := by
    ext x
    exact inf_eq_left.symm
  rw [he]
  exact isClosed_eq hcont continuous_id

/-- Explicit Lawson local basis, regular shrinking and compactness
give the previously isolated compact local certificate hypothesis. -/
theorem countable_lower_of_lawson [T2Space E] [CompactSpace E]
    [SecondCountableTopology E]
    (hc : Continuous (fun p : E × E => p.1 ⊓ p.2))
    (hlaw : ∀ x : E, ∀ U : Set E, IsOpen U → x∈U →
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ V⊆U ∧
        ∀ a∈V, ∀ b∈V, a ⊓ b ∈ V)
    (hshrink : ∀ x : E, ∀ U : Set E, IsOpen U → x∈U →
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ closure V⊆U) :
    ∃ J : Set E, J.Countable ∧ ∀ x : E, x∈closure {y | y∈J ∧ y≤x} := by
  apply countable_lower_of_local_compact (closed_lower_cone hc)
  intro x U hU hx
  obtain ⟨W,hW,hxW,hclW⟩ := hshrink x U hU hx
  obtain ⟨V,hV,hxV,hVW,hmeet⟩ := hlaw x W hW hxW
  exact ⟨V,closure V,hV,hxV,subset_closure,
    (closure_mono hVW).trans hclW,isClosed_closure.isCompact,
    meet_closed_closure hc V hmeet⟩

#print axioms meet_closed_closure
#print axioms closed_lower_cone
#print axioms countable_lower_of_lawson
end LowerCertificate

namespace InverseFiber
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
section TransferFromModel
universe u w
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]
variable {E : Type w} [TopologicalSpace E] [SemilatticeInf E]

/-- The transfer does not depend on a chosen implementation of the
idempotent semilattice. A continuous meet-compatible model suffices. -/
theorem separable_of_model_lower (D : InverseData S) (hc : Continuous D.inv)
    (i : E → S) (hi : Continuous i)
    (hfix : ∀ e : E, D.inv (i e)=i e)
    (hprod : ∀ e f : E, i (e ⊓ f)=i e*i f)
    (hs : ∀ x : S, ∃ e : E, i e=source D x)
    (J : Set E) (hJ : J.Countable)
    (hLower : ∀ e : E, e∈closure {f | f∈J ∧ f≤e})
    (hOrbit : ∀ e : S, RelSep (target D '' {x | source D x=e}))
    (hGroup : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (univ : Set S) := by
  apply separable_of_lower_source D hc (i '' J) (hJ.image i) _ hOrbit hGroup
  intro x
  obtain ⟨e,he⟩ := hs x
  rw [← he]
  have hcl : i e∈closure (i '' {f | f∈J ∧ f≤e}) :=
    image_closure_subset_closure_image hi ⟨e,hLower e,rfl⟩
  apply closure_mono _ hcl
  rintro z ⟨f,hf,rfl⟩
  refine ⟨⟨f,hf.1,rfl⟩,hfix f,?_,?_⟩
  · rw [← hprod,inf_idem]
  · rw [← hprod,inf_eq_right.mpr hf.2]

omit [Semigroup S] [TopologicalSpace S] [ContinuousMul S] [T2Space S] [CompactSpace S] [SemilatticeInf E] in
/-- Every subset of a second-countable space has a countable dense
subset relative to itself, using basis traces. -/
theorem model_relSep [SecondCountableTopology E] (A : Set E) : RelSep A := by
  classical
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis E
  let C : Set (Set E) := {U | U∈B ∧ (U∩A).Nonempty}
  have hC : C.Countable := hB.mono (fun _ h => h.1)
  have hw (U : C) : ∃ x : E, x∈U.val ∧ x∈A := U.property.2
  choose d hdU hdA using hw
  letI : Countable C := hC.to_subtype
  let W : Set E := range d
  refine ⟨W,?_,Set.countable_range d,?_⟩
  · rintro x ⟨j,rfl⟩
    exact hdA j
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨V,hVB,hxV,hVU⟩ := hb.exists_subset_of_mem_open hxU hU
    let j : C := ⟨V,hVB,⟨x,hxV,hx⟩⟩
    exact ⟨d j,hVU (hdU j),⟨j,rfl⟩⟩

omit [ContinuousMul S] [T2Space S] [CompactSpace S] [SemilatticeInf E] in
/-- Target orbits need not be assumed separable if all source
idempotents are continuously parametrized by a second-countable model. -/
theorem orbit_relSep_of_model [SecondCountableTopology E]
    (D : InverseData S) (i : E → S) (hi : Continuous i)
    (hs : ∀ x : S, ∃ e : E, i e=source D x) (e : S) :
    RelSep (target D '' {x | source D x=e}) := by
  let A : Set S := target D '' {x | source D x=e}
  have he : i '' (i ⁻¹' A) = A := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨f,hf⟩ := hs (D.inv x)
      rw [source_inv] at hf
      refine ⟨f,?_,hf⟩
      change i f ∈ A
      rw [hf]
      exact ⟨x,hx,rfl⟩
  change RelSep A
  rw [← he]
  exact relSep_image i hi _ (model_relSep _)

end TransferFromModel
#print axioms separable_of_model_lower
#print axioms model_relSep
#print axioms orbit_relSep_of_model
end InverseFiber


namespace InverseFiber
open Set Topology
section LawsonIntegration
universe u w
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]
variable {E : Type w} [TopologicalSpace E] [SemilatticeInf E]
variable [T2Space E] [CompactSpace E] [SecondCountableTopology E]

/-- Compact second-countable Lawson idempotent model and separable
maximal groups imply separability of the compact inverse semigroup. -/
theorem separable_of_lawson_model (D : InverseData S) (hc : Continuous D.inv)
    (i : E → S) (hi : Continuous i)
    (hfix : ∀ e : E, D.inv (i e)=i e)
    (hprod : ∀ e f : E, i (e ⊓ f)=i e*i f)
    (hs : ∀ x : S, ∃ e : E, i e=source D x)
    (hm : Continuous (fun p : E × E => p.1 ⊓ p.2))
    (hlaw : ∀ x : E, ∀ U : Set E, IsOpen U → x∈U →
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ V⊆U ∧
        ∀ a∈V, ∀ b∈V, a ⊓ b ∈ V)
    (hGroup : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (univ : Set S) := by
  have hshrink (x : E) (U : Set E) (hU : IsOpen U) (hx : x∈U) :
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ closure V⊆U := by
    obtain ⟨V,hV,hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
    exact ⟨V,hV.2,hV.1,hsub⟩
  obtain ⟨J,hJ,hLower⟩ := LowerCertificate.countable_lower_of_lawson hm hlaw hshrink
  exact separable_of_model_lower D hc i hi hfix hprod hs J hJ hLower
    (orbit_relSep_of_model D i hi hs) hGroup

end LawsonIntegration
#print axioms separable_of_lawson_model
end InverseFiber


namespace InverseFiber
open Set Topology
set_option autoImplicit false
set_option warningAsError true
section ConcreteIdempotents
universe u
variable {S : Type u} [Semigroup S]

def idemMul (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (e f : Idem S) : Idem S :=
  ⟨e.val*f.val,by
    calc
      (e.val*f.val)*(e.val*f.val) = e.val*(f.val*e.val)*f.val := by simp only [mul_assoc]
      _ = e.val*(e.val*f.val)*f.val := by rw [hcomm f e]
      _ = (e.val*e.val)*(f.val*f.val) := by simp only [mul_assoc]
      _ = e.val*f.val := by rw [e.property,f.property]⟩

def idemSemilattice (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) :
    SemilatticeInf (Idem S) := by
  letI : Min (Idem S) := ⟨idemMul hcomm⟩
  apply SemilatticeInf.mk'
  · intro e f
    apply Subtype.ext
    exact hcomm e f
  · intro e f g
    apply Subtype.ext
    exact mul_assoc e.val f.val g.val
  · intro e
    apply Subtype.ext
    exact e.property

theorem inv_idem_fixed (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) (e : Idem S) :
    D.inv e.val=e.val := by
  have hInv : D.inv e.val*D.inv e.val=D.inv e.val := by
    rw [← D.rev,e.property]
  let f : Idem S := ⟨D.inv e.val,hInv⟩
  have hef : e.val*D.inv e.val=D.inv e.val*e.val := hcomm e f
  have h1 : e.val*D.inv e.val=e.val := by
    calc
      _ = e.val*(e.val*D.inv e.val) := by rw [← mul_assoc,e.property]
      _ = e.val*(D.inv e.val*e.val) := by rw [hef]
      _ = e.val := regular_right D e.val
  have h2 : e.val*D.inv e.val=D.inv e.val := by
    calc
      _ = D.inv e.val*e.val := hef
      _ = D.inv e.val*(D.inv e.val*e.val) := by rw [← mul_assoc,hInv]
      _ = D.inv e.val*(e.val*D.inv e.val) := by rw [← hef]
      _ = D.inv e.val := by simpa only [D.invol] using regular_right D (D.inv e.val)
  exact h2.symm.trans h1

variable [TopologicalSpace S]

instance idemTopology : TopologicalSpace (Idem S) :=
  inferInstanceAs (TopologicalSpace {e : S // e*e=e})

theorem idem_val_continuous : Continuous (fun e : Idem S => e.val) :=
  continuous_subtype_val

variable [ContinuousMul S] [T2Space S] [CompactSpace S]

/-- The actual idempotent space is compact as a closed subtype. -/
theorem idem_compact : CompactSpace (Idem S) := by
  have hclosed : IsClosed {e : S | e*e=e} :=
    isClosed_eq (continuous_id.mul continuous_id) continuous_id
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- The concrete metrizable-idempotent Lawson case of P1011(c).
Commuting idempotents are the standard inverse-semigroup law. -/
theorem separable_of_lawson_idem (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)]
    (hlaw : ∀ e : Idem S, ∀ U : Set (Idem S), IsOpen U → e∈U →
      ∃ V : Set (Idem S), IsOpen V ∧ e∈V ∧ V⊆U ∧
        ∀ a∈V, ∀ b∈V, idemMul hcomm a b ∈ V)
    (hGroup : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (univ : Set S) := by
  letI : SemilatticeInf (Idem S) := idemSemilattice hcomm
  letI : CompactSpace (Idem S) := idem_compact
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  have hm : Continuous (fun p : Idem S × Idem S => p.1 ⊓ p.2) := by
    change Continuous (fun p : Idem S × Idem S => idemMul hcomm p.1 p.2)
    exact ((idem_val_continuous.comp continuous_fst).mul
      (idem_val_continuous.comp continuous_snd)).subtype_mk _
  exact separable_of_lawson_model D hc (fun e : Idem S => e.val)
    idem_val_continuous (inv_idem_fixed D hcomm) (fun _ _ => rfl)
    (fun x => ⟨sourceIndex D x,rfl⟩) hm hlaw hGroup

end ConcreteIdempotents
#print axioms inv_idem_fixed
#print axioms idem_compact
#print axioms separable_of_lawson_idem
end InverseFiber


namespace InverseFiber
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u

/-- Indexed version of relative cellularity. The index universe matches
the ambient universe, hence includes the type of all open-set families. -/
def RelCCC {S : Type u} [TopologicalSpace S] (A : Set S) : Prop :=
  ∀ (I : Type u) (U : I → Set S), (∀ i, IsOpen (U i)) →
    (∀ i, (U i ∩ A).Nonempty) →
    (∀ i j, i ≠ j → Disjoint (U i ∩ A) (U j ∩ A)) → Countable I

section General
variable {S : Type u} [TopologicalSpace S]

/-- Continuous images preserve cellularity, even for relative subsets. -/
theorem relCCC_image (f : S → S) (hf : Continuous f) (A : Set S)
    (hA : RelCCC A) : RelCCC (f '' A) := by
  intro I U ho hn hd
  apply hA I (fun i => f ⁻¹' U i) (fun i => (ho i).preimage hf)
  · intro i
    obtain ⟨y,hy,hyA⟩ := hn i
    obtain ⟨x,hx,rfl⟩ := hyA
    exact ⟨x,hy,hx⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hd i j hij) ⟨hx.1,x,hx.2,rfl⟩ ⟨hy.1,x,hy.2,rfl⟩

/-- A countable family of CCC traces dense in A suffices. -/
theorem relCCC_dense_traces {J : Type u} [Countable J] (A : Set S)
    (B : J → Set S) (hsub : ∀ j, B j ⊆ A)
    (hdense : A ⊆ closure (⋃ j, B j)) (hB : ∀ j, RelCCC (B j)) :
    RelCCC A := by
  classical
  intro I U ho hn hd
  let C (j : J) : Set I := {i | (U i ∩ B j).Nonempty}
  have hc (j : J) : (C j).Countable := by
    have h : Countable (C j) := by
      apply hB j (C j) (fun i => U i.val) (fun i => ho i.val)
      · intro i
        exact i.property
      · intro i k hik
        have hne : i.val ≠ k.val := fun h => hik (Subtype.ext h)
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact Set.disjoint_left.mp (hd _ _ hne) ⟨hx.1,hsub j hx.2⟩ ⟨hy.1,hsub j hy.2⟩
    letI : Countable (C j) := h
    exact Set.to_countable _
  have hall : (univ : Set I) ⊆ ⋃ j, C j := by
    intro i _
    obtain ⟨x,hx,hxA⟩ := hn i
    obtain ⟨y,hy,hyB⟩ := mem_closure_iff.mp (hdense hxA) (U i) (ho i) hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyB
    exact mem_iUnion.mpr ⟨j,y,hy,hj⟩
  letI : Countable (univ : Set I) := ((Set.countable_iUnion hc).mono hall).to_subtype
  exact (show Function.Injective (fun i : I => (⟨i,mem_univ i⟩ : (univ : Set I))) from
      fun i j he => congrArg Subtype.val he).countable

end General

section Algebra
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

theorem fiber_relCCC (D : InverseData S) (e f : S)
    (h : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (Fiber D e f) := by
  by_cases hn : (Fiber D e f).Nonempty
  · obtain ⟨a,ha⟩ := hn
    have he : target D a=e := ha.1
    have hf : source D a=f := ha.2
    rw [← he,← hf,← fiber_image D a]
    exact relCCC_image (fun g => g*a) (continuous_id.mul continuous_const) _ (h a)
  · intro I U _ hne _
    have hI : IsEmpty I := ⟨fun i => by
      obtain ⟨x,_,hx⟩ := hne i
      exact hn ⟨x,hx⟩⟩
    letI := hI
    infer_instance

variable [T2Space S] [CompactSpace S]

/-- Fixed source projection needs only CCC fibers, not separable groups.
The already-proved relative openness yields dense countably many fibers. -/
theorem source_orbit_relCCC (D : InverseData S) (hc : Continuous D.inv)
    (e : S) (hOrbit : RelSep (target D '' {x | source D x=e}))
    (hGroup : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC {x | source D x=e} := by
  obtain ⟨J,hJsub,hJcount,hJcl⟩ := hOrbit
  letI : Countable J := hJcount.to_subtype
  let F : J → Set S := fun t => Fiber D t.val e
  apply relCCC_dense_traces _ F (fun _ _ hx => hx.2) _ (fun t => fiber_relCCC D t.val e hGroup)
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨V,hV,hEq⟩ := source_orbit_relative_open D hc e U hU
  have hxIm : target D x ∈ target D '' (U∩{z | source D z=e}) :=
    ⟨x,⟨hxU,hx⟩,rfl⟩
  rw [← hEq] at hxIm
  obtain ⟨t,htV,htJ⟩ := mem_closure_iff.mp (hJcl hxIm.2) V hV hxIm.1
  have htIm : t ∈ target D '' (U∩{z | source D z=e}) := by
    rw [← hEq]
    exact ⟨htV,hJsub htJ⟩
  obtain ⟨z,hz,hzt⟩ := htIm
  exact ⟨z,hz.1,mem_iUnion.mpr ⟨⟨t,htJ⟩,hzt,hz.2⟩⟩

theorem relCCC_of_lower_source (D : InverseData S) (hc : Continuous D.inv)
    (J : Set S) (hJ : J.Countable)
    (h : ∀ x : S, source D x ∈ closure
      {e | e∈J ∧ D.inv e=e ∧ e*e=e ∧ source D x*e=e})
    (hOrbit : ∀ e : S, RelSep (target D '' {x | source D x=e}))
    (hGroup : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (univ : Set S) := by
  letI : Countable J := hJ.to_subtype
  let F : J → Set S := fun e => {x | source D x=e.val}
  apply relCCC_dense_traces _ F (fun _ => subset_univ _) _ (fun e => source_orbit_relCCC D hc e.val (hOrbit e.val) hGroup)
  have hEq : (⋃ e : J, F e) = source D ⁻¹' J := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he⟩ := mem_iUnion.mp hx
      change source D x ∈ J
      rw [show source D x=e.val from he]
      exact e.property
    · intro hx
      exact mem_iUnion.mpr ⟨⟨source D x,hx⟩,rfl⟩
  rw [hEq]
  intro x _
  exact dense_source_from_lower D J h x

end Algebra
#print axioms relCCC_dense_traces
#print axioms fiber_relCCC
#print axioms source_orbit_relCCC
#print axioms relCCC_of_lower_source
end InverseFiber


namespace InverseFiber
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u w
section Model
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]
variable {E : Type w} [TopologicalSpace E] [SemilatticeInf E]
variable [T2Space E] [CompactSpace E] [SecondCountableTopology E]

/-- In the compact second-countable Lawson case, no separability
of maximal groups is needed for the cellularity conclusion. -/
theorem relCCC_of_lawson_model (D : InverseData S) (hc : Continuous D.inv)
    (i : E → S) (hi : Continuous i)
    (hfix : ∀ e : E, D.inv (i e)=i e)
    (hprod : ∀ e f : E, i (e ⊓ f)=i e*i f)
    (hs : ∀ x : S, ∃ e : E, i e=source D x)
    (hm : Continuous (fun p : E × E => p.1 ⊓ p.2))
    (hlaw : ∀ x : E, ∀ U : Set E, IsOpen U → x∈U →
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ V⊆U ∧
        ∀ a∈V, ∀ b∈V, a ⊓ b ∈ V)
    (hGroup : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (univ : Set S) := by
  have hshrink (x : E) (U : Set E) (hU : IsOpen U) (hx : x∈U) :
      ∃ V : Set E, IsOpen V ∧ x∈V ∧ closure V⊆U := by
    obtain ⟨V,hV,hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
    exact ⟨V,hV.2,hV.1,hsub⟩
  obtain ⟨J,hJ,hLower⟩ := LowerCertificate.countable_lower_of_lawson hm hlaw hshrink
  apply relCCC_of_lower_source D hc (i '' J) (hJ.image i) _
    (orbit_relSep_of_model D i hi hs) hGroup
  intro x
  obtain ⟨e,he⟩ := hs x
  rw [← he]
  have hcl : i e∈closure (i '' {f | f∈J ∧ f≤e}) :=
    image_closure_subset_closure_image hi ⟨e,hLower e,rfl⟩
  apply closure_mono _ hcl
  rintro z ⟨f,hf,rfl⟩
  refine ⟨⟨f,hf.1,rfl⟩,hfix f,?_,?_⟩
  · rw [← hprod,inf_idem]
  · rw [← hprod,inf_eq_right.mpr hf.2]

end Model
section Concrete
variable {S : Type u} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]

theorem P1011b_lawson (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)]
    (hlaw : ∀ e : Idem S, ∀ U : Set (Idem S), IsOpen U → e∈U →
      ∃ V : Set (Idem S), IsOpen V ∧ e∈V ∧ V⊆U ∧
        ∀ a∈V, ∀ b∈V, idemMul hcomm a b ∈ V)
    (hGroup : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (univ : Set S) := by
  letI : SemilatticeInf (Idem S) := idemSemilattice hcomm
  letI : CompactSpace (Idem S) := idem_compact
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  have hm : Continuous (fun p : Idem S × Idem S => p.1 ⊓ p.2) := by
    change Continuous (fun p : Idem S × Idem S => idemMul hcomm p.1 p.2)
    exact ((idem_val_continuous.comp continuous_fst).mul
      (idem_val_continuous.comp continuous_snd)).subtype_mk _
  exact relCCC_of_lawson_model D hc (fun e : Idem S => e.val)
    idem_val_continuous (inv_idem_fixed D hcomm) (fun _ _ => rfl)
    (fun x => ⟨sourceIndex D x,rfl⟩) hm hlaw hGroup
end Concrete
#print axioms relCCC_of_lawson_model
#print axioms P1011b_lawson
end InverseFiber


/-! A compact inverse semigroup with a separable Lawson semilattice
and trivial maximal groups, but uncountably many isolated points.
Only one-coordinate off-diagonal matrix units are admitted. -/
namespace MatrixUnitCube
open Set Topology InverseFiber
set_option autoImplicit false
set_option warningAsError true

inductive B where
  | zero | left | right | forward | backward
  deriving DecidableEq, Fintype

def bmul : B → B → B
  | .left, .left => .left
  | .left, .forward => .forward
  | .right, .right => .right
  | .right, .backward => .backward
  | .forward, .right => .forward
  | .forward, .backward => .left
  | .backward, .left => .backward
  | .backward, .forward => .right
  | _, _ => .zero

instance : Semigroup B where
  mul := bmul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

def binv : B → B
  | .forward => .backward
  | .backward => .forward
  | x => x

abbrev Diag (b : B) : Prop := b*b=b

theorem b_inv_invol (a : B) : binv (binv a)=a := by cases a <;> rfl
theorem b_inv_rev (a b : B) : binv (a*b)=binv b*binv a := by
  cases a <;> cases b <;> rfl
theorem b_regular (a : B) : a*binv a*a=a := by cases a <;> rfl
@[simp] theorem b_zero_mul (a : B) : B.zero*a=B.zero := by cases a <;> rfl
@[simp] theorem b_mul_zero (a : B) : a*B.zero=B.zero := by cases a <;> rfl
theorem b_diag_mul : ∀ a b : B, Diag a → Diag b → Diag (a*b) := by decide
theorem b_diag_comm : ∀ a b : B, Diag a → Diag b → a*b=b*a := by decide
theorem b_diag_inv : ∀ a : B, Diag (binv a) ↔ Diag a := by decide
theorem b_group_trivial : ∀ a : B, a*binv a=binv a*a → Diag a := by decide
theorem b_central_trivial : ∀ a : B, a*(a*binv a)=(a*binv a)*a → Diag a := by decide
theorem b_target_diag : ∀ a : B, Diag (a*binv a) := by decide
theorem b_diag_target : ∀ a : B, Diag a → a*binv a=a := by decide
theorem b_diag_source : ∀ a : B, Diag a → binv a*a=a := by decide
theorem forward_not_diag : ¬ Diag B.forward := by decide

instance : TopologicalSpace B := ⊥
instance : DiscreteTopology B := ⟨rfl⟩
instance : CompactSpace B := Finite.compactSpace

universe u
variable {I : Type u}

def Good (x : I → B) : Prop :=
  ∀ i j : I, i≠j → ¬ Diag (x i) → x j=B.zero

abbrev Space (I : Type u) := {x : I → B // Good x}

theorem good_mul (x y : Space I) : Good (fun i => x.val i*y.val i) := by
  intro i j hij h
  change x.val j*y.val j=B.zero
  by_cases hx : Diag (x.val i)
  · have hy : ¬ Diag (y.val i) := fun hy => h (b_diag_mul _ _ hx hy)
    rw [y.property i j hij hy,b_mul_zero]
  · rw [x.property i j hij hx,b_zero_mul]

instance : Semigroup (Space I) where
  mul x y := ⟨fun i => x.val i*y.val i,good_mul x y⟩
  mul_assoc x y z := by
    apply Subtype.ext
    funext i
    exact mul_assoc (x.val i) (y.val i) (z.val i)

def inverse (x : Space I) : Space I :=
  ⟨fun i => binv (x.val i),fun i j hij h => by
    have hx : ¬ Diag (x.val i) := fun hx => h ((b_diag_inv _).mpr hx)
    change binv (x.val j)=B.zero
    rw [x.property i j hij hx]
    rfl⟩

def data (I : Type u) : InverseData (Space I) where
  inv := inverse
  invol x := by apply Subtype.ext; funext i; exact b_inv_invol (x.val i)
  rev x y := by apply Subtype.ext; funext i; exact b_inv_rev (x.val i) (y.val i)
  regular x := by apply Subtype.ext; funext i; exact b_regular (x.val i)

theorem good_closed : IsClosed {x : I → B | Good x} := by
  classical
  have he : {x : I → B | Good x} =
      ⋂ i : I, ⋂ j : I, ⋂ (_h : i≠j),
        (((fun x : I → B => x i) ⁻¹' {a : B | Diag a}) ∪
          ((fun x : I → B => x j) ⁻¹' {B.zero})) := by
    ext x
    simp only [mem_setOf_eq,Good,mem_iInter,mem_union,mem_preimage,mem_singleton_iff]
    constructor
    · intro h i j hij
      by_cases hd : Diag (x i)
      · exact Or.inl hd
      · exact Or.inr (h i j hij hd)
    · intro h i j hij hd
      exact (h i j hij).resolve_left hd
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ =>
    ((isClosed_discrete {a : B | Diag a}).preimage (continuous_apply i)).union
      ((isClosed_discrete ({B.zero} : Set B)).preimage (continuous_apply j)))))

instance : CompactSpace (Space I) :=
  isCompact_iff_compactSpace.mp good_closed.isCompact

theorem eval_continuous (i : I) : Continuous (fun x : Space I => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

instance : ContinuousMul (Space I) where
  continuous_mul := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h : Continuous (fun z : B×B => z.1*z.2) := continuous_of_discreteTopology
    exact h.comp (((eval_continuous i).comp continuous_fst).prodMk
      ((eval_continuous i).comp continuous_snd))

theorem inverse_continuous : Continuous (inverse : Space I → Space I) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (show Continuous binv from continuous_of_discreteTopology).comp (eval_continuous i)

theorem idem_iff (x : Space I) : x*x=x ↔ ∀ i, Diag (x.val i) := by
  constructor
  · intro h i
    exact congrFun (congrArg Subtype.val h) i
  · intro h
    exact Subtype.ext (funext h)

theorem idem_comm (e f : Idem (Space I)) : e.val*f.val=f.val*e.val := by
  apply Subtype.ext
  funext i
  exact b_diag_comm _ _ ((idem_iff e.val).mp e.property i) ((idem_iff f.val).mp f.property i)

theorem group_trivial (x : Space I) (h : target (data I) x=source (data I) x) :
    x*x=x := by
  apply (idem_iff x).mpr
  intro i
  exact b_group_trivial _ (congrFun (congrArg Subtype.val h) i)

theorem group_fiber_singleton (a : Space I) :
    Fiber (data I) (target (data I) a) (target (data I) a) =
      {target (data I) a} := by
  ext x
  constructor
  · intro hx
    have hd := (idem_iff x).mp (group_trivial x (hx.1.trans hx.2.symm))
    have he : target (data I) x=x := Subtype.ext (funext (fun i => b_diag_target _ (hd i)))
    exact he.symm.trans hx.1
  · intro hx
    have he : x=target (data I) a := hx
    subst x
    exact ⟨Subtype.ext (funext (fun i => b_diag_target _ (b_target_diag _))),
      Subtype.ext (funext (fun i => b_diag_source _ (b_target_diag _)))⟩

def Central (I : Type u) : Set (Space I) :=
  {x | ∀ e : Idem (Space I), x*e.val=e.val*x}

theorem central_eq_idem :
    Central I = {x : Space I | x*x=x} := by
  ext x
  constructor
  · intro hx
    let e : Idem (Space I) := ⟨target (data I) x,
      (idem_iff _).mpr (fun i => b_target_diag (x.val i))⟩
    apply (idem_iff x).mpr
    intro i
    exact b_central_trivial _ (congrFun (congrArg Subtype.val (hx e)) i)
  · intro hx e
    exact idem_comm ⟨x,hx⟩ e

noncomputable def point (i : I) : Space I := by
  classical
  refine ⟨fun j => if j=i then B.forward else B.zero,?_⟩
  intro k j hkj hd
  have hk : k=i := by
    by_contra hn
    exact hd (by simp [hn]; rfl)
  subst k
  simp [Ne.symm hkj]

def U (i : I) : Set (Space I) := {x | x.val i=B.forward}

theorem U_open (i : I) : IsOpen (U i) :=
  (isOpen_discrete ({B.forward} : Set B)).preimage (eval_continuous i)

theorem U_nonempty (i : I) : (U i).Nonempty := by
  classical
  exact ⟨point i,by simp [U,point]⟩

theorem U_disjoint {i j : I} (h : i≠j) : Disjoint (U i) (U j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hd : ¬ Diag (x.val i) := fun hh => forward_not_diag ((show x.val i=B.forward from hi) ▸ hh)
  have he := x.property i j h hd
  have he' : B.forward=B.zero := (show x.val j=B.forward from hj).symm.trans he
  cases he'

theorem not_ccc (hn : ¬ Countable I) : ¬ RelCCC (univ : Set (Space I)) := by
  intro h
  apply hn
  apply h I U U_open
  · intro i
    obtain ⟨x,hx⟩ := U_nonempty i
    exact ⟨x,hx,mem_univ x⟩
  · intro i j hij
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (U_disjoint hij) hx.1 hy.1)

theorem not_separable (hn : ¬ Countable I) : ¬ RelSep (univ : Set (Space I)) := by
  classical
  rintro ⟨D,_,hDc,hD⟩
  have hw (i : I) : ∃ x : D, x.val∈U i := by
    obtain ⟨x,hx⟩ := U_nonempty i
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff.mp (hD (mem_univ x)) _ (U_open i) hx
    exact ⟨⟨y,hyD⟩,hy⟩
  choose g hg using hw
  letI : Countable D := hDc.to_subtype
  apply hn
  apply Function.Injective.countable (f := g)
  intro i j he
  by_contra hne
  exact Set.disjoint_left.mp (U_disjoint hne) (hg i) (he.symm ▸ hg j)

#print axioms data
#print axioms good_closed
#print axioms inverse_continuous
#print axioms group_fiber_singleton
#print axioms central_eq_idem
#print axioms not_ccc
#print axioms not_separable
end MatrixUnitCube


namespace MatrixUnitCube
open Set Topology InverseFiber
set_option autoImplicit false
set_option warningAsError true

abbrev Index := ℕ → Bool
abbrev Dg := {a : B // Diag a}

theorem index_uncountable : ¬ Countable Index := by
  intro h
  letI := h
  obtain ⟨f,hf⟩ := exists_surjective_nat Index
  let g : Index := fun n => !(f n n)
  obtain ⟨n,hn⟩ := hf g
  have he := congrFun hn n
  change f n n = !(f n n) at he
  cases h' : f n n <;> simp [h'] at he

def bitPrefix (n : ℕ) (i : Index) : Fin n → Bool := fun k => i k.val

/-- Finite sets of binary sequences are distinguished by one finite
bitPrefix. Thus all finite coordinate assignments have countable witnesses. -/
theorem finite_prefix (F : Finset Index) :
    ∃ n : ℕ, ∀ i∈F, ∀ j∈F, bitPrefix n i=bitPrefix n j → i=j := by
  classical
  have hw (p : Index×Index) : ∃ k : ℕ, p.1≠p.2 → p.1 k≠p.2 k := by
    by_cases h : p.1=p.2
    · exact ⟨0,fun hn => False.elim (hn h)⟩
    · have he : ∃ k, p.1 k≠p.2 k := by
        apply Classical.byContradiction
        intro hn
        apply h
        funext k
        apply Classical.byContradiction
        intro hk
        exact hn ⟨k,hk⟩
      obtain ⟨k,hk⟩ := he
      exact ⟨k,fun _ => hk⟩
  choose k hk using hw
  let n := (F.product F).sup k+1
  refine ⟨n,?_⟩
  intro i hi j hj he
  apply Classical.byContradiction
  intro hn
  have hle : k (i,j) ≤ (F.product F).sup k :=
    Finset.le_sup (f:=k) (Finset.mem_product.mpr ⟨hi,hj⟩)
  have hlt : k (i,j)<n := Nat.lt_succ_of_le hle
  exact hk (i,j) hn (congrFun he ⟨k (i,j),hlt⟩)

/-- A finite-coordinate pattern of a function into a finite alphabet
extends to a function depending on one common finite bitPrefix. -/
theorem prefix_realizes (a : Index → Dg) (F : Finset Index) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Dg),
      ∀ i∈F, g (bitPrefix n i)=a i := by
  classical
  obtain ⟨n,hn⟩ := finite_prefix F
  let g (p : Fin n → Bool) : Dg :=
    if h : ∃ i∈F, bitPrefix n i=p then a (Classical.choose h)
    else ⟨B.zero,rfl⟩
  refine ⟨n,g,?_⟩
  intro i hi
  have h : ∃ j∈F, bitPrefix n j=bitPrefix n i := ⟨i,hi,rfl⟩
  have hj := Classical.choose_spec h
  have he := hn _ hj.1 i hi hj.2
  simp [g,h,he]

theorem diag_cube_separable : RelSep (univ : Set (Index → Dg)) := by
  classical
  let W : Set (Index → Dg) := ⋃ n : ℕ,
    range (fun g : (Fin n → Bool) → Dg => fun i : Index => g (bitPrefix n i))
  have hW : W.Countable := Set.countable_iUnion (fun n => Set.countable_range
    (fun g : (Fin n → Bool) → Dg => fun i : Index => g (bitPrefix n i)))
  refine ⟨W,subset_univ _,hW,?_⟩
  intro a _
  apply mem_closure_iff.mpr
  intro O hO ha
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hO a ha
  obtain ⟨n,g,hg⟩ := prefix_realizes a F
  let z : Index → Dg := fun i => g (bitPrefix n i)
  refine ⟨z,hsub (show z ∈ (↑F : Set Index).pi V from ?_),
    mem_iUnion.mpr ⟨n,g,rfl⟩⟩
  intro i hi
  change g (bitPrefix n i)∈V i
  rw [hg i hi]
  exact (hV i hi).2

universe u
variable {I : Type u}

def diagEmbed (a : I → Dg) : Space I :=
  ⟨fun i => (a i).val,fun i _ _ h => False.elim (h (a i).property)⟩

theorem diagEmbed_continuous : Continuous (diagEmbed : (I → Dg) → Space I) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

theorem diagEmbed_range :
    range (diagEmbed : (I → Dg) → Space I) = {x : Space I | x*x=x} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact (idem_iff _).mpr (fun i => (a i).property)
  · intro hx
    let a : I → Dg := fun i => ⟨x.val i,(idem_iff x).mp hx i⟩
    exact ⟨a,Subtype.ext rfl⟩

theorem idem_separable : RelSep {x : Space Index | x*x=x} := by
  rw [← diagEmbed_range]
  have he : (diagEmbed : (Index → Dg) → Space Index) '' univ = range diagEmbed :=
    Set.image_univ
  rw [← he]
  exact relSep_image _ diagEmbed_continuous _ diag_cube_separable

theorem central_separable : RelSep (Central Index) := by
  rw [central_eq_idem]
  exact idem_separable

/-- Finite cylinders fixing idempotent coordinates are open
subsemilattices of the actual idempotent space. -/
theorem idem_lawson (e : Idem (Space I)) (O : Set (Idem (Space I)))
    (hO : IsOpen O) (he : e∈O) :
    ∃ V : Set (Idem (Space I)), IsOpen V ∧ e∈V ∧ V⊆O ∧
      ∀ a∈V, ∀ b∈V, idemMul idem_comm a b∈V := by
  classical
  obtain ⟨W,hW,hEq⟩ := isOpen_induced_iff.mp hO
  obtain ⟨P,hP,hEq'⟩ := isOpen_induced_iff.mp hW
  have heW : e.val∈W := by
    change e∈Subtype.val ⁻¹' W
    rw [hEq]
    exact he
  have heP : e.val.val∈P := by
    change e.val∈Subtype.val ⁻¹' P
    rw [hEq']
    exact heW
  obtain ⟨F,A,hA,hsub⟩ := isOpen_pi_iff.mp hP e.val.val heP
  let V : Set (Idem (Space I)) := {x | ∀ i∈F, x.val.val i=e.val.val i}
  have hVo : IsOpen V := by
    have hEqV : V = ⋂ i : F, (fun x : Idem (Space I) => x.val.val i.val) ⁻¹'
      {e.val.val i.val} := by
      ext x
      constructor
      · intro hx
        exact mem_iInter.mpr (fun i => hx i.val i.property)
      · intro hx i hi
        exact mem_iInter.mp hx ⟨i,hi⟩
    rw [hEqV]
    exact isOpen_iInter_of_finite (fun i =>
      (isOpen_discrete ({e.val.val i.val} : Set B)).preimage
        ((eval_continuous i.val).comp idem_val_continuous))
  refine ⟨V,hVo,fun _ _ => rfl,?_,?_⟩
  · intro x hx
    rw [← hEq,← hEq']
    apply hsub
    intro i hi
    rw [show x.val.val i=e.val.val i from hx i hi]
    exact (hA i hi).2
  · intro a ha b hb i hi
    change a.val.val i*b.val.val i=e.val.val i
    rw [ha i hi,hb i hi]
    exact (idem_iff e.val).mp e.property i

theorem b_unique_inverse : ∀ a b : B, a*b*a=a → b*a*b=b → b=binv a := by decide

theorem unique_inverse (x y : Space I) (h1 : x*y*x=x) (h2 : y*x*y=y) :
    y=inverse x := by
  apply Subtype.ext
  funext i
  exact b_unique_inverse _ _ (congrFun (congrArg Subtype.val h1) i)
    (congrFun (congrArg Subtype.val h2) i)

theorem group_herseparable (a : Space I) :
    HerRelSep (Fiber (data I) (target (data I) a) (target (data I) a)) := by
  rw [group_fiber_singleton]
  intro A hA
  exact ⟨A,Subset.rfl,((Set.countable_singleton _).mono hA),subset_closure⟩

theorem relSep_relCCC {X : Type u} [TopologicalSpace X] {A : Set X} (h : RelSep A) :
    RelCCC A := by
  classical
  obtain ⟨D,hDA,hDc,hcl⟩ := h
  intro J U ho hn hd
  have hw (j : J) : ∃ d : D, d.val ∈ U j := by
    obtain ⟨x,hx,hxA⟩ := hn j
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff.mp (hcl hxA) _ (ho j) hx
    exact ⟨⟨y,hyD⟩,hy⟩
  choose g hg using hw
  letI : Countable D := hDc.to_subtype
  apply Function.Injective.countable (f:=g)
  intro i j he
  by_contra hne
  exact Set.disjoint_left.mp (hd i j hne)
    ⟨hg i,hDA (g i).property⟩ ⟨he.symm ▸ hg j,hDA (g i).property⟩

/-- P1011(a) and the ordinary separability assertion of P1011(c)
fail for this concrete compact inverse semigroup. No claim about
(b) or the hereditary premise of (c) is made. -/
theorem P1011_ac_counterexample :
    RelSep (Central Index) ∧ RelCCC (Central Index) ∧
    RelSep {x : Space Index | x*x=x} ∧
    (∀ e : Idem (Space Index), ∀ O : Set (Idem (Space Index)),
      IsOpen O → e∈O → ∃ V : Set (Idem (Space Index)),
        IsOpen V ∧ e∈V ∧ V⊆O ∧
          ∀ a∈V, ∀ b∈V, idemMul idem_comm a b∈V) ∧
    (∀ a : Space Index, HerRelSep (Fiber (data Index) (target (data Index) a) (target (data Index) a))) ∧
    ¬ RelSep (univ : Set (Space Index)) ∧ ¬ RelCCC (univ : Set (Space Index)) :=
  ⟨central_separable,relSep_relCCC central_separable,idem_separable,idem_lawson,
    group_herseparable,not_separable index_uncountable,not_ccc index_uncountable⟩

#print axioms index_uncountable
#print axioms finite_prefix
#print axioms diag_cube_separable
#print axioms idem_separable
#print axioms idem_lawson
#print axioms unique_inverse
#print axioms P1011_ac_counterexample
end MatrixUnitCube


namespace MatrixUnitCube
open Set Topology InverseFiber
set_option autoImplicit false
set_option warningAsError true

/-- Explicit checks of the topology and algebra of the counterexample. -/
theorem cube_compact : CompactSpace (Space Index) := inferInstance
theorem cube_hausdorff : T2Space (Space Index) := inferInstance
theorem cube_continuous_mul : Continuous (fun p : Space Index × Space Index => p.1*p.2) :=
  continuous_mul
#print axioms cube_compact
#print axioms cube_hausdorff
#print axioms cube_continuous_mul
end MatrixUnitCube

namespace InverseFiber
open Set Topology
variable {S : Type*} [Semigroup S]

def endpoints (D : InverseData S) (x : S) : Idem S × Idem S :=
  (targetIndex D x,sourceIndex D x)

theorem endpoints_injective_iff (D : InverseData S) :
    Function.Injective (endpoints D) ↔ ∀ e : S, (Fiber D e e).Subsingleton := by
  constructor
  · intro h e x hx y hy
    apply h
    exact Prod.ext (Subtype.ext (hx.1.trans hy.1.symm)) (Subtype.ext (hx.2.trans hy.2.symm))
  · intro h x y hxy
    have ht : target D x = target D y := congrArg (fun p : Idem S × Idem S => p.1.val) hxy
    have hs : source D x = source D y := congrArg (fun p : Idem S × Idem S => p.2.val) hxy
    obtain ⟨g,hg,hgx⟩ := same_fiber_transporter D x x rfl rfl
    obtain ⟨k,hk,hky⟩ := same_fiber_transporter D x y hs ht
    rw [← hgx, ← hky, (h _ hg hk)]

variable [TopologicalSpace S] [ContinuousMul S] [CompactSpace S] [T2Space S]

theorem endpoints_embedding (D : InverseData S) (hc : Continuous D.inv)
    (hg : ∀ e : S, (Fiber D e e).Subsingleton) : IsEmbedding (endpoints D) := by
  have ht : Continuous (targetIndex D) := (continuous_id.mul hc).subtype_mk _
  have hs : Continuous (sourceIndex D) := (hc.mul continuous_id).subtype_mk _
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  have he : Continuous (endpoints D) := ht.prodMk hs
  exact (he.isClosedEmbedding ((endpoints_injective_iff D).mpr hg)).isEmbedding

theorem P1011b_trivial_groups_second_countable (D : InverseData S) (hc : Continuous D.inv)
    [SecondCountableTopology (Idem S)] (hg : ∀ e : S, (Fiber D e e).Subsingleton) :
    SecondCountableTopology S :=
  (endpoints_embedding D hc hg).secondCountableTopology

#print axioms endpoints_injective_iff
#print axioms endpoints_embedding
#print axioms P1011b_trivial_groups_second_countable
end InverseFiber

namespace PartialPermutationCube
open Set Topology InverseFiber
set_option maxHeartbeats 1200000

inductive M where
  | zero | left | right | forward | backward | one | swap
  deriving DecidableEq, Fintype

/-- Composition of the seven partial bijections of a two-point set. -/
def compose : M → M → M
  | .zero => fun
    | .zero => .zero
    | .left => .zero
    | .right => .zero
    | .forward => .zero
    | .backward => .zero
    | .one => .zero
    | .swap => .zero
  | .left => fun
    | .zero => .zero
    | .left => .left
    | .right => .zero
    | .forward => .forward
    | .backward => .zero
    | .one => .left
    | .swap => .forward
  | .right => fun
    | .zero => .zero
    | .left => .zero
    | .right => .right
    | .forward => .zero
    | .backward => .backward
    | .one => .right
    | .swap => .backward
  | .forward => fun
    | .zero => .zero
    | .left => .zero
    | .right => .forward
    | .forward => .zero
    | .backward => .left
    | .one => .forward
    | .swap => .left
  | .backward => fun
    | .zero => .zero
    | .left => .backward
    | .right => .zero
    | .forward => .right
    | .backward => .zero
    | .one => .backward
    | .swap => .right
  | .one => fun
    | .zero => .zero
    | .left => .left
    | .right => .right
    | .forward => .forward
    | .backward => .backward
    | .one => .one
    | .swap => .swap
  | .swap => fun
    | .zero => .zero
    | .left => .backward
    | .right => .forward
    | .forward => .right
    | .backward => .left
    | .one => .swap
    | .swap => .one

instance : Semigroup M where
  mul := compose
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

def rev : M → M
  | .forward => .backward
  | .backward => .forward
  | x => x

abbrev UnitVal (m : M) : Prop := m = .one ∨ m = .swap
abbrev Diag (m : M) : Prop := m*m=m
theorem unit_mul : ∀ a b : M, UnitVal a → UnitVal b → UnitVal (a*b) := by decide
theorem low_mul_left : ∀ a b : M, ¬ UnitVal a → ¬ UnitVal (a*b) := by decide
theorem low_mul_right : ∀ a b : M, ¬ UnitVal b → ¬ UnitVal (a*b) := by decide
theorem zero_left : ∀ a : M, M.zero*a=M.zero := by decide
theorem zero_right : ∀ a : M, a*M.zero=M.zero := by decide
theorem unit_rev : ∀ a : M, UnitVal (rev a) ↔ UnitVal a := by decide
theorem diag_comm : ∀ a b : M, Diag a → Diag b → a*b=b*a := by decide
theorem detect : ∀ a : M, a*M.left=M.left*a → Diag a := by decide
theorem unique_rev : ∀ a b : M, a*b*a=a → b*a*b=b → b=rev a := by decide

instance : TopologicalSpace M := ⊥
instance : DiscreteTopology M := ⟨rfl⟩
instance : CompactSpace M := Finite.compactSpace
variable {I : Type*}

def Sparse (x : I → M) : Prop :=
  (∀ i, ¬ UnitVal (x i)) ∧ ∀ i j, i≠j → x i=.zero ∨ x j=.zero

def Good (x : I → M) : Prop := (∀ i, UnitVal (x i)) ∨ Sparse x
abbrev Space (I : Type*) := {x : I → M // Good x}

theorem mul_good (x y : Space I) : Good (fun i => x.val i*y.val i) := by
  by_cases h : Sparse x.val
  · refine Or.inr ⟨fun i => low_mul_left _ _ (h.1 i),?_⟩
    intro i j hn
    rcases h.2 i j hn with hi | hj
    · exact Or.inl (show x.val i * y.val i = M.zero by rw [hi,zero_left])
    · exact Or.inr (show x.val j * y.val j = M.zero by rw [hj,zero_left])
  · have hx := x.property.resolve_right h
    rcases y.property with hy | hy
    · exact Or.inl (fun i => unit_mul _ _ (hx i) (hy i))
    · refine Or.inr ⟨fun i => low_mul_right _ _ (hy.1 i),?_⟩
      intro i j hn
      rcases hy.2 i j hn with hi | hj
      · exact Or.inl (show x.val i * y.val i = M.zero by rw [hi,zero_right])
      · exact Or.inr (show x.val j * y.val j = M.zero by rw [hj,zero_right])

instance : Semigroup (Space I) where
  mul x y := ⟨_,mul_good x y⟩
  mul_assoc x y z := Subtype.ext (funext (fun i => mul_assoc (x.val i) (y.val i) (z.val i)))

def inverse (x : Space I) : Space I := by
  refine ⟨fun i => rev (x.val i),?_⟩
  rcases x.property with h | h
  · exact Or.inl (fun i => (unit_rev _).mpr (h i))
  · refine Or.inr ⟨fun i hi => h.1 i ((unit_rev _).mp hi),?_⟩
    intro i j hn
    rcases h.2 i j hn with hi | hj
    · exact Or.inl (congrArg rev hi)
    · exact Or.inr (congrArg rev hj)

def data (I : Type*) : InverseData (Space I) where
  inv := inverse
  invol x := Subtype.ext (funext (fun i => (show ∀ a : M, rev (rev a)=a by decide) (x.val i)))
  rev x y := Subtype.ext (funext (fun i =>
    (show ∀ a b : M, rev (a*b)=rev b*rev a by decide) (x.val i) (y.val i)))
  regular x := Subtype.ext (funext (fun i =>
    (show ∀ a : M, a*rev a*a=a by decide) (x.val i)))

theorem inverse_unique (x y : Space I) (hx : x*y*x=x) (hy : y*x*y=y) : y=inverse x :=
  Subtype.ext (funext (fun i => unique_rev _ _ (congrFun (congrArg Subtype.val hx) i)
    (congrFun (congrArg Subtype.val hy) i)))

theorem closed_good : IsClosed {x : I → M | Good x} := by
  let U (i : I) := (fun x : I → M => x i) ⁻¹' {m | UnitVal m}
  let Z (i : I) := (fun x : I → M => x i) ⁻¹' {M.zero}
  have hU (i : I) : IsClosed (U i) := (isClosed_discrete _).preimage (continuous_apply i)
  have hL (i : I) : IsClosed (U i)ᶜ := by
    have ho : IsOpen (U i) := (isOpen_discrete _).preimage (continuous_apply i)
    exact ho.isClosed_compl
  have hZ (i : I) : IsClosed (Z i) := (isClosed_discrete _).preimage (continuous_apply i)
  have he : {x : I → M | Good x} =
      (⋂ i, U i) ∪ ((⋂ i, (U i)ᶜ) ∩ ⋂ i, ⋂ j, ⋂ (_ : i≠j), Z i ∪ Z j) := by
    ext x
    simp only [Good,Sparse,U,Z,mem_setOf_eq,mem_union,mem_iInter,mem_inter_iff,
      mem_compl_iff,mem_preimage,mem_singleton_iff]
  rw [he]
  exact (isClosed_iInter hU).union ((isClosed_iInter hL).inter (isClosed_iInter (fun i =>
    isClosed_iInter (fun j => isClosed_iInter (fun _ => (hZ i).union (hZ j))))))

instance : CompactSpace (Space I) := isCompact_iff_compactSpace.mp closed_good.isCompact

theorem eval_cont (i : I) : Continuous (fun x : Space I => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

instance : ContinuousMul (Space I) where
  continuous_mul := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (show Continuous (fun p : M × M => p.1*p.2) from continuous_of_discreteTopology).comp
      (((eval_cont i).comp continuous_fst).prodMk ((eval_cont i).comp continuous_snd))

theorem inverse_continuous : Continuous (inverse : Space I → Space I) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun i => (show Continuous rev from continuous_of_discreteTopology).comp (eval_cont i))

noncomputable def test (i : I) : Idem (Space I) := by
  classical
  let x (j : I) : M := if j=i then .left else .zero
  have h : Sparse x := by
    refine ⟨fun j => ?_,?_⟩
    · by_cases hj : j=i <;> simp [x,hj,UnitVal]
    · intro j k hjk
      by_cases hj : j=i
      · exact Or.inr (if_neg (fun hk => hjk (hj.trans hk.symm)))
      · exact Or.inl (if_neg hj)
  refine ⟨⟨x,Or.inr h⟩,Subtype.ext (funext (fun j => ?_))⟩
  change x j*x j=x j
  by_cases hj : j=i <;> simp only [x,if_pos,if_neg,hj] <;> rfl

theorem central_iff (x : Space I) :
    (∀ e : Idem (Space I), x*e.val=e.val*x) ↔ x*x=x := by
  classical
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply detect
    have he := congrFun (congrArg Subtype.val (h (test i))) i
    change x.val i*(if i=i then M.left else M.zero)=(if i=i then M.left else M.zero)*x.val i at he
    simpa only [if_pos rfl] using he
  · intro h e
    exact Subtype.ext (funext (fun i => diag_comm _ _
      (congrFun (congrArg Subtype.val h) i) (congrFun (congrArg Subtype.val e.property) i)))

def unitOf : Bool → M | false => .one | true => .swap
def units (x : I → Bool) : Space I :=
  ⟨fun i => unitOf (x i),Or.inl (fun i => (show ∀ b, UnitVal (unitOf b) by decide) _)⟩

theorem units_closedEmbedding : IsClosedEmbedding (units : (I → Bool) → Space I) := by
  apply Continuous.isClosedEmbedding
  · apply Continuous.subtype_mk
    exact continuous_pi (fun i => (show Continuous unitOf from continuous_of_discreteTopology).comp
      (continuous_apply i))
  · intro x y h
    funext i
    have he := congrFun (congrArg Subtype.val h) i
    exact (show ∀ a b, unitOf a=unitOf b → a=b by decide) _ _ he

theorem central_shape (x : Space I) (h : ∀ e : Idem (Space I), x*e.val=e.val*x) :
    (∀ i, x.val i=.one) ∨
      ((∀ i, x.val i=.zero ∨ x.val i=.left ∨ x.val i=.right) ∧
        ∀ i j, i≠j → x.val i=.zero ∨ x.val j=.zero) := by
  have hd (i : I) : Diag (x.val i) := congrFun (congrArg Subtype.val ((central_iff x).mp h)) i
  rcases x.property with hu | hs
  · exact Or.inl (fun i => (show ∀ m : M, UnitVal m → Diag m → m=.one by decide) _ (hu i) (hd i))
  · exact Or.inr ⟨fun i => (show ∀ m : M, ¬ UnitVal m → Diag m →
        m=.zero ∨ m=.left ∨ m=.right by decide) _ (hs.1 i) (hd i),hs.2⟩

#print axioms data
#print axioms inverse_unique
#print axioms closed_good
#print axioms inverse_continuous
#print axioms central_iff
#print axioms units_closedEmbedding
#print axioms central_shape
end PartialPermutationCube

namespace PartialPermutationCube
open Set Topology
variable {I : Type*}

/-- Fragmentation is tested on arbitrary nonempty subsets, with the metric
independent of the given compact topology. -/
def Fragments {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ A : Set X, A.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ U : Set X, IsOpen U ∧ (A ∩ U).Nonempty ∧
      ∀ x ∈ A ∩ U, ∀ y ∈ A ∩ U, d x y < ε

theorem fragments_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (d : Y → Y → ℝ) (hd : Fragments d) :
    Fragments (fun x y => d (f x) (f y)) := by
  intro A hA ε hε
  obtain ⟨U,hU,⟨_,⟨x,hx,rfl⟩,hxu⟩,hs⟩ := hd (f '' A) (hA.image f) ε hε
  exact ⟨f ⁻¹' U,hU.preimage hf,⟨x,hx,hxu⟩,fun a ha b hb =>
    hs _ ⟨⟨a,ha.1,rfl⟩,ha.2⟩ _ ⟨⟨b,hb.1,rfl⟩,hb.2⟩⟩

abbrev Pattern (I : Type*) := Finset I × (I → Bool)
def cyl (p : Pattern I) : Set (I → Bool) :=
  (p.1 : Set I).pi (fun i => {p.2 i})

theorem cyl_open (p : Pattern I) : IsOpen (cyl p) :=
  isOpen_set_pi p.1.finite_toSet (fun _ _ => isOpen_discrete _)

theorem cyl_closed (p : Pattern I) : IsClosed (cyl p) :=
  isClosed_set_pi (fun _ _ => isClosed_singleton)

theorem cyl_base (U : Set (I → Bool)) (hU : IsOpen U) (x : I → Bool) (hx : x ∈ U) :
    ∃ F : Finset I, cyl (F,x) ⊆ U := by
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hx
  exact ⟨F,fun y hy => hsub (fun i hi => (hy i hi : y i=x i).symm ▸ (hV i hi).2)⟩

theorem cube_not_fragmented (hI : ¬ (univ : Set I).Countable)
    (d : (I → Bool) → (I → Bool) → ℝ) (hpos : ∀ x y, x≠y → 0 < d x y) :
    ¬ Fragments d := by
  classical
  intro hf
  have step (n : ℕ) (p : Pattern I) : ∃ q : Pattern I, cyl q ⊆ cyl p ∧
      ∀ x ∈ cyl q, ∀ y ∈ cyl q, d x y < 1 / ((n:ℝ)+1) := by
    obtain ⟨U,hU,⟨a,ha⟩,hs⟩ := hf (cyl p) ⟨p.2,fun _ _ => rfl⟩ _ (by positivity : 0 < 1 / ((n:ℝ)+1))
    obtain ⟨F,hF⟩ := cyl_base _ ((cyl_open p).inter hU) a ha
    exact ⟨(F,a),fun _ hx => (hF hx).1,fun x hx y hy => hs x (hF hx) y (hF hy)⟩
  choose nextP hsub hsmall using step
  let p : ℕ → Pattern I := Nat.rec (∅,fun _ => false) nextP
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => cyl (p n)) (fun n => hsub n (p n))
    (fun n => ⟨(p n).2,fun _ _ => rfl⟩) (cyl_closed _).isCompact (fun n => cyl_closed _)
  let J : Set I := ⋃ n : ℕ, ((p n).1 : Set I)
  have hc : J.Countable := countable_iUnion (fun n => (p n).1.countable_toSet)
  obtain ⟨i,hi⟩ : ∃ i, i ∉ J := by
    by_contra! h
    exact hI (hc.mono (fun j _ => h j))
  let y (j : I) := if j=i then !(x j) else x j
  have hne : x ≠ y := by
    intro he
    have hh := congrFun he i
    cases hxi : x i <;> simp [y,hxi] at hh
  have hy (n : ℕ) : y ∈ cyl (p n) := by
    intro j hj
    have hji : j≠i := fun he => hi (he ▸ (mem_iUnion.mpr ⟨n,hj⟩ : j ∈ J))
    simpa only [y,if_neg hji] using (mem_iInter.mp hx n j hj : x j=(p n).2 j)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hpos x y hne)
  exact (not_lt_of_ge (le_of_lt hn)) (hsmall n (p n) x (mem_iInter.mp hx (n+1)) y (hy (n+1)))

abbrev Central (I : Type*) := {x : Space I // ∀ e : InverseFiber.Idem (Space I), x*e.val=e.val*x}

theorem central_detect_point (x y : Central I) (i : I) (hn : x.val.val i ≠ .zero)
    (he : x.val.val i = y.val.val i) : x=y := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  rcases central_shape x.val x.property with hx | hx <;>
    rcases central_shape y.val y.property with hy | hy
  · exact (hx j).trans (hy j).symm
  · have hi := hy.1 i
    rw [← he,hx i] at hi
    rcases hi with h|h|h <;> cases h
  · have hi := hx.1 i
    rw [he,hy i] at hi
    rcases hi with h|h|h <;> cases h
  · by_cases hj : i=j
    · simpa only [← hj] using he
    · exact ((hx.2 i j hj).resolve_left hn).trans
        ((hy.2 i j hj).resolve_left (fun h => hn (he.trans h))).symm

noncomputable def discreteDistance {X : Type*} (x y : X) : ℝ := by
  classical
  exact if x=y then 0 else 1

theorem central_fragmented : Fragments (discreteDistance : Central I → Central I → ℝ) := by
  classical
  intro A hA ε hε
  by_cases h : ∃ x ∈ A, ∃ i, x.val.val i ≠ .zero
  · obtain ⟨x,hx,i,hi⟩ := h
    let U : Set (Central I) := {y | y.val.val i = x.val.val i}
    have hu : IsOpen U := (isOpen_discrete ({x.val.val i} : Set M)).preimage
      ((eval_cont i).comp (continuous_subtype_val : Continuous (fun z : Central I => z.val)))
    refine ⟨U,hu,⟨x,hx,rfl⟩,?_⟩
    intro a ha b hb
    have he := (central_detect_point x a i hi ha.2.symm).symm.trans
      (central_detect_point x b i hi hb.2.symm)
    simpa [discreteDistance,he] using hε
  · push_neg at h
    refine ⟨univ,isOpen_univ,?_,?_⟩
    · simpa using hA
    · intro a ha b hb
      have he : a=b := Subtype.ext (Subtype.ext (funext (fun i =>
        (h a ha.1 i).trans (h b hb.1 i).symm)))
      simpa [discreteDistance,he] using hε

theorem P1011d_fragmentation (hI : ¬ (univ : Set I).Countable) :
    Fragments (discreteDistance : Central I → Central I → ℝ) ∧
      ∀ d : Space I → Space I → ℝ, (∀ x y, x≠y → 0 < d x y) → ¬ Fragments d := by
  refine ⟨central_fragmented,?_⟩
  intro d hp hf
  exact cube_not_fragmented hI _ (fun x y h => hp _ _ (units_closedEmbedding.injective.ne h))
    (fragments_pullback units units_closedEmbedding.continuous d hf)

#print axioms fragments_pullback
#print axioms cube_not_fragmented
#print axioms central_fragmented
#print axioms P1011d_fragmentation
end PartialPermutationCube

namespace PartialPermutationCube
open Set Topology

theorem discreteDistance_lsc {X : Type*} [TopologicalSpace X] [T2Space X] :
    LowerSemicontinuous (fun p : X × X => discreteDistance p.1 p.2) := by
  classical
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  by_cases h0 : r < 0
  · have he : (fun p : X × X => discreteDistance p.1 p.2) ⁻¹' Ioi r = univ := by
      ext p
      simp only [mem_preimage,mem_Ioi,mem_univ,iff_true,discreteDistance]
      split <;> linarith
    rw [he]
    exact isOpen_univ
  · by_cases h1 : r < 1
    · have he : (fun p : X × X => discreteDistance p.1 p.2) ⁻¹' Ioi r =
          {p : X × X | p.1=p.2}ᶜ := by
        ext p
        by_cases h : p.1=p.2 <;> simp [discreteDistance,h,h0,h1]
      rw [he]
      exact (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    · have he : (fun p : X × X => discreteDistance p.1 p.2) ⁻¹' Ioi r = ∅ := by
        ext p
        by_cases h : p.1=p.2 <;> simp [discreteDistance,h,h0,h1]
      rw [he]
      exact isOpen_empty

theorem discreteDistance_metric {X : Type*} (x y z : X) :
    (discreteDistance x y = 0 ↔ x=y) ∧ 0 ≤ discreteDistance x y ∧
    discreteDistance x y = discreteDistance y x ∧
    discreteDistance x z ≤ discreteDistance x y + discreteDistance y z := by
  classical
  by_cases h : x=y <;> by_cases k : y=z <;> by_cases t : x=z <;>
    simp_all [discreteDistance,eq_comm]

/-- The usual lower-semicontinuous fragmenting metric criterion for RN
compacta, witnessed on the actual continuum-indexed counterexample. -/
theorem P1011d_RN_witness :
    LowerSemicontinuous (fun p : Central MatrixUnitCube.Index × Central MatrixUnitCube.Index =>
      discreteDistance p.1 p.2) ∧
    Fragments (discreteDistance : Central MatrixUnitCube.Index → Central MatrixUnitCube.Index → ℝ) ∧
    ∀ d : Space MatrixUnitCube.Index → Space MatrixUnitCube.Index → ℝ,
      (∀ x y, x≠y → 0 < d x y) → ¬ Fragments d := by
  refine ⟨discreteDistance_lsc,P1011d_fragmentation ?_⟩
  exact fun h => MatrixUnitCube.index_uncountable (Set.countable_univ_iff.mp h)

#print axioms discreteDistance_lsc
#print axioms discreteDistance_metric
#print axioms P1011d_RN_witness
end PartialPermutationCube

namespace PartialPermutationCube

/-- No coding of the ambient semigroup by reals (binary sequences) is
injective. This is the cardinal obstruction in the Rosenthal argument. -/
theorem no_real_code : ¬ ∃ f : Space MatrixUnitCube.Index → MatrixUnitCube.Index,
    Function.Injective f := by
  classical
  rintro ⟨f,hf⟩
  let code : (MatrixUnitCube.Index → Bool) → MatrixUnitCube.Index := f ∘ units
  have hinj : Function.Injective code := hf.comp units_closedEmbedding.injective
  let decode := Function.invFun code
  have hleft : Function.LeftInverse decode code := Function.leftInverse_invFun hinj
  let diagonal (i : MatrixUnitCube.Index) := !(decode i i)
  have he := congrFun (hleft diagonal) (code diagonal)
  change decode (code diagonal) (code diagonal) = !(decode (code diagonal) (code diagonal)) at he
  cases h : decode (code diagonal) (code diagonal) <;> simp [h] at he

#print axioms no_real_code
end PartialPermutationCube

namespace PartialPermutationCube
open Set Topology
variable {I : Type*}

/-- Indicator coordinates isolate the two sparse idempotents per site.
The extra coordinate records the isolated total identity. -/
def label (i₀ : I) (x : Central I) : Option (I × Bool) → Bool
  | none => decide (x.val.val i₀ = M.one)
  | some (i,b) => decide (x.val.val i = if b then M.right else M.left)

theorem label_closedEmbedding (i₀ : I) : IsClosedEmbedding (label i₀) := by
  classical
  have closedC : IsClosed {x : Space I | ∀ e : InverseFiber.Idem (Space I), x*e.val=e.val*x} := by
    have he : {x : Space I | ∀ e : InverseFiber.Idem (Space I), x*e.val=e.val*x} =
        {x | x*x=x} := Set.ext (fun x => central_iff x)
    rw [he]
    exact isClosed_eq (continuous_id.mul continuous_id) continuous_id
  letI : CompactSpace (Central I) := isCompact_iff_compactSpace.mp closedC.isCompact
  apply Continuous.isClosedEmbedding
  · apply continuous_pi
    intro j
    have hc (i : I) (m : M) : Continuous (fun x : Central I => decide (x.val.val i=m)) :=
      (show Continuous (fun z : M => decide (z=m)) from continuous_of_discreteTopology).comp
        ((eval_cont i).comp continuous_subtype_val)
    cases j with
    | none => exact hc i₀ M.one
    | some p => exact hc p.1 _
  · intro x y h
    have ht := congrFun h none
    change decide (x.val.val i₀=M.one) = decide (y.val.val i₀=M.one) at ht
    have bits (i : I) (b : Bool) := congrFun h (some (i,b))
    rcases central_shape x.val x.property with hx | hx
    · have hy : y.val.val i₀=M.one := by simpa [hx i₀] using ht.symm
      exact central_detect_point x y i₀ (by rw [hx i₀]; decide) ((hx i₀).trans hy.symm)
    · rcases central_shape y.val y.property with hy | hy
      · have he : x.val.val i₀=M.one := by simpa [hy i₀] using ht
        rcases hx.1 i₀ with hh|hh|hh <;> rw [he] at hh <;> cases hh
      · apply Subtype.ext
        apply Subtype.ext
        funext i
        have hl := bits i false
        have hr := bits i true
        rcases hx.1 i with hx|hx|hx <;> rcases hy.1 i with hy|hy|hy <;>
          simp_all [label]

theorem label_support (i₀ : I) (x : Central I) :
    {j | label i₀ x j = true}.Subsingleton := by
  intro j hj k hk
  rcases central_shape x.val x.property with h | h
  · have ho (b : Bool) : M.one ≠ (if b then M.right else M.left) := by cases b <;> decide
    have onlyNone (l : Option (I × Bool)) (hl : label i₀ x l = true) : l=none := by
      cases l with
      | none => rfl
      | some p =>
        have bad : M.one = (if p.2 then M.right else M.left) := by simpa [label,h] using hl
        exact False.elim (ho p.2 bad)
    exact (onlyNone j hj).trans (onlyNone k hk).symm
  · have hnot (j : I) : x.val.val j ≠ M.one := by
      rcases h.1 j with he|he|he <;> rw [he] <;> decide
    cases j with
    | none => simp [label,hnot] at hj
    | some j =>
      cases k with
      | none => simp [label,hnot] at hk
      | some k =>
        obtain ⟨i,b⟩ := j
        obtain ⟨l,c⟩ := k
        by_cases he : i=l
        · subst l
          cases b <;> cases c <;> simp_all [label]
        · rcases h.2 i l he with h0 | h0
          · cases b <;> simp [label,h0] at hj
          · cases c <;> simp [label,h0] at hk

#print axioms label_closedEmbedding
#print axioms label_support
end PartialPermutationCube

namespace PartialPermutationCube
open Set Topology MatrixUnitCube

/-- A separable family of points of a Sigma-product uses only countably
many coordinates. Equality on that set separates the whole family. -/
theorem countable_coordinates {X J : Type*} [TopologicalSpace X]
    (D : Set X) (hd : Dense D) (hc : D.Countable) (f : X → J → ℝ)
    (hf : Continuous f) (hs : ∀ x, {j | f x j ≠ 0}.Countable) :
    ∃ K : Set J, K.Countable ∧ ∀ x j, j ∉ K → f x j=0 := by
  let K := ⋃ x : D, {j | f x.val j ≠ 0}
  letI : Countable D := hc.to_subtype
  refine ⟨K,countable_iUnion (fun x => hs x.val),?_⟩
  intro x j hj
  have hclosed : IsClosed {x | f x j = 0} :=
    isClosed_eq ((continuous_apply j).comp hf) continuous_const
  apply closure_minimal (s := D) (t := {x | f x j = 0}) _ hclosed (hd x)
  intro y hy
  by_contra hn
  exact hj (mem_iUnion.mpr ⟨⟨y,hy⟩,hn⟩)

theorem bits_dense : ∃ D : Set (Index → Bool), D.Countable ∧ Dense D := by
  classical
  let bit (a : Dg) := decide (a.val = B.left)
  let encode (b : Bool) : Dg := if b then ⟨B.left,rfl⟩ else ⟨B.zero,rfl⟩
  have decode (b : Bool) : bit (encode b)=b := by cases b <;> decide
  let F (a : Index → Dg) : Index → Bool := fun i => bit (a i)
  have hF : Continuous F := continuous_pi (fun i =>
    (show Continuous bit from continuous_of_discreteTopology).comp (continuous_apply i))
  obtain ⟨D,_,hc,hd⟩ := diag_cube_separable
  refine ⟨F '' D,hc.image _,?_⟩
  intro b
  have he : F (fun i => encode (b i)) = b := funext (fun i => decode (b i))
  exact image_closure_subset_closure_image hF ⟨_,hd (mem_univ _),he⟩

theorem metric_fragments {X : Type*} [MetricSpace X] : Fragments (dist : X → X → ℝ) := by
  intro A hA ε hε
  obtain ⟨a,ha⟩ := hA
  refine ⟨Metric.ball a (ε/2),Metric.isOpen_ball,⟨a,ha,Metric.mem_ball_self (by positivity)⟩,?_⟩
  intro x hx y hy
  have h1 := Metric.mem_ball.mp hx.2
  have h2 := Metric.mem_ball.mp hy.2
  rw [dist_comm y a] at h2
  linarith [dist_triangle x a y]

theorem no_sigma_embedding {J : Type*} (f : PartialPermutationCube.Space Index → J → ℝ)
    (hf : Continuous f) (hi : Function.Injective f)
    (hs : ∀ x, {j | f x j ≠ 0}.Countable) : False := by
  classical
  obtain ⟨D,hc,hd⟩ := bits_dense
  let g : (Index → Bool) → J → ℝ := f ∘ units
  have hg : Continuous g := hf.comp units_closedEmbedding.continuous
  obtain ⟨K,hK,hzero⟩ := countable_coordinates D hd hc g hg (fun x => hs (units x))
  letI : Countable K := hK.to_subtype
  letI := TopologicalSpace.metrizableSpaceMetric (K → ℝ)
  let p (x : Index → Bool) (j : K) := g x j.val
  have hp : Continuous p := continuous_pi (fun j => (continuous_apply j.val).comp hg)
  have hinj : Function.Injective p := by
    intro x y he
    apply hi.comp units_closedEmbedding.injective
    change g x = g y
    funext j
    by_cases hj : j∈K
    · exact congrFun he ⟨j,hj⟩
    · rw [hzero x j hj,hzero y j hj]
  exact cube_not_fragmented (fun h => index_uncountable (countable_univ_iff.mp h)) _
    (fun x y h => dist_pos.mpr (hinj.ne h)) (fragments_pullback p hp dist metric_fragments)

theorem central_sigma_embedding (i₀ : Index) :
    ∃ f : PartialPermutationCube.Central Index → Option (Index × Bool) → ℝ,
      IsClosedEmbedding f ∧ ∀ x, {j | f x j ≠ 0}.Subsingleton := by
  classical
  let v : Bool → ℝ := fun b => if b then 1 else 0
  let f (x : PartialPermutationCube.Central Index) (j : Option (Index × Bool)) := v (label i₀ x j)
  have hC : IsClosed {x : PartialPermutationCube.Space Index | ∀ e : InverseFiber.Idem (PartialPermutationCube.Space Index), x*e.val=e.val*x} := by
    have he : {x : PartialPermutationCube.Space Index | ∀ e : InverseFiber.Idem (PartialPermutationCube.Space Index), x*e.val=e.val*x} =
        {x | x*x=x} := Set.ext (fun x => central_iff x)
    rw [he]
    exact isClosed_eq (continuous_id.mul continuous_id) continuous_id
  letI : CompactSpace (PartialPermutationCube.Central Index) := isCompact_iff_compactSpace.mp hC.isCompact
  refine ⟨f,Continuous.isClosedEmbedding ?_ ?_,?_⟩
  · exact continuous_pi (fun j => (show Continuous v from continuous_of_discreteTopology).comp
      ((continuous_apply j).comp (label_closedEmbedding i₀).continuous))
  · intro x y he
    apply (label_closedEmbedding i₀).injective
    funext j
    have hh := congrFun he j
    change v (label i₀ x j) = v (label i₀ y j) at hh
    cases hx : label i₀ x j <;> cases hy : label i₀ y j <;> simp_all [v]
  · intro x a ha b hb
    apply label_support i₀ x
    · cases h : label i₀ x a <;> simp_all [f,v]
    · cases h : label i₀ x b <;> simp_all [f,v]

#print axioms countable_coordinates
#print axioms bits_dense
#print axioms no_sigma_embedding
#print axioms central_sigma_embedding
end PartialPermutationCube

namespace PartialPermutationCube
open Set

theorem compact_inverse_witness (I : Type*) :
    CompactSpace (Space I) ∧ T2Space (Space I) ∧
      Continuous (fun p : Space I × Space I => p.1*p.2) ∧ Continuous (inverse : Space I → Space I) ∧
      ∀ x : Space I, ∃! y : Space I, x*y*x=x ∧ y*x*y=y := by
  refine ⟨inferInstance,inferInstance,continuous_mul,inverse_continuous,?_⟩
  intro x
  refine ⟨inverse x,⟨(data I).regular x,?_⟩,fun y hy => inverse_unique x y hy.1 hy.2⟩
  have h := (data I).regular (inverse x)
  change inverse x * inverse (inverse x) * inverse x = inverse x at h
  have hi : inverse (inverse x) = x := (data I).invol x
  simpa only [hi] using h

#print axioms compact_inverse_witness
end PartialPermutationCube


namespace PartialPermutationCube
open Set Topology

/-- A countable dense witness compresses every continuous map into a real
sigma-product to a countable set of coordinates. Injectivity survives. -/
theorem sigma_countable_factor {X J : Type*} [TopologicalSpace X]
    (D : Set X) (hd : Dense D) (hc : D.Countable)
    (f : X → J → ℝ) (hf : Continuous f) (hi : Function.Injective f)
    (hs : ∀ x, {j | f x j ≠ 0}.Countable) :
    ∃ K : Set J, K.Countable ∧
      Continuous (fun (x : X) (j : K) => f x j.val) ∧
      Function.Injective (fun (x : X) (j : K) => f x j.val) ∧
      ∀ x j, j ∉ K → f x j = 0 := by
  obtain ⟨K,hK,hzero⟩ := countable_coordinates D hd hc f hf hs
  refine ⟨K,hK,continuous_pi (fun j => (continuous_apply j.val).comp hf),?_,hzero⟩
  intro x y he
  apply hi
  funext j
  by_cases hj : j ∈ K
  · exact congrFun he ⟨j,hj⟩
  · rw [hzero x j hj,hzero y j hj]

/-- No compactness is needed to obtain a separating fragmenting distance. -/
theorem sigma_separable_fragments {X J : Type*} [TopologicalSpace X]
    (D : Set X) (hd : Dense D) (hc : D.Countable)
    (f : X → J → ℝ) (hf : Continuous f) (hi : Function.Injective f)
    (hs : ∀ x, {j | f x j ≠ 0}.Countable) :
    ∃ d : X → X → ℝ, (∀ x y, x ≠ y → 0 < d x y) ∧ Fragments d := by
  obtain ⟨K,hK,hp,hinj,_⟩ := sigma_countable_factor D hd hc f hf hi hs
  letI : Countable K := hK.to_subtype
  letI := TopologicalSpace.metrizableSpaceMetric (K → ℝ)
  let p (x : X) (j : K) := f x j.val
  refine ⟨fun x y => dist (p x) (p y),?_,?_⟩
  · intro x y h
    exact dist_pos.mpr (hinj.ne h)
  · exact fragments_pullback p hp dist metric_fragments

/-- In the compact case the compression recovers the original topology. -/
theorem sigma_separable_secondCountable {X J : Type*} [TopologicalSpace X]
    [CompactSpace X] (D : Set X) (hd : Dense D) (hc : D.Countable)
    (f : X → J → ℝ) (hf : Continuous f) (hi : Function.Injective f)
    (hs : ∀ x, {j | f x j ≠ 0}.Countable) : SecondCountableTopology X := by
  obtain ⟨K,hK,hp,hinj,_⟩ := sigma_countable_factor D hd hc f hf hi hs
  letI : Countable K := hK.to_subtype
  exact (hp.isClosedEmbedding hinj).isEmbedding.secondCountableTopology

#print axioms sigma_countable_factor
#print axioms sigma_separable_fragments
#print axioms sigma_separable_secondCountable
end PartialPermutationCube


namespace JumpGroups
open Set Topology PartialPermutationCube
variable {E I : Type*} [LinearOrder E]

/-- At coordinate i, the group Z/2 appears at the principal cut p i;
its nonidentity element is allowed only at the cut itself. -/
def Allowed (a e : E) (m : M) : Prop :=
  (m = .zero ∧ ¬ a ≤ e) ∨ (m = .one ∧ a ≤ e) ∨ (m = .swap ∧ e = a)

theorem allowed_mul (a e f : E) (m n : M)
    (hm : Allowed a e m) (hn : Allowed a f n) :
    Allowed a (min e f) (m*n) := by
  rcases hm with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨zero_left _,fun h => he (le_trans h (min_le_left _ _))⟩
  · rcases hn with ⟨rfl,hf⟩ | ⟨rfl,hf⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,fun h => hf (le_trans h (min_le_right _ _))⟩
    · exact Or.inr (Or.inl ⟨rfl,le_min he hf⟩)
    · exact Or.inr (Or.inr ⟨rfl,min_eq_right he⟩)
  · rcases hn with ⟨rfl,hf⟩ | ⟨rfl,hf⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,fun h => hf (le_trans h (min_le_right _ _))⟩
    · exact Or.inr (Or.inr ⟨rfl,min_eq_left hf⟩)
    · exact Or.inr (Or.inl ⟨rfl,le_min le_rfl le_rfl⟩)

def Space (p : I → E) := {x : E × (I → M) // ∀ i, Allowed (p i) x.1 (x.2 i)}

instance (p : I → E) : Semigroup (Space p) where
  mul x y := ⟨(min x.val.1 y.val.1,fun i => x.val.2 i * y.val.2 i),
    fun i => allowed_mul _ _ _ _ _ (x.property i) (y.property i)⟩
  mul_assoc x y z := by
    apply Subtype.ext
    exact Prod.ext (min_assoc _ _ _) (funext (fun i => mul_assoc _ _ _))

noncomputable def base (p : I → E) (e : E) : Space p := by
  classical
  refine ⟨(e,fun i => if p i ≤ e then .one else .zero),?_⟩
  intro i
  by_cases h : p i ≤ e
  · exact Or.inr (Or.inl ⟨if_pos h,h⟩)
  · exact Or.inl ⟨if_neg h,h⟩

noncomputable def mark (p : I → E) (i : I) : Space p := by
  classical
  refine ⟨(p i,fun j => if j=i then .swap else (base p (p i)).val.2 j),?_⟩
  intro j
  by_cases h : j=i
  · subst j
    exact Or.inr (Or.inr ⟨if_pos rfl,rfl⟩)
  · simpa only [if_neg h] using (base p (p i)).property j

theorem allowed_reg {a e : E} {m : M} (h : Allowed a e m) : m*m*m=m := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

theorem allowed_comm {a e f : E} {m n : M} (h : Allowed a e m) (k : Allowed a f n) :
    m*n=n*m := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    rcases k with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

theorem comm (p : I → E) (x y : Space p) : x*y=y*x := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (funext (fun i => allowed_comm (x.property i) (y.property i)))

def data (p : I → E) : InverseFiber.InverseData (Space p) where
  inv := id
  invol _ := rfl
  rev x y := comm p x y
  regular x := by
    apply Subtype.ext
    exact Prod.ext (by change min (min x.val.1 x.val.1) x.val.1 = x.val.1; simp) (funext (fun i => allowed_reg (x.property i)))

theorem inverse_unique (p : I → E) (x y : Space p) (h : x*y*x=x) (k : y*x*y=y) :
    y=x := by
  apply Subtype.ext
  apply Prod.ext
  · have h₁ := congrArg (fun z : Space p => z.val.1) h
    have h₂ := congrArg (fun z : Space p => z.val.1) k
    change min (min x.val.1 y.val.1) x.val.1=x.val.1 at h₁
    change min (min y.val.1 x.val.1) y.val.1=y.val.1 at h₂
    exact le_antisymm (h₂ ▸ le_trans (min_le_left _ _) (min_le_right _ _))
      (h₁ ▸ le_trans (min_le_left _ _) (min_le_right _ _))
  · funext i
    have h₁ := congrArg (fun z : Space p => z.val.2 i) h
    have h₂ := congrArg (fun z : Space p => z.val.2 i) k
    change x.val.2 i*y.val.2 i*x.val.2 i=x.val.2 i at h₁
    change y.val.2 i*x.val.2 i*y.val.2 i=y.val.2 i at h₂
    have he := unique_rev _ _ h₁ h₂
    rcases x.property i with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨hh,_⟩ <;> simpa [hh,rev] using he

theorem nonswap_base (p : I → E) (x : Space p) (i : I) (h : x.val.2 i ≠ .swap) :
    x.val.2 i = (base p x.val.1).val.2 i := by
  classical
  rcases x.property i with ⟨hm,he⟩ | ⟨hm,he⟩ | ⟨hm,_⟩
  · simpa [base,he] using hm
  · simpa [base,he] using hm
  · exact False.elim (h hm)

theorem shape (p : I → E) (hp : Function.Injective p) (x : Space p) :
    x=base p x.val.1 ∨ ∃ i, x=mark p i := by
  classical
  by_cases h : ∃ i, x.val.2 i=.swap
  · obtain ⟨i,hi⟩ := h
    have he : x.val.1=p i := by
      rcases x.property i with ⟨hm,_⟩ | ⟨hm,_⟩ | ⟨_,he⟩
      · rw [hi] at hm; cases hm
      · rw [hi] at hm; cases hm
      · exact he
    refine Or.inr ⟨i,Subtype.ext (Prod.ext he (funext (fun j => ?_)))⟩
    by_cases hj : j=i
    · subst j; simpa [mark] using hi
    · have hn : x.val.2 j ≠ .swap := by
        intro hs
        rcases x.property j with ⟨hm,_⟩ | ⟨hm,_⟩ | ⟨_,he'⟩
        · rw [hs] at hm; cases hm
        · rw [hs] at hm; cases hm
        · exact hj (hp (he'.symm.trans he))
      simpa [mark,hj,he] using nonswap_base p x j hn
  · push_neg at h
    exact Or.inl (Subtype.ext (Prod.ext rfl (funext (fun i => nonswap_base p x i (h i)))))

section Topology
variable [TopologicalSpace E] [T2Space E] [CompactSpace E]

instance (p : I → E) : TopologicalSpace (Space p) := inferInstanceAs
  (TopologicalSpace {x : E × (I → M) // ∀ i, Allowed (p i) x.1 (x.2 i)})

omit [CompactSpace E] in
theorem closed_space (p : I → E) (hc : ∀ i, IsClopen {e : E | p i ≤ e}) :
    IsClosed {x : E × (I → M) | ∀ i, Allowed (p i) x.1 (x.2 i)} := by
  have he : {x : E × (I → M) | ∀ i, Allowed (p i) x.1 (x.2 i)} =
      ⋂ i, (({x : E × (I → M) | x.2 i=M.zero} ∩ {x | p i ≤ x.1}ᶜ) ∪
      ({x | x.2 i=M.one} ∩ {x | p i ≤ x.1}) ∪ ({x | x.2 i=M.swap} ∩ {x | x.1=p i})) := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,mem_union,mem_inter_iff,mem_compl_iff,Allowed]
    exact forall_congr' (fun _ => or_assoc.symm)
  rw [he]
  apply isClosed_iInter
  intro i
  have hv (m : M) : IsClosed {x : E × (I → M) | x.2 i=m} :=
    isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
  have hcut : IsClosed {x : E × (I → M) | p i ≤ x.1} := (hc i).1.preimage continuous_fst
  have hcut' : IsClosed {x : E × (I → M) | p i ≤ x.1}ᶜ :=
    ((hc i).2.preimage continuous_fst).isClosed_compl
  exact ((hv _).inter hcut').union ((hv _).inter hcut) |>.union
    ((hv _).inter (isClosed_eq continuous_fst continuous_const))

theorem compact_space (p : I → E) (hc : ∀ i, IsClopen {e : E | p i ≤ e}) :
    CompactSpace (Space p) := isCompact_iff_compactSpace.mp (closed_space p hc).isCompact

omit [T2Space E] [CompactSpace E] in
theorem mark_open (p : I → E) (hp : Function.Injective p) (i : I) :
    IsOpen ({mark p i} : Set (Space p)) := by
  classical
  have he : {mark p i} = {x : Space p | x.val.2 i=M.swap} := by
    ext x
    constructor
    · intro hx; have hx' : x=mark p i := hx
      simp [hx',mark]
    · intro hx
      change x.val.2 i=M.swap at hx
      rcases shape p hp x with h | ⟨j,h⟩
      · have bad : (base p x.val.1).val.2 i=M.swap := h ▸ hx
        by_cases he : p i ≤ x.val.1 <;> simp [base,he] at bad
      · have hij : i=j := by
          by_contra hn
          rw [h] at hx
          by_cases he : p i ≤ p j <;> simp [mark,hn,base,he] at hx
        subst j
        exact h
  rw [he]
  have hs : Continuous (fun x : Space p => x.val.2) := continuous_snd.comp
    (continuous_subtype_val : Continuous (fun x : Space p => x.val))
  have hv : Continuous (fun x : Space p => x.val.2 i) := (continuous_apply i).comp hs
  exact (isOpen_discrete ({M.swap} : Set M)).preimage hv

end Topology
#print axioms allowed_mul
#print axioms data
#print axioms inverse_unique
#print axioms shape
#print axioms closed_space
#print axioms compact_space
#print axioms mark_open
end JumpGroups


namespace JumpGroups
open Set Topology PartialPermutationCube
variable {E I : Type*} [LinearOrder E]

theorem idem_base (p : I → E) (x : Space p) (hx : x*x=x) :
    x=base p x.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  funext i
  apply nonswap_base
  intro hi
  have h := congrArg (fun z : Space p => z.val.2 i) hx
  change x.val.2 i*x.val.2 i=x.val.2 i at h
  rw [hi] at h
  cases h

theorem base_idem (p : I → E) (e : E) : base p e * base p e = base p e := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · change min e e=e
    simp
  · funext i
    change (if p i ≤ e then M.one else M.zero) * (if p i ≤ e then M.one else M.zero) =
      (if p i ≤ e then M.one else M.zero)
    split <;> rfl

theorem fiber_two (p : I → E) (hp : Function.Injective p) (e : E) :
    ∃ F : Finset (Space p), F.card ≤ 2 ∧ ∀ x : Space p, x.val.1=e → x∈F := by
  classical
  by_cases h : ∃ i, p i=e
  · obtain ⟨i,hi⟩ := h
    refine ⟨{base p e,mark p i},?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)

    · intro x hx
      rcases shape p hp x with hh | ⟨j,hj⟩
      · exact Finset.mem_insert.mpr (Or.inl (by simpa [hx] using hh))
      · have he : x.val.1=p j := congrArg (fun z : Space p => z.val.1) hj
        have hj' : j=i := hp (he.symm.trans (hx.trans hi.symm))
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by simpa [hj'] using hj)))
  · refine ⟨{base p e},by simp,?_⟩
    intro x hx
    rcases shape p hp x with hh | ⟨j,hj⟩
    · simpa [hx] using hh
    · exact False.elim (h ⟨j,(congrArg (fun z : Space p => z.val.1) hj).symm.trans hx⟩)

section Topology
variable [TopologicalSpace E] [T2Space E] [CompactSpace E]

omit [T2Space E] [CompactSpace E] in
theorem base_cont (p : I → E) (hc : ∀ i, IsClopen {e : E | p i ≤ e}) :
    Continuous (base p) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_id.prodMk
  apply continuous_pi
  intro i
  apply continuous_def.mpr
  intro U _
  change IsOpen {e : E | (if p i ≤ e then M.one else M.zero) ∈ U}
  by_cases h1 : M.one ∈ U <;> by_cases h0 : M.zero ∈ U
  · have he : {e : E | (if p i ≤ e then M.one else M.zero) ∈ U} = univ := by
      ext e; by_cases h : p i ≤ e <;> simp [h,h1,h0]
    rw [he]; exact isOpen_univ
  · have he : {e : E | (if p i ≤ e then M.one else M.zero) ∈ U} = {e | p i ≤ e} := by
      ext e; by_cases h : p i ≤ e <;> simp [h,h1,h0]
    rw [he]; exact (hc i).2
  · have he : {e : E | (if p i ≤ e then M.one else M.zero) ∈ U} = {e | p i ≤ e}ᶜ := by
      ext e; by_cases h : p i ≤ e <;> simp [h,h1,h0]
    rw [he]; exact (hc i).1.isOpen_compl
  · have he : {e : E | (if p i ≤ e then M.one else M.zero) ∈ U} = ∅ := by
      ext e; by_cases h : p i ≤ e <;> simp [h,h1,h0]
    rw [he]; exact isOpen_empty

omit [T2Space E] [CompactSpace E] in
theorem base_mul_cont (p : I → E)
    (hm : Continuous (fun q : E × E => min q.1 q.2)) :
    Continuous (fun q : Space p × Space p => q.1*q.2) := by
  apply Continuous.subtype_mk
  have hb : Continuous (fun x : Space p => x.val.1) :=
    continuous_fst.comp (continuous_subtype_val : Continuous (fun x : Space p => x.val))
  have hv : Continuous (fun x : Space p => x.val.2) :=
    continuous_snd.comp (continuous_subtype_val : Continuous (fun x : Space p => x.val))
  have hx : Continuous (fun q : Space p × Space p => min q.1.val.1 q.2.val.1) :=
    hm.comp ((hb.comp continuous_fst).prodMk (hb.comp continuous_snd))
  refine hx.prodMk (continuous_pi (fun i => ?_))
  have hvi : Continuous (fun x : Space p => x.val.2 i) := (continuous_apply i).comp hv
  exact (show Continuous (fun q : M × M => q.1*q.2) from continuous_of_discreteTopology).comp
    ((hvi.comp continuous_fst).prodMk (hvi.comp continuous_snd))

omit [TopologicalSpace E] [T2Space E] [CompactSpace E] in
theorem marks_injective (p : I → E) (hp : Function.Injective p) :
    Function.Injective (mark p) := fun _ _ h => hp (congrArg (fun z : Space p => z.val.1) h)

omit [T2Space E] [CompactSpace E] in
/-- Isolated jump markers obstruct separability, despite two-point level fibers. -/
theorem not_relSep (p : I → E) (hp : Function.Injective p) (hI : ¬ Countable I) :
    ¬ InverseFiber.RelSep (univ : Set (Space p)) := by
  rintro ⟨D,_,hd,hcl⟩
  have hsub : range (mark p) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,hxD⟩ := mem_closure_iff.mp (hcl (mem_univ _)) {mark p i}
      (mark_open p hp i) (mem_singleton _)
    simpa only [mem_singleton_iff.mp hx] using hxD
  letI : Countable (range (mark p)) := (hd.mono hsub).to_subtype
  let f : I → range (mark p) := fun i => ⟨mark p i,mem_range_self i⟩
  have hf : Function.Injective f := fun i j h => marks_injective p hp (congrArg Subtype.val h)
  exact hI hf.countable

end Topology
#print axioms idem_base
#print axioms base_idem
#print axioms fiber_two
#print axioms base_cont
#print axioms base_mul_cont
#print axioms not_relSep
end JumpGroups


namespace InverseFiber
open Set Topology

/-- A countable set of labels sees a relative subset densely. -/
def RelativeFiberWitness {X T : Type*} [TopologicalSpace X] (f : X → T) (A : Set X) : Prop :=
  ∃ J : Set T, J.Countable ∧ A ⊆ closure (A ∩ f ⁻¹' J)

/-- Exact relative compression, without continuity or openness of the label map. -/
theorem relSep_iff_relativeFiberWitness {X T : Type*} [TopologicalSpace X]
    (f : X → T) (A : Set X) (h : ∀ t : T, RelSep (A ∩ f ⁻¹' {t})) :
    RelSep A ↔ RelativeFiberWitness f A := by
  constructor
  · rintro ⟨D,hDA,hDc,hcl⟩
    refine ⟨f '' D,hDc.image f,?_⟩
    apply hcl.trans
    apply closure_mono
    exact fun x hx => ⟨hDA hx,x,hx,rfl⟩
  · rintro ⟨J,hJ,hcl⟩
    letI : Countable J := hJ.to_subtype
    let B : J → Set X := fun t => A ∩ f ⁻¹' {t.val}
    have he : (⋃ t, B t) = A ∩ f ⁻¹' J := by
      ext x
      constructor
      · intro hx
        obtain ⟨t,ht⟩ := mem_iUnion.mp hx
        have heq : f x=t.val := ht.2
        refine ⟨ht.1,?_⟩
        change f x ∈ J
        rw [heq]
        exact t.property
      · intro hx
        exact mem_iUnion.mpr ⟨⟨f x,hx.2⟩,hx.1,rfl⟩
    obtain ⟨D,hD,hDc,hcov⟩ := relSep_iUnion B (fun t => h t.val)
    rw [he] at hD hcov
    exact ⟨D,hD.trans inter_subset_left,hDc,hcl.trans (closure_minimal hcov isClosed_closure)⟩

theorem herRelSep_iff_relativeFiberWitness {X T : Type*} [TopologicalSpace X]
    (f : X → T) (A : Set X) (h : ∀ t : T, HerRelSep (A ∩ f ⁻¹' {t})) :
    HerRelSep A ↔ ∀ B ⊆ A, RelativeFiberWitness f B := by
  have hf (B : Set X) (hB : B ⊆ A) (t : T) : RelSep (B ∩ f ⁻¹' {t}) :=
    h t _ (inter_subset_inter hB (Subset.rfl))
  constructor
  · intro ha B hB
    exact (relSep_iff_relativeFiberWitness f B (hf B hB)).mp (ha B hB)
  · intro ha B hB
    exact (relSep_iff_relativeFiberWitness f B (hf B hB)).mpr (ha B hB)

universe w

theorem relCCC_of_relativeFiberWitness {X T : Type w} [TopologicalSpace X]
    (f : X → T) (A : Set X) (h : ∀ t : T, RelCCC (A ∩ f ⁻¹' {t}))
    (hw : RelativeFiberWitness f A) : RelCCC A := by
  obtain ⟨J,hJ,hcl⟩ := hw
  letI : Countable J := hJ.to_subtype
  let B : J → Set X := fun t => A ∩ f ⁻¹' {t.val}
  apply relCCC_dense_traces (J := J) A B (fun _ => inter_subset_left) _ (fun t => h t.val)
  apply hcl.trans
  apply closure_mono
  intro x hx
  exact mem_iUnion.mpr ⟨⟨f x,hx.2⟩,hx.1,rfl⟩

#print axioms relSep_iff_relativeFiberWitness
#print axioms herRelSep_iff_relativeFiberWitness
#print axioms relCCC_of_relativeFiberWitness
end InverseFiber

namespace OneSidedDensity
open Set Topology InverseFiber

def RightGap (A : Set ℝ) : Set ℝ :=
  {x ∈ A | ∃ b : ℝ, x<b ∧ ∀ y∈A, x<y → b≤y}

theorem rightGap_countable (A : Set ℝ) : (RightGap A).Countable := by
  classical
  have hg (x : RightGap A) : ∃ q : ℚ, x.val < (q:ℝ) ∧
      ∀ y∈A, x.val<y → (q:ℝ)<y := by
    obtain ⟨b,hb,hgap⟩ := x.property.2
    obtain ⟨q,hxq,hqb⟩ := exists_rat_btwn hb
    exact ⟨q,hxq,fun y hy hxy => hqb.trans_le (hgap y hy hxy)⟩
  choose q hq hsep using hg
  have hi : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact False.elim (not_lt_of_ge (le_of_lt (hq y)) (he ▸ hsep x y.val y.property.1 h))
    · exact h
    · exact False.elim (not_lt_of_ge (le_of_lt (hq x)) (he.symm ▸ hsep y x.val x.property.1 h))
  letI : Countable (RightGap A) := hi.countable
  exact Set.to_countable _

/-- Every one-sided continuous real parametrization has hereditarily
separable image. No global continuity for the Euclidean topology is assumed. -/
theorem right_image_HS {X : Type*} [TopologicalSpace X] (f : ℝ → X)
    (h : ∀ a : ℝ, ∀ U : Set X, IsOpen U → f a∈U →
      ∃ b>a, ∀ t : ℝ, a≤t → t<b → f t∈U) :
    HerRelSep (range f) := by
  intro B hB
  let A : Set ℝ := f ⁻¹' B
  obtain ⟨D,hDA,hDc,hDcl⟩ := InverseFiber.model_relSep A
  let W := D ∪ RightGap A
  have hW : W ⊆ A := union_subset hDA (fun _ hx => hx.1)
  refine ⟨f '' W,?_,(hDc.union (rightGap_countable A)).image _,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hW ha
  · intro x hx
    obtain ⟨a,rfl⟩ := hB hx
    have ha : a∈A := hx
    apply mem_closure_iff.mpr
    intro U hU hfU
    obtain ⟨b,hab,hb⟩ := h a U hU hfU
    by_cases hg : a∈RightGap A
    · exact ⟨f a,hfU,a,Or.inr hg,rfl⟩
    · have hsome : ∃ y∈A, a<y ∧ y<b := by
        by_contra hn
        apply hg
        refine ⟨ha,b,hab,?_⟩
        intro y hy hay
        exact le_of_not_gt (fun hyb => hn ⟨y,hy,hay,hyb⟩)
      obtain ⟨y,hy,hay,hyb⟩ := hsome
      obtain ⟨t,ht,htD⟩ := mem_closure_iff.mp (hDcl hy) (Ioo a b) isOpen_Ioo ⟨hay,hyb⟩
      exact ⟨f t,hb t ht.1.le ht.2,t,Or.inl htD,rfl⟩

#print axioms rightGap_countable
#print axioms right_image_HS
end OneSidedDensity


namespace JumpGroups
open Set Topology InverseFiber PartialPermutationCube
variable {E I : Type*} [LinearOrder E]

theorem square_base (p : I → E) (x : Space p) :
    x*x=base p x.val.1 := by
  have h : x*x*x=x := (data p).regular x
  have hi : (x*x)*(x*x)=x*x := by rw [← mul_assoc,h]
  have he := idem_base p (x*x) hi
  change x*x=base p (min x.val.1 x.val.1) at he
  simpa using he

theorem base_mul (p : I → E) (e f : E) :
    base p e * base p f = base p (min e f) := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i
    change (if p i ≤ e then M.one else M.zero) * (if p i ≤ f then M.one else M.zero) =
      (if p i ≤ min e f then M.one else M.zero)
    by_cases he : p i ≤ e <;> by_cases hf : p i ≤ f <;> simp [he,hf,le_min_iff] <;> rfl

theorem idempotents_product_select (p : I → E) (x y : Idem (Space p)) :
    x.val*y.val=x.val ∨ x.val*y.val=y.val := by
  have hx := idem_base p x.val x.property
  have hy := idem_base p y.val y.property
  rcases le_total x.val.val.1 y.val.val.1 with h|h
  · left
    calc
      _ = base p x.val.val.1 * base p y.val.val.1 := congrArg₂ (·*·) hx hy
      _ = base p x.val.val.1 := by rw [base_mul,min_eq_left h]
      _ = x.val := hx.symm
  · right
    calc
      _ = base p x.val.val.1 * base p y.val.val.1 := congrArg₂ (·*·) hx hy
      _ = base p y.val.val.1 := by rw [base_mul,min_eq_right h]
      _ = y.val := hy.symm

section Topology
variable [TopologicalSpace E]

theorem group_HS (p : I → E) (hp : Function.Injective p) (a : Space p) :
    HerRelSep (Fiber (data p) (target (data p) a) (target (data p) a)) := by
  intro A hA
  obtain ⟨F,_,hF⟩ := fiber_two p hp a.val.1
  have hs : A ⊆ (F : Set (Space p)) := by
    intro x hx
    have he : x*x=a*a := (hA hx).1
    have hh := congrArg (fun z : Space p => z.val.1) he
    change min x.val.1 x.val.1 = min a.val.1 a.val.1 at hh
    exact hF x (by simpa using hh)
  exact ⟨A,Subset.rfl,F.finite_toSet.countable.mono hs,subset_closure⟩

noncomputable def baseIndex (p : I → E) (e : E) : Idem (Space p) :=
  ⟨base p e,base_idem p e⟩

theorem idem_HS (p : I → E) (hc : ∀ i, IsClopen {e : E | p i ≤ e})
    (hHS : HerRelSep (univ : Set E)) :
    HerRelSep (univ : Set (Idem (Space p))) := by
  have hcont : Continuous (baseIndex p) := (base_cont p hc).subtype_mk _
  have he : baseIndex p '' (univ : Set E) = (univ : Set (Idem (Space p))) := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨x.val.val.1,mem_univ _,Subtype.ext (idem_base p x.val x.property).symm⟩
  rw [← he]
  exact herRelSep_image (baseIndex p) hcont _ hHS

def idemProd (p : I → E) (a b : Idem (Space p)) : Idem (Space p) :=
  ⟨a.val*b.val,by
    rcases idempotents_product_select p a b with h|h
    · rw [h]; exact a.property
    · rw [h]; exact b.property⟩

omit [TopologicalSpace E] in
theorem idem_local_meet (p : I → E) (V : Set (Idem (Space p))) :
    ∀ a∈V, ∀ b∈V, idemProd p a b ∈ V := by
  intro a ha b hb
  rcases idempotents_product_select p a b with h|h
  · have he : idemProd p a b = a := Subtype.ext h
    rw [he]; exact ha
  · have he : idemProd p a b = b := Subtype.ext h
    rw [he]; exact hb

end Topology

section Integrated
variable [TopologicalSpace E] [T2Space E] [CompactSpace E]

/-- Generic negative hereditary transfer theorem; the explicit split interval
must still be supplied to obtain the unconditional numbered example. -/
theorem hereditary_counterexample (p : I → E) (hp : Function.Injective p)
    (hI : ¬ Countable I) (hc : ∀ i, IsClopen {e : E | p i ≤ e})
    (hm : Continuous (fun q : E × E => min q.1 q.2))
    (hHS : HerRelSep (univ : Set E)) :
    CompactSpace (Space p) ∧ T2Space (Space p) ∧
    Continuous (fun q : Space p × Space p => q.1*q.2) ∧
    Continuous (data p).inv ∧
    (∀ x : Space p, ∃! y, x*y*x=x ∧ y*x*y=y) ∧
    HerRelSep (univ : Set (Idem (Space p))) ∧
    (∀ a : Space p, HerRelSep (Fiber (data p) (target (data p) a) (target (data p) a))) ∧
    ¬ RelSep (univ : Set (Space p)) := by
  letI : T2Space (Space p) := inferInstanceAs
    (T2Space {x : E × (I → M) // ∀ i, Allowed (p i) x.1 (x.2 i)})
  refine ⟨compact_space p hc,inferInstance,base_mul_cont p hm,continuous_id,?_,
    idem_HS p hc hHS,group_HS p hp,not_relSep p hp hI⟩
  intro x
  have hr : x*x*x=x := (data p).regular x
  exact ⟨x,⟨hr,hr⟩,fun y hy => inverse_unique p x y hy.1 hy.2⟩

end Integrated
#print axioms square_base
#print axioms base_mul
#print axioms idempotents_product_select
#print axioms group_HS
#print axioms idem_HS
#print axioms idem_local_meet
#print axioms hereditary_counterexample
end JumpGroups


namespace SplitCuts
open Set Topology InverseFiber PartialPermutationCube

abbrev Cut := {f : ℝ → Bool // Antitone f}

theorem true_le_eq : ∀ b : Bool, true ≤ b → b=true := by decide

theorem cut_total (x y : Cut) : x ≤ y ∨ y ≤ x := by
  classical
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    change ¬ (∀ i, x.val i ≤ y.val i) at h
    obtain ⟨a,ha⟩ := not_forall.mp h
    change ∀ i, y.val i ≤ x.val i
    intro b
    by_contra hb
    rcases le_total a b with hab | hba
    · have hy := y.property hab
      cases hxa : x.val a <;> cases hya : y.val a <;>
        cases hxb : x.val b <;> cases hyb : y.val b <;>
        simp_all
      exact (show ¬ true ≤ false by decide) hy
    · have hx := x.property hba
      cases hxa : x.val a <;> cases hya : y.val a <;>
        cases hxb : x.val b <;> cases hyb : y.val b <;>
        simp_all
      exact (show ¬ true ≤ false by decide) hx

noncomputable instance : LinearOrder Cut :=
  { (inferInstance : PartialOrder Cut) with
    le_total := cut_total
    toDecidableLE := Classical.decRel _ }

theorem closed_cut : IsClosed {f : ℝ → Bool | Antitone f} := by
  have he : {f : ℝ → Bool | Antitone f} =
      ⋂ a : ℝ, ⋂ b : ℝ, ⋂ (_ : a≤b), {f | f b ≤ f a} := by
    ext f
    simp [Antitone]
  rw [he]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  apply isClosed_iInter
  intro _
  have ha : Continuous (fun f : ℝ → Bool => f a) := continuous_apply a
  have hb : Continuous (fun f : ℝ → Bool => f b) := continuous_apply b
  exact (isClosed_discrete ({p : Bool×Bool | p.2 ≤ p.1} : Set (Bool×Bool))).preimage (ha.prodMk hb)

instance : CompactSpace Cut := isCompact_iff_compactSpace.mp closed_cut.isCompact

noncomputable def weak (a : ℝ) : Cut := by
  classical
  refine ⟨fun t => decide (t≤a),?_⟩
  intro i j hij
  by_cases hj : j≤a
  · simp [hj,hij.trans hj]
  · simp [hj]

noncomputable def strict (a : ℝ) : Cut := by
  classical
  refine ⟨fun t => decide (t<a),?_⟩
  intro i j hij
  by_cases hj : j<a
  · simp [hj,hij.trans_lt hj]
  · simp [hj]

theorem weak_le_iff (a : ℝ) (x : Cut) : weak a ≤ x ↔ x.val a=true := by
  classical
  constructor
  · intro h
    have hh := h a
    change decide (a≤a) ≤ x.val a at hh
    exact true_le_eq _ (by simpa using hh)
  · intro h i
    change decide (i≤a) ≤ x.val i
    by_cases hi : i≤a
    · have hh := x.property hi
      rw [h] at hh
      simpa [hi] using hh
    · simp [hi]

theorem weak_injective : Function.Injective weak := by
  intro a b h
  have he (i : ℝ) := congrArg (fun x : Cut => x.val i) h
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh := he b
    simp [weak,not_le_of_gt hab] at hh
  · exact hab
  · have hh := he a
    simp [weak,not_le_of_gt hab] at hh

theorem weak_clopen (a : ℝ) : IsClopen {x : Cut | weak a ≤ x} := by
  have he : {x : Cut | weak a ≤ x} = {x | x.val a=true} :=
    Set.ext (fun x => weak_le_iff a x)
  rw [he]
  have hc : Continuous (fun x : Cut => x.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hc,
    (isOpen_discrete ({true} : Set Bool)).preimage hc⟩

theorem min_eval (x y : Cut) (i : ℝ) :
    (min x y).val i = min (x.val i) (y.val i) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (h i)]
  · rw [min_eq_right h,min_eq_right (h i)]

theorem min_cont : Continuous (fun q : Cut×Cut => min q.1 q.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc : Continuous (fun x : Cut => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have he : (fun q : Cut×Cut => (min q.1 q.2).val i) =
      fun q => min (q.1.val i) (q.2.val i) := funext (fun q => min_eval q.1 q.2 i)
  change Continuous (fun q : Cut×Cut => (min q.1 q.2).val i)
  rw [he]
  exact (show Continuous (fun q : Bool×Bool => min q.1 q.2) from continuous_of_discreteTopology).comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

/-- Finite coordinate tests turn coordinatewise right-local constancy
into right-local continuity in the product subspace. -/
theorem right_from_coordinates (f : ℝ → Cut)
    (h : ∀ a i : ℝ, ∃ b>a, ∀ t : ℝ, a≤t → t<b → (f t).val i=(f a).val i) :
    ∀ a : ℝ, ∀ U : Set Cut, IsOpen U → f a∈U →
      ∃ b>a, ∀ t : ℝ, a≤t → t<b → f t∈U := by
  classical
  intro a U hU ha
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hU
  have hva : (f a).val ∈ V := by rw [← hEq] at ha; exact ha
  obtain ⟨F,hF⟩ := cyl_base V hV (f a).val hva
  have hfinite : ∀ F : Finset ℝ, ∃ b>a, ∀ t : ℝ, a≤t → t<b →
      ∀ i∈F, (f t).val i=(f a).val i := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨a+1,by linarith,by simp⟩
    | @insert i F hi ih =>
      obtain ⟨b,hb,hbb⟩ := ih
      obtain ⟨c,hc,hcc⟩ := h a i
      refine ⟨min b c,lt_min hb hc,?_⟩
      intro t hat ht j hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · subst j
        exact hcc t hat (ht.trans_le (min_le_right _ _))
      · exact hbb t hat (ht.trans_le (min_le_left _ _)) j hj
  obtain ⟨b,hb,hlocal⟩ := hfinite F
  refine ⟨b,hb,?_⟩
  intro t hat htb
  rw [← hEq]
  exact hF (fun i hi => hlocal t hat htb i hi)

theorem weak_HS : HerRelSep (range weak) := by
  apply OneSidedDensity.right_image_HS weak (right_from_coordinates weak ?_)
  intro a i
  by_cases hi : i≤a
  · refine ⟨a+1,by linarith,?_⟩
    intro t hat _
    simp [weak,hi,hi.trans hat]
  · refine ⟨i,lt_of_not_ge hi,?_⟩
    intro t _ ht
    simp [weak,hi,not_le_of_gt ht]

theorem strict_HS : HerRelSep (range (fun a : ℝ => strict (-a))) := by
  apply OneSidedDensity.right_image_HS _ (right_from_coordinates _ ?_)
  intro a i
  by_cases hi : i < -a
  · refine ⟨-i,by linarith,?_⟩
    intro t _ ht
    have hh : i < -t := by linarith
    simp [strict,hi,hh]
  · refine ⟨a+1,by linarith,?_⟩
    intro t hat _
    have hh : ¬ i < -t := by linarith [le_of_not_gt hi]
    simp [strict,hi,hh]

def bottom : Cut := ⟨fun _ => false,fun _ _ _ => le_rfl⟩
def top : Cut := ⟨fun _ => true,fun _ _ _ => le_rfl⟩

/-- Every initial Boolean cut is empty, full, strict, or weak at
the supremum of the true coordinates. -/
theorem cut_shape (x : Cut) :
    x=bottom ∨ x=top ∨ (∃ a : ℝ, x=weak a) ∨ (∃ a : ℝ, x=strict a) := by
  classical
  let A : Set ℝ := {r | x.val r=true}
  by_cases hA : A.Nonempty
  · by_cases hb : BddAbove A
    · let c := sSup A
      have htrue (r : ℝ) (hr : r<c) : x.val r=true := by
        have hs : ∃ s∈A, r<s := by
          by_contra hn
          have hupper : ∀ s∈A, s≤r := by
            intro s hs
            by_contra h
            exact hn ⟨s,hs,lt_of_not_ge h⟩
          exact not_lt_of_ge (csSup_le hA hupper) hr
        obtain ⟨s,hs,hrs⟩ := hs
        have hh := x.property hrs.le
        change x.val s=true at hs
        rw [hs] at hh
        exact true_le_eq _ hh
      have hfalse (r : ℝ) (hr : c<r) : x.val r=false := by
        cases h : x.val r
        · rfl
        · exact False.elim (not_lt_of_ge (le_csSup hb (show r∈A from h)) hr)
      cases hc : x.val c
      · refine Or.inr (Or.inr (Or.inr ⟨c,Subtype.ext (funext (fun r => ?_))⟩))
        change x.val r = decide (r<c)
        rcases lt_trichotomy r c with hr | hr | hr
        · simp [hr,htrue r hr]
        · subst r; simp [hc]
        · simp [not_lt_of_ge hr.le,hfalse r hr]
      · refine Or.inr (Or.inr (Or.inl ⟨c,Subtype.ext (funext (fun r => ?_))⟩))
        change x.val r = decide (r≤c)
        rcases lt_trichotomy r c with hr | hr | hr
        · simp [hr.le,htrue r hr]
        · subst r; simp [hc]
        · simp [not_le_of_gt hr,hfalse r hr]
    · right; left
      apply Subtype.ext
      funext r
      change x.val r=true
      have hs : ∃ s∈A, r<s := by
        apply Classical.byContradiction
        intro hn
        apply hb
        refine ⟨r,?_⟩
        intro s hs
        exact le_of_not_gt (fun hh => hn ⟨s,hs,hh⟩)
      obtain ⟨s,hs,hrs⟩ := hs
      have hh := x.property hrs.le
      change x.val s=true at hs
      rw [hs] at hh
      exact true_le_eq _ hh
  · left
    apply Subtype.ext
    funext r
    change x.val r=false
    cases h : x.val r
    · rfl
    · exact False.elim (hA ⟨r,h⟩)

theorem her_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (ha : HerRelSep A) (hb : HerRelSep B) : HerRelSep (A∪B) := by
  intro C hC
  obtain ⟨D,hD,hDc,hDcl⟩ := ha (C∩A) inter_subset_right
  obtain ⟨F,hF,hFc,hFcl⟩ := hb (C∩B) inter_subset_right
  refine ⟨D∪F,union_subset (hD.trans inter_subset_left) (hF.trans inter_subset_left),
    hDc.union hFc,?_⟩
  intro x hx
  rcases hC hx with h | h
  · exact closure_mono (subset_union_left : D ⊆ D∪F) (hDcl ⟨hx,h⟩)
  · exact closure_mono (subset_union_right : F ⊆ D∪F) (hFcl ⟨hx,h⟩)

theorem finite_HS {X : Type*} [TopologicalSpace X] (A : Set X) (hA : A.Countable) :
    HerRelSep A := fun B hB => ⟨B,Subset.rfl,hA.mono hB,subset_closure⟩

theorem cut_HS : HerRelSep (univ : Set Cut) := by
  have h : HerRelSep (range weak ∪ range (fun a : ℝ => strict (-a)) ∪ {bottom,top}) :=
    her_union (her_union weak_HS strict_HS) (finite_HS _ ((Set.finite_singleton top).insert bottom).countable)
  intro B hB
  apply h B
  intro x _
  rcases cut_shape x with hx | hx | ⟨a,ha⟩ | ⟨a,ha⟩
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)
  · exact Or.inl (Or.inl ⟨a,ha.symm⟩)
  · exact Or.inl (Or.inr ⟨-a,by simpa using ha.symm⟩)

#print axioms cut_total
#print axioms closed_cut
#print axioms weak_le_iff
#print axioms weak_injective
#print axioms weak_clopen
#print axioms min_cont
#print axioms right_from_coordinates
#print axioms weak_HS
#print axioms strict_HS
#print axioms cut_shape
#print axioms cut_HS
end SplitCuts


namespace SplitCuts
open Set Topology InverseFiber

/-- Concrete ZFC counterexample to hereditary separability transfer.
The chain of idempotents satisfies the Lawson property because every
subset of a chain is closed under binary minimum. -/
theorem P1011c_hereditary :
    CompactSpace (JumpGroups.Space weak) ∧ T2Space (JumpGroups.Space weak) ∧
    Continuous (fun q : JumpGroups.Space weak × JumpGroups.Space weak => q.1*q.2) ∧
    Continuous (JumpGroups.data weak).inv ∧
    (∀ x : JumpGroups.Space weak, ∃! y, x*y*x=x ∧ y*x*y=y) ∧
    (∀ V : Set (Idem (JumpGroups.Space weak)), ∀ a∈V, ∀ b∈V,
      JumpGroups.idemProd weak a b ∈ V) ∧
    HerRelSep (univ : Set (Idem (JumpGroups.Space weak))) ∧
    (∀ a : JumpGroups.Space weak, HerRelSep
      (Fiber (JumpGroups.data weak) (target (JumpGroups.data weak) a)
        (target (JumpGroups.data weak) a))) ∧
    ¬ RelSep (univ : Set (JumpGroups.Space weak)) := by
  obtain ⟨hc,ht,hm,hi,hu,he,hg,hn⟩ :=
    JumpGroups.hereditary_counterexample weak weak_injective
      (not_countable : ¬ Countable ℝ) weak_clopen min_cont cut_HS
  exact ⟨hc,ht,hm,hi,hu,JumpGroups.idem_local_meet weak,he,hg,hn⟩

#print axioms P1011c_hereditary
end SplitCuts


namespace InverseFiber
open Set Topology
universe w

section Assembly
variable {X T : Type w} [TopologicalSpace X]

/-- For a cellular family, each CCC fiber can meet only countably many members. -/
theorem cellular_fiber_indices (f : X → T) (A : Set X)
    (hf : ∀ t, RelCCC (A ∩ f ⁻¹' {t}))
    {I : Type w} (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i ∩ A) (U j ∩ A)) (t : T) :
    {i | (U i ∩ (A ∩ f ⁻¹' {t})).Nonempty}.Countable := by
  let B : Set I := {i | (U i ∩ (A ∩ f ⁻¹' {t})).Nonempty}
  have h : Countable B := by
    apply hf t B (fun i => U i.val) (fun i => ho i.val)
    · exact fun i => i.property
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (hd i.val j.val (fun he => hij (Subtype.ext he)))
        ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩
  letI : Countable B := h
  exact Set.to_countable B

/-- A countable transversal of the labels of each cellular family;
the transversal may depend on the family. This is weaker than requiring
a fixed countable collection of fibers dense in the entire space. -/
def CellularHit (f : X → T) (A : Set X) : Prop :=
  ∀ (I : Type w) (U : I → Set X), (∀ i, IsOpen (U i)) →
    (∀ i, (U i ∩ A).Nonempty) →
    (∀ i j, i ≠ j → Disjoint (U i ∩ A) (U j ∩ A)) →
    ∃ J : Set T, J.Countable ∧ ∀ i, ∃ x ∈ U i ∩ A, f x ∈ J

theorem relCCC_iff_cellularHit (f : X → T) (A : Set X)
    (hf : ∀ t, RelCCC (A ∩ f ⁻¹' {t})) :
    RelCCC A ↔ CellularHit f A := by
  classical
  constructor
  · intro h I U ho hn hd
    haveI : Countable I := h I U ho hn hd
    choose x hx using hn
    exact ⟨range (f ∘ x),Set.countable_range _,fun i => ⟨x i,hx i,mem_range_self i⟩⟩
  · intro h I U ho hn hd
    obtain ⟨J,hJ,hh⟩ := h I U ho hn hd
    letI : Countable J := hJ.to_subtype
    let B : J → Set I := fun t => {i | (U i ∩ (A ∩ f ⁻¹' {t.val})).Nonempty}
    have hb : ∀ t : J, (B t).Countable := fun t => cellular_fiber_indices f A hf U ho hd t.val
    have hc : (univ : Set I) ⊆ ⋃ t : J, B t := by
      intro i _
      obtain ⟨x,hx,hJx⟩ := hh i
      exact mem_iUnion.mpr ⟨⟨f x,hJx⟩,x,hx.1,hx.2,rfl⟩
    letI : Countable (univ : Set I) := ((Set.countable_iUnion hb).mono hc).to_subtype
    exact (show Function.Injective (fun i : I => (⟨i,mem_univ i⟩ : (univ : Set I))) from
      fun i j he => congrArg Subtype.val he).countable

theorem relativeWitness_cellularHit (f : X → T) (A : Set X)
    (hw : RelativeFiberWitness f A) : CellularHit f A := by
  obtain ⟨J,hJ,hcl⟩ := hw
  intro I U ho hn hd
  refine ⟨J,hJ,?_⟩
  intro i
  obtain ⟨x,hx,hxA⟩ := hn i
  obtain ⟨y,hy,hyA,hyJ⟩ := mem_closure_iff.mp (hcl hxA) (U i) (ho i) hx
  exact ⟨y,⟨hy,hyA⟩,hyJ⟩

end Assembly

/-- A base-only sufficient condition: no uncountable point-countable
family of lower-cone neighborhoods. R t e means t is below e. -/
def LowerTraceCaliber (E : Type w) [TopologicalSpace E] (R : E → E → Prop) : Prop :=
  ∀ (I : Type w) (e : I → E) (V : I → Set E),
    (∀ i, IsOpen (V i)) → (∀ i, e i ∈ V i) →
    (∀ t : E, {i | t∈V i ∧ R t (e i)}.Countable) → Countable I

theorem lowerTraceCaliber_of_lowerWitness {E : Type w} [TopologicalSpace E]
    (R : E → E → Prop) (J : Set E) (hJ : J.Countable)
    (h : ∀ e, e ∈ closure {t | t∈J ∧ R t e}) :
    LowerTraceCaliber E R := by
  intro I e V ho he hc
  letI : Countable J := hJ.to_subtype
  let B : J → Set I := fun t => {i | t.val ∈ V i ∧ R t.val (e i)}
  have hcov : (univ : Set I) ⊆ ⋃ t : J, B t := by
    intro i _
    obtain ⟨t,ht,htJ,htR⟩ := mem_closure_iff.mp (h (e i)) (V i) (ho i) (he i)
    exact mem_iUnion.mpr ⟨⟨t,htJ⟩,ht,htR⟩
  letI : Countable (univ : Set I) := ((Set.countable_iUnion (fun t : J => hc t.val)).mono hcov).to_subtype
  exact (show Function.Injective (fun i : I => (⟨i,mem_univ i⟩ : (univ : Set I))) from
    fun i j heq => congrArg Subtype.val heq).countable

section Algebra
variable {S : Type w} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

/-- The source image of each open neighborhood contains a lower-cone
neighborhood of the source of the chosen point. No Lawson assumption. -/
theorem source_lower_trace (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (x : S) (U : Set S) (ho : IsOpen U) (hx : x∈U) :
    ∃ V : Set (Idem S), IsOpen V ∧ sourceIndex D x∈V ∧
      ∀ e∈V, source D x*e.val=e.val → ∃ y∈U, sourceIndex D y=e := by
  let V : Set (Idem S) := (fun e => x*e.val) ⁻¹' U
  refine ⟨V,ho.preimage (continuous_const.mul idem_val_continuous),?_,?_⟩
  · change x*(D.inv x*x)∈U
    rw [regular_right D x]
    exact hx
  · intro e he hle
    refine ⟨x*e.val,he,Subtype.ext ?_⟩
    change D.inv (x*e.val)*(x*e.val)=e.val
    rw [D.rev,inv_idem_fixed D hcomm e]
    calc
      _ = e.val*(source D x*e.val) := by simp only [source,mul_assoc]
      _ = e.val := by rw [hle,e.property]

variable [CompactSpace S] [T2Space S]

theorem source_fibers_CCC_secondCountable (D : InverseData S) (hc : Continuous D.inv)
    [SecondCountableTopology (Idem S)]
    (hg : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    ∀ e : Idem S, RelCCC ((univ : Set S) ∩ sourceIndex D ⁻¹' {e}) := by
  intro e
  have he : (univ : Set S) ∩ sourceIndex D ⁻¹' {e} = {x | source D x=e.val} := by
    ext x
    constructor
    · intro hx
      exact congrArg Subtype.val (show sourceIndex D x=e from hx.2)
    · intro hx
      exact ⟨mem_univ _,Subtype.ext hx⟩
  rw [he]
  exact source_orbit_relCCC D hc e.val
    (orbit_relSep_of_model D (fun e : Idem S => e.val) idem_val_continuous
      (fun x => ⟨sourceIndex D x,rfl⟩) e.val) hg

/-- Exact reduction of the unrestricted b question to a cellular transversal. -/
theorem P1011b_iff_cellularHit (D : InverseData S) (hc : Continuous D.inv)
    [SecondCountableTopology (Idem S)]
    (hg : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (univ : Set S) ↔ CellularHit (sourceIndex D) univ :=
  relCCC_iff_cellularHit _ _ (source_fibers_CCC_secondCountable D hc hg)

/-- A genuinely weaker target for the lower-witness strategy:
point-countable lower trace families are countable. -/
theorem P1011b_of_lowerTraceCaliber (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)]
    (hg : ∀ a : S, RelCCC (Fiber D (target D a) (target D a)))
    (hcal : LowerTraceCaliber (Idem S) (fun t e => e.val*t.val=t.val)) :
    RelCCC (univ : Set S) := by
  classical
  intro I U ho hn hd
  choose x hx using hn
  choose V hV he htrace using fun i => source_lower_trace D hcomm (x i) (U i) (ho i) (hx i).1
  apply hcal I (fun i => sourceIndex D (x i)) V hV he
  intro t
  apply (cellular_fiber_indices (sourceIndex D) univ
    (source_fibers_CCC_secondCountable D hc hg) U ho hd t).mono
  intro i hi
  obtain ⟨y,hy,hyt⟩ := htrace i t hi.1 hi.2
  exact ⟨y,hy,mem_univ _,hyt⟩

end Algebra
#print axioms cellular_fiber_indices
#print axioms relCCC_iff_cellularHit
#print axioms relativeWitness_cellularHit
#print axioms lowerTraceCaliber_of_lowerWitness
#print axioms source_lower_trace
#print axioms source_fibers_CCC_secondCountable
#print axioms P1011b_iff_cellularHit
#print axioms P1011b_of_lowerTraceCaliber
end InverseFiber

namespace PartialPermutationCube
open Set Topology InverseFiber

theorem fragments_max {X : Type*} [TopologicalSpace X] (d e : X → X → ℝ)
    (hd : Fragments d) (he : Fragments e) : Fragments (fun x y => max (d x y) (e x y)) := by
  intro A hA ε hε
  obtain ⟨U,hU,hAU,hsmall⟩ := hd A hA ε hε
  obtain ⟨V,hV,hAV,hsmall'⟩ := he (A∩U) hAU ε hε
  refine ⟨U∩V,hU.inter hV,?_,?_⟩
  · obtain ⟨x,hx⟩ := hAV
    exact ⟨x,hx.1.1,hx.1.2,hx.2⟩
  · intro x hx y hy
    exact max_lt (hsmall x ⟨hx.1,hx.2.1⟩ y ⟨hy.1,hy.2.1⟩)
      (hsmall' x ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩ y ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩)

/-- Base fragmentation plus a GLOBAL fiber-separating fragmenting
distance gives a separating fragmenting distance on the total space. -/
theorem fragments_fiber_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (d : Y → Y → ℝ) (e : X → X → ℝ)
    (hd : Fragments d) (he : Fragments e)
    (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (hv : ∀ x y, f x=f y → x≠y → 0 < e x y) :
    ∃ r : X → X → ℝ, Fragments r ∧ ∀ x y, x≠y → 0 < r x y := by
  refine ⟨fun x y => max (d (f x) (f y)) (e x y),
    fragments_max _ _ (fragments_pullback f hf d hd) he,?_⟩
  intro x y hxy
  by_cases h : f x=f y
  · exact (hv x y h hxy).trans_le (le_max_right _ _)
  · exact (hpos _ _ h).trans_le (le_max_left _ _)

/-- A single global fiber-separating coordinate map combines with
base sigma coordinates via disjoint union of the index sets. -/
theorem sigma_fiber_transfer {X Y J K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f)
    (g : Y → J → ℝ) (hg : Continuous g) (hi : Function.Injective g)
    (hs : ∀ y, {j | g y j≠0}.Countable)
    (v : X → K → ℝ) (hv : Continuous v)
    (hvs : ∀ x, {k | v x k≠0}.Countable)
    (hsep : ∀ x y, f x=f y → v x=v y → x=y) :
    ∃ z : X → (J ⊕ K) → ℝ, Continuous z ∧ Function.Injective z ∧
      ∀ x, {i | z x i≠0}.Countable := by
  let z (x : X) : J ⊕ K → ℝ := Sum.elim (g (f x)) (v x)
  refine ⟨z,continuous_pi (fun i => ?_),?_,?_⟩
  · cases i with
    | inl j => exact (continuous_apply j).comp (hg.comp hf)
    | inr k => exact (continuous_apply k).comp hv
  · intro x y he
    apply hsep x y
    · apply hi
      funext j
      exact congrFun he (Sum.inl j)
    · funext k
      exact congrFun he (Sum.inr k)
  · intro x
    apply ((hs (f x)).image Sum.inl |>.union ((hvs x).image Sum.inr)).mono
    intro i h
    cases i with
    | inl j => exact Or.inl ⟨j,h,rfl⟩
    | inr k => exact Or.inr ⟨k,h,rfl⟩

variable {I : Type*}

theorem units_same_endpoints (x y : I → Bool) :
    endpoints (data I) (units x)=endpoints (data I) (units y) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    change unitOf (x i)*rev (unitOf (x i)) = unitOf (y i)*rev (unitOf (y i))
    cases hx : x i <;> cases hy : y i <;> rfl
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    change rev (unitOf (x i))*unitOf (x i) = rev (unitOf (y i))*unitOf (y i)
    cases hx : x i <;> cases hy : y i <;> rfl

/-- The obstruction in (d) is vertical, not only a failure of assembly:
the unit cube sits entirely inside one endpoint fiber. -/
theorem no_vertical_fragment (hI : ¬ (univ : Set I).Countable) :
    ¬ ∃ d : Space I → Space I → ℝ, Fragments d ∧
      ∀ x y, endpoints (data I) x=endpoints (data I) y → x≠y → 0 < d x y := by
  rintro ⟨d,hd,hv⟩
  apply cube_not_fragmented hI (fun x y => d (units x) (units y)) _
    (fragments_pullback units units_closedEmbedding.continuous d hd)
  intro x y h
  exact hv _ _ (units_same_endpoints x y) (units_closedEmbedding.injective.ne h)

#print axioms fragments_max
#print axioms fragments_fiber_transfer
#print axioms sigma_fiber_transfer
#print axioms units_same_endpoints
#print axioms no_vertical_fragment
end PartialPermutationCube


namespace InverseFiber
open Set Topology
universe w
section Endpoints
variable {S : Type w} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

omit [TopologicalSpace S] [ContinuousMul S] in
theorem endpoint_fiber_eq (D : InverseData S) (p : Idem S × Idem S) :
    (univ : Set S) ∩ endpoints D ⁻¹' {p} = Fiber D p.1.val p.2.val := by
  ext x
  constructor
  · intro h
    have he : endpoints D x=p := h.2
    exact ⟨congrArg (fun z : Idem S × Idem S => z.1.val) he,
      congrArg (fun z : Idem S × Idem S => z.2.val) he⟩
  · intro h
    exact ⟨mem_univ _,Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩

theorem endpoint_separable_iff (D : InverseData S)
    (hg : ∀ a : S, RelSep (Fiber D (target D a) (target D a))) :
    RelSep (univ : Set S) ↔ RelativeFiberWitness (endpoints D) univ := by
  apply relSep_iff_relativeFiberWitness
  intro p
  rw [endpoint_fiber_eq]
  exact fiber_relSep D _ _ hg

theorem endpoint_hereditary_iff (D : InverseData S)
    (hg : ∀ a : S, HerRelSep (Fiber D (target D a) (target D a))) :
    HerRelSep (univ : Set S) ↔ ∀ B ⊆ (univ : Set S), RelativeFiberWitness (endpoints D) B := by
  apply herRelSep_iff_relativeFiberWitness
  intro p
  rw [endpoint_fiber_eq]
  exact fiber_herRelSep D _ _ hg

theorem endpoint_CCC_iff (D : InverseData S)
    (hg : ∀ a : S, RelCCC (Fiber D (target D a) (target D a))) :
    RelCCC (univ : Set S) ↔ CellularHit (endpoints D) univ := by
  apply relCCC_iff_cellularHit
  intro p
  rw [endpoint_fiber_eq]
  exact fiber_relCCC D _ _ hg

end Endpoints
#print axioms endpoint_fiber_eq
#print axioms endpoint_separable_iff
#print axioms endpoint_hereditary_iff
#print axioms endpoint_CCC_iff
end InverseFiber

namespace PartialPermutationCube
open Set Topology InverseFiber MatrixUnitCube

/-- No countably supported vertical coordinate map can separate the
unit group in the P1011(d) example. Uses the previously checked
separable sigma-product compression, not a new cardinal estimate. -/
theorem no_vertical_sigma {J : Type*}
    (v : Space Index → J → ℝ) (hv : Continuous v)
    (hs : ∀ x, {j | v x j≠0}.Countable)
    (hsep : ∀ x y, endpoints (data Index) x=endpoints (data Index) y →
      v x=v y → x=y) : False := by
  obtain ⟨D,hDc,hD⟩ := bits_dense
  let g : (Index → Bool) → J → ℝ := v ∘ units
  have hg : Continuous g := hv.comp units_closedEmbedding.continuous
  have hi : Function.Injective g := by
    intro x y h
    exact units_closedEmbedding.injective (hsep _ _ (units_same_endpoints x y) h)
  obtain ⟨d,hpos,hfrag⟩ := sigma_separable_fragments D hD hDc g hg hi (fun x => hs (units x))
  exact cube_not_fragmented (fun h => index_uncountable (countable_univ_iff.mp h)) d hpos hfrag

#print axioms no_vertical_sigma
end PartialPermutationCube

namespace JumpGroups
open Set Topology InverseFiber
universe w
variable {E I : Type w} [LinearOrder E] [TopologicalSpace E]

/-- Stronger conclusion than the original nonseparability audit:
the jump assembly has an uncountable cellular family. -/
theorem not_CCC (p : I → E) (hp : Function.Injective p) (hI : ¬ Countable I) :
    ¬ RelCCC (univ : Set (Space p)) := by
  intro h
  apply hI
  apply h I (fun i => {mark p i}) (mark_open p hp)
  · intro i
    exact ⟨mark p i,mem_singleton _,mem_univ _⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (marks_injective p hp ((mem_singleton_iff.mp hx.1).symm.trans (mem_singleton_iff.mp hy.1)))

#print axioms not_CCC
end JumpGroups


namespace InverseFiber
open Set Topology
universe w v

section CompactAssembly
variable {S : Type w} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [CompactSpace S]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- A separable observation space plus transport by a fixed set C
gives countably many dense translates of C. The map need not be open. -/
theorem dense_translates_of_compact_observation
    (q : S → Y) (hq : Continuous q) (hQ : RelSep (range q))
    (C : Set S) (ht : ∀ x y, q x=q y → ∃ c∈C, x*c=y) :
    ∃ R : Set S, R.Countable ∧
      (univ : Set S) ⊆ closure (⋃ r : R, (fun c => r.val*c) '' C) := by
  classical
  obtain ⟨J,hJsub,hJ,hJcl⟩ := hQ
  have hrep (j : J) : ∃ x : S, q x=j.val := hJsub j.property
  choose r hr using hrep
  letI : Countable J := hJ.to_subtype
  let R : Set S := range r
  have hc : IsClosed (q '' closure R) := (isClosed_closure.isCompact.image hq).isClosed
  have hsub : J ⊆ q '' closure R := by
    intro j hj
    let j' : J := ⟨j,hj⟩
    exact ⟨r j',subset_closure (show r j' ∈ R from mem_range_self j'),hr j'⟩
  refine ⟨R,Set.countable_range _,?_⟩
  intro x _
  have hx : q x ∈ q '' closure R :=
    closure_minimal hsub hc (hJcl (mem_range_self x))
  obtain ⟨y,hy,hyq⟩ := hx
  obtain ⟨c,hcC,hyc⟩ := ht y x hyq
  have hxcl : x ∈ closure ((fun z : S => z*c) '' R) :=
    image_closure_subset_closure_image (continuous_id.mul continuous_const) ⟨y,hy,hyc⟩
  apply closure_mono _ hxcl
  rintro _ ⟨z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,c,hcC,rfl⟩

theorem relCCC_of_compact_observation
    (q : S → Y) (hq : Continuous q) (hQ : RelSep (range q))
    (C : Set S) (hC : RelCCC C)
    (ht : ∀ x y, q x=q y → ∃ c∈C, x*c=y) :
    RelCCC (univ : Set S) := by
  obtain ⟨R,hR,hd⟩ := dense_translates_of_compact_observation q hq hQ C ht
  letI : Countable R := hR.to_subtype
  exact relCCC_dense_traces _ (fun r : R => (fun c => r.val*c) '' C)
    (fun _ => subset_univ _) hd
    (fun r => relCCC_image _ (continuous_const.mul continuous_id) C hC)

theorem relSep_of_compact_observation
    (q : S → Y) (hq : Continuous q) (hQ : RelSep (range q))
    (C : Set S) (hC : RelSep C)
    (ht : ∀ x y, q x=q y → ∃ c∈C, x*c=y) :
    RelSep (univ : Set S) := by
  obtain ⟨R,hR,hd⟩ := dense_translates_of_compact_observation q hq hQ C ht
  letI : Countable R := hR.to_subtype
  obtain ⟨A,_,hA,hcl⟩ := relSep_iUnion
    (fun r : R => (fun c => r.val*c) '' C)
    (fun r => relSep_image _ (continuous_const.mul continuous_id) C hC)
  exact ⟨A,subset_univ _,hA,hd.trans (closure_minimal hcl isClosed_closure)⟩

end CompactAssembly

section Conjugation
variable {S : Type w} [Semigroup S]

def Centralizer (S : Type w) [Semigroup S] : Set S :=
  {x | ∀ e : Idem S, x*e.val=e.val*x}

def conjugate (D : InverseData S) (x : S) (e : Idem S) : S :=
  x*e.val*D.inv x

theorem conjugate_idem (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (x : S) (e : Idem S) :
    conjugate D x e * conjugate D x e = conjugate D x e := by
  have h : e.val*source D x=source D x*e.val := hcomm e (sourceIndex D x)
  unfold conjugate
  calc
    _ = x*(e.val*source D x*e.val)*D.inv x := by simp only [source,mul_assoc]
    _ = x*(source D x*(e.val*e.val))*D.inv x := by rw [h,mul_assoc (source D x)]
    _ = x*e.val*D.inv x := by
      rw [e.property,← mul_assoc x]
      change (x*(D.inv x*x))*e.val*D.inv x=x*e.val*D.inv x
      rw [regular_right]

def conjugateIndex (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (x : S) (e : Idem S) : Idem S :=
  ⟨conjugate D x e,conjugate_idem D hcomm x e⟩

/-- Equality of endpoint and conjugation observations yields transport
by the centralizer, not merely by the full maximal group. -/
theorem central_transporter (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (x y : S) (hs : source D x=source D y) (ht : target D x=target D y)
    (hconj : ∀ e : Idem S, conjugate D x e=conjugate D y e) :
    ∃ c∈Centralizer S, x*c=y := by
  let g := D.inv x*y
  have hi : D.inv x ∈ Fiber D (target D (D.inv y)) (source D (D.inv y)) := by
    change target D (D.inv x)=target D (D.inv y) ∧
      source D (D.inv x)=source D (D.inv y)
    simpa only [target_inv,source_inv] using And.intro hs ht
  have hg : g ∈ Fiber D (source D x) (source D x) := by
    simpa only [g,D.invol,target_inv,hs] using to_diagonal D (D.inv y) (D.inv x) hi
  have hgt : target D g=source D x := hg.1
  refine ⟨g,?_,?_⟩
  · intro e
    have hce : e.val*source D x=source D x*e.val := hcomm e (sourceIndex D x)
    have hcg : e.val*source D g=source D g*e.val := hcomm e (sourceIndex D g)
    have ha : g*e.val*D.inv g=source D x*e.val := by
      calc
        _ = D.inv x*(conjugate D y e)*x := by simp only [g,conjugate,D.rev,D.invol,mul_assoc]
        _ = D.inv x*(conjugate D x e)*x := by rw [← hconj e]
        _ = (source D x*e.val)*source D x := by simp only [conjugate,source,mul_assoc]
        _ = source D x*e.val := by
          rw [mul_assoc,hce,← mul_assoc,source_idem]
    calc
      g*e.val = (g*source D g)*e.val := by
        change g*e.val=(g*(D.inv g*g))*e.val
        rw [regular_right]
      _ = g*(source D g*e.val) := mul_assoc _ _ _
      _ = g*(e.val*source D g) := by rw [hcg]
      _ = (g*e.val*D.inv g)*g := by simp only [source,mul_assoc]
      _ = (source D x*e.val)*g := by rw [ha]
      _ = e.val*(source D x*g) := by rw [← hce,mul_assoc]
      _ = e.val*g := by rw [← hgt]; change e.val*(g*D.inv g*g)=e.val*g; rw [D.regular]
  · calc
      x*g = target D x*y := (mul_assoc _ _ _).symm
      _ = target D y*y := by rw [ht]
      _ = y := D.regular y

variable [TopologicalSpace S] [ContinuousMul S] [T2Space S] [CompactSpace S]

def ConjugationCode (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) (J : Set (Idem S))
    (x : S) : (Idem S × Idem S) × (J → Idem S) :=
  (endpoints D x,fun j => conjugateIndex D hcomm x j.val)

omit [T2Space S] [CompactSpace S] in
theorem code_continuous (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) (J : Set (Idem S)) :
    Continuous (ConjugationCode D hcomm J) := by
  have ht : Continuous (targetIndex D) := (continuous_id.mul hc).subtype_mk _
  have hs : Continuous (sourceIndex D) := (hc.mul continuous_id).subtype_mk _
  exact (ht.prodMk hs).prodMk (continuous_pi fun j =>
    ((continuous_id.mul continuous_const).mul hc).subtype_mk _)

omit [CompactSpace S] in
theorem code_transport (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (J : Set (Idem S)) (hJ : Dense J) (x y : S)
    (h : ConjugationCode D hcomm J x=ConjugationCode D hcomm J y) :
    ∃ c∈Centralizer S, x*c=y := by
  have hs : source D x=source D y :=
    congrArg (fun z : (Idem S × Idem S) × (J → Idem S) => z.1.2.val) h
  have ht : target D x=target D y :=
    congrArg (fun z : (Idem S × Idem S) × (J → Idem S) => z.1.1.val) h
  apply central_transporter D hcomm x y hs ht
  have hclosed : IsClosed {e : Idem S | conjugate D x e=conjugate D y e} :=
    isClosed_eq ((continuous_const.mul idem_val_continuous).mul continuous_const)
      ((continuous_const.mul idem_val_continuous).mul continuous_const)
  have hsub : J ⊆ {e : Idem S | conjugate D x e=conjugate D y e} := by
    intro e he
    exact congrArg (fun z : (Idem S × Idem S) × (J → Idem S) => (z.2 ⟨e,he⟩).val) h
  intro e
  exact closure_minimal hsub hclosed (hJ e)

/-- New transfer: when idempotents are second countable, countably
many left translates of the centralizer are dense in S. No Lawson. -/
theorem countable_central_translates (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] :
    ∃ R : Set S, R.Countable ∧
      (univ : Set S) ⊆ closure (⋃ r : R, (fun c => r.val*c) '' Centralizer S) := by
  obtain ⟨J,_,hJ,hcl⟩ := model_relSep (univ : Set (Idem S))
  have hd : Dense J := fun e => hcl (mem_univ e)
  letI : Countable J := hJ.to_subtype
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  let q := ConjugationCode D hcomm J
  exact dense_translates_of_compact_observation q (code_continuous D hc hcomm J)
    (model_relSep (range q)) (Centralizer S) (code_transport D hcomm J hd)

theorem CCC_of_centralizer_secondCountable (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] (hC : RelCCC (Centralizer S)) :
    RelCCC (univ : Set S) := by
  obtain ⟨R,hR,hd⟩ := countable_central_translates D hc hcomm
  letI : Countable R := hR.to_subtype
  exact relCCC_dense_traces _ (fun r : R => (fun c => r.val*c) '' Centralizer S)
    (fun _ => subset_univ _) hd
    (fun r => relCCC_image _ (continuous_const.mul continuous_id) _ hC)

theorem separable_of_centralizer_secondCountable (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] (hC : RelSep (Centralizer S)) :
    RelSep (univ : Set S) := by
  obtain ⟨R,hR,hd⟩ := countable_central_translates D hc hcomm
  letI : Countable R := hR.to_subtype
  obtain ⟨A,_,hA,hcl⟩ := relSep_iUnion
    (fun r : R => (fun c => r.val*c) '' Centralizer S)
    (fun r => relSep_image _ (continuous_const.mul continuous_id) _ hC)
  exact ⟨A,subset_univ _,hA,hd.trans (closure_minimal hcl isClosed_closure)⟩

end Conjugation
#print axioms dense_translates_of_compact_observation
#print axioms relCCC_of_compact_observation
#print axioms relSep_of_compact_observation
#print axioms conjugate_idem
#print axioms central_transporter
#print axioms code_continuous
#print axioms code_transport
#print axioms countable_central_translates
#print axioms CCC_of_centralizer_secondCountable
#print axioms separable_of_centralizer_secondCountable
end InverseFiber


namespace InverseFiber
open Set Topology
universe w
section CentralizerStructure
variable {S : Type w} [Semigroup S]

theorem idem_mem_centralizer (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (e : Idem S) : e.val ∈ Centralizer S := hcomm e

theorem centralizer_mul {x y : S} (hx : x∈Centralizer S) (hy : y∈Centralizer S) :
    x*y∈Centralizer S := by
  intro e
  calc
    (x*y)*e.val = x*(y*e.val) := mul_assoc _ _ _
    _ = x*(e.val*y) := by rw [hy e]
    _ = (x*e.val)*y := (mul_assoc _ _ _).symm
    _ = (e.val*x)*y := by rw [hx e]
    _ = e.val*(x*y) := mul_assoc _ _ _

theorem centralizer_inv (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    (x : S) (hx : x∈Centralizer S) : D.inv x ∈ Centralizer S := by
  intro e
  have h := congrArg D.inv (hx e)
  rw [D.rev,D.rev,inv_idem_fixed D hcomm e] at h
  exact h.symm

theorem centralizer_Clifford (D : InverseData S)
    (x : S) (hx : x∈Centralizer S) : source D x=target D x := by
  have h₁ : x*target D x=x := (hx (targetIndex D x)).trans (D.regular x)
  have h₂ : source D x*x=x := (hx (sourceIndex D x)).symm.trans (regular_right D x)
  have ha : source D x*target D x=source D x := by
    change (D.inv x*x)*target D x=D.inv x*x
    rw [mul_assoc,h₁]
  have hb : source D x*target D x=target D x := by
    change source D x*(x*D.inv x)=x*D.inv x
    rw [← mul_assoc,h₂]
  exact ha.symm.trans hb

variable [TopologicalSpace S] [ContinuousMul S] [T2Space S]

theorem centralizer_closed : IsClosed (Centralizer S) := by
  have h : Centralizer S = ⋂ e : Idem S, {x : S | x*e.val=e.val*x} := by
    ext x
    simp [Centralizer]
  rw [h]
  exact isClosed_iInter fun e => isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)

theorem centralizer_compact [CompactSpace S] : IsCompact (Centralizer S) :=
  centralizer_closed.isCompact

end CentralizerStructure
#print axioms idem_mem_centralizer
#print axioms centralizer_mul
#print axioms centralizer_inv
#print axioms centralizer_Clifford
#print axioms centralizer_closed
#print axioms centralizer_compact
end InverseFiber

namespace PartialPermutationCube
open Set Topology InverseFiber MatrixUnitCube

noncomputable def boolAtom (i : Index) : Index → Bool := by
  classical
  exact fun j => decide (j=i)

theorem boolAtom_inj : Function.Injective boolAtom := by
  classical
  intro i j h
  by_contra hn
  have he := congrFun h i
  simp [boolAtom,hn] at he

theorem boolAtom_lowerTrace (i : Index) (x : Index → Bool) :
    (x i=true ∧ x≤boolAtom i) ↔ x=boolAtom i := by
  classical
  constructor
  · rintro ⟨hi,hle⟩
    funext j
    by_cases hj : j=i
    · subst j
      simp [boolAtom,hi]
    · have h := hle j
      change x j ≤ decide (j=i) at h
      simp only [hj,decide_false] at h
      cases hx : x j
      · simp [boolAtom,hj,hx]
      · rw [hx] at h
        exact False.elim ((show ¬ true ≤ false by decide) h)
  · intro h
    rw [h]
    exact ⟨by simp [boolAtom],le_rfl⟩

/-- This base-only lower-trace condition is not a necessary condition
for CCC on compact semilattices in general. The cube is separable,
but its uncountably many atom traces are pairwise disjoint. -/
theorem ccc_cube_not_lowerTraceCaliber :
    RelCCC (univ : Set (Index → Bool)) ∧
      ¬ LowerTraceCaliber (Index → Bool) (fun x y => x≤y) := by
  obtain ⟨D,hDc,hD⟩ := bits_dense
  refine ⟨relSep_relCCC ⟨D,subset_univ _,hDc,fun x _ => hD x⟩,?_⟩
  intro h
  apply index_uncountable
  let V (i : Index) : Set (Index → Bool) := {x | x i=true}
  apply h Index boolAtom V (fun i => (isOpen_discrete ({true} : Set Bool)).preimage
    (show Continuous (fun x : Index → Bool => x i) from continuous_apply i)) (fun i => by simp [V,boolAtom])
  intro x
  have hs : {i : Index | x∈V i ∧ x≤boolAtom i}.Subsingleton := by
    intro i hi j hj
    exact boolAtom_inj (((boolAtom_lowerTrace i x).mp hi).symm.trans
      ((boolAtom_lowerTrace j x).mp hj))
  exact hs.countable

#print axioms ccc_cube_not_lowerTraceCaliber
end PartialPermutationCube


namespace InverseFiber
open Set Topology
universe w
variable {S : Type w} [Semigroup S]

abbrev CentralSpace (S : Type w) [Semigroup S] := {x : S // x ∈ Centralizer S}

instance centralSpaceSemigroup : Semigroup (CentralSpace S) where
  mul x y := ⟨x.val*y.val,centralizer_mul x.property y.property⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

def centralData (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) : InverseData (CentralSpace S) where
  inv x := ⟨D.inv x.val,centralizer_inv D hcomm x.val x.property⟩
  invol x := Subtype.ext (D.invol x.val)
  rev x y := Subtype.ext (D.rev x.val y.val)
  regular x := Subtype.ext (D.regular x.val)

def centralIdem (e : Idem (CentralSpace S)) : Idem S :=
  ⟨e.val.val,congrArg Subtype.val e.property⟩

theorem centralIdem_bijective
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) :
    Function.Bijective (centralIdem : Idem (CentralSpace S) → Idem S) := by
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun e : Idem S => e.val) h))
  · intro e
    exact ⟨⟨⟨e.val,idem_mem_centralizer hcomm e⟩,Subtype.ext e.property⟩,rfl⟩

theorem central_all_commute (x : CentralSpace S) (e : Idem (CentralSpace S)) :
    x*e.val=e.val*x := Subtype.ext (x.property (centralIdem e))

theorem centralData_Clifford (D : InverseData S)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) (x : CentralSpace S) :
    source (centralData D hcomm) x=target (centralData D hcomm) x :=
  Subtype.ext (centralizer_Clifford D x.val x.property)

variable [TopologicalSpace S] [ContinuousMul S]

instance centralSpaceContinuousMul : ContinuousMul (CentralSpace S) where
  continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

omit [ContinuousMul S] in
theorem centralData_continuous (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) :
    Continuous (centralData D hcomm).inv :=
  (hc.comp continuous_subtype_val).subtype_mk _

variable [T2Space S] [CompactSpace S]

instance centralSpaceCompact : CompactSpace (CentralSpace S) :=
  isCompact_iff_compactSpace.mp centralizer_compact

theorem centralIdem_embedding
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val) :
    IsEmbedding (centralIdem : Idem (CentralSpace S) → Idem S) := by
  letI : CompactSpace (Idem (CentralSpace S)) := idem_compact
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  have h : Continuous (centralIdem : Idem (CentralSpace S) → Idem S) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (h.isClosedEmbedding (centralIdem_bijective hcomm).1).isEmbedding

theorem centralIdem_secondCountable
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] : SecondCountableTopology (Idem (CentralSpace S)) :=
  (centralIdem_embedding hcomm).secondCountableTopology

/-- Exact closure equality for the conjugation reduction. -/
theorem central_translates_closure_eq (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] :
    ∃ R : Set S, R.Countable ∧
      closure (⋃ r : R, (fun c => r.val*c) '' Centralizer S) = univ := by
  obtain ⟨R,hR,hd⟩ := countable_central_translates D hc hcomm
  exact ⟨R,hR,Set.eq_univ_of_univ_subset hd⟩

/-- Transfer from the actual centralizer subtype. -/
theorem CCC_of_centralSpace (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)]
    (hC : RelCCC (univ : Set (CentralSpace S))) : RelCCC (univ : Set S) := by
  apply CCC_of_centralizer_secondCountable D hc hcomm
  intro I U ho hn hd
  apply hC I (fun i => Subtype.val ⁻¹' U i)
    (fun i => (ho i).preimage continuous_subtype_val)
  · intro i
    obtain ⟨x,hx,hC⟩ := hn i
    exact ⟨⟨x,hC⟩,hx,mem_univ _⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hd i j hij) ⟨hx.1,x.property⟩ ⟨hy.1,x.property⟩

#print axioms centralData
#print axioms centralIdem_bijective
#print axioms central_all_commute
#print axioms centralData_Clifford
#print axioms centralData_continuous
#print axioms centralIdem_embedding
#print axioms centralIdem_secondCountable
#print axioms central_translates_closure_eq
#print axioms CCC_of_centralSpace
end InverseFiber


namespace FiniteMeetCapacity
open Set Topology TopologicalSpace
universe w
variable {E : Type w} [SemilatticeInf E]

def meetTuple : (n : ℕ) → (Fin (n+1) → E) → E
  | 0, a => a 0
  | n+1, a => a 0 ⊓ meetTuple n (fun i => a i.succ)

theorem meetTuple_le (n : ℕ) (a : Fin (n+1) → E) (i : Fin (n+1)) :
    meetTuple n a ≤ a i := by
  induction n with
  | zero =>
    have he : i=0 := Fin.ext (by omega)
    rw [he]
    exact le_rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inf_le_left
    · exact inf_le_right.trans (ih _ j)

theorem meetTuple_const (n : ℕ) (e : E) :
    meetTuple n (fun _ => e)=e := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [meetTuple,ih,inf_idem]

variable [TopologicalSpace E]

theorem meetTuple_cont (hm : Continuous (fun p : E×E => p.1 ⊓ p.2)) (n : ℕ) :
    Continuous (meetTuple n : (Fin (n+1) → E) → E) := by
  induction n with
  | zero => exact continuous_apply 0
  | succ n ih =>
    have h0 : Continuous (fun a : Fin (n+1+1) → E => a 0) := continuous_apply 0
    have ht : Continuous (fun a : Fin (n+1+1) → E => fun j : Fin (n+1) => a j.succ) :=
      continuous_pi (fun j => continuous_apply j.succ)
    exact hm.comp (h0.prodMk (ih.comp ht))

/-- A fixed number of meets can be controlled by one neighborhood.
No neighborhood is required to be closed under all finite meets. -/
theorem finite_meet_neighborhood (hm : Continuous (fun p : E×E => p.1 ⊓ p.2))
    (n : ℕ) (e : E) (V : Set E) (hV : IsOpen V) (he : e∈V) :
    ∃ W : Set E, IsOpen W ∧ e∈W ∧
      ∀ a : Fin (n+1) → E, (∀ j, a j∈W) → meetTuple n a∈V := by
  let O := meetTuple n ⁻¹' V
  have ho : IsOpen O := hV.preimage (meetTuple_cont hm n)
  have hmem : (fun _ : Fin (n+1) => e) ∈ O := by
    change meetTuple n (fun _ => e) ∈ V
    rwa [meetTuple_const]
  obtain ⟨F,U,hU,hsub⟩ := isOpen_pi_iff.mp ho _ hmem
  let W := ⋂ j : F, U j.val
  refine ⟨W,isOpen_iInter_of_finite (fun j : F => (hU j.val j.property).1),?_,?_⟩
  · exact mem_iInter.mpr (fun j : F => (hU j.val j.property).2)
  · intro a ha
    exact hsub (fun j hj => mem_iInter.mp (ha j) ⟨j,hj⟩)

/-- Countable finite-arity lower certificates. A local positive mass
bound need only hold on lower traces; no single countable dense union
of fibers is assumed. -/
theorem countable_of_finite_capacity [SecondCountableTopology E]
    (hm : Continuous (fun p : E×E => p.1 ⊓ p.2))
    {I : Type w} (e : I → E) (V : I → Set E) (n : I → ℕ)
    (hV : ∀ i, IsOpen (V i)) (he : ∀ i, e i∈V i)
    (hcap : ∀ (k : ℕ) (a : Fin (k+1) → I), Function.Injective a →
      (∀ j, n (a j)=k) → ∀ f : E,
      (∀ j, f∈V (a j) ∧ f≤e (a j)) → False) :
    Countable I := by
  classical
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis E
  have hw (i : I) : ∃ b : B, e i∈b.val ∧
      ∀ a : Fin (n i+1) → E, (∀ j, a j∈b.val) → meetTuple (n i) a∈V i := by
    obtain ⟨W,hW,heW,h⟩ := finite_meet_neighborhood hm (n i) (e i) (V i) (hV i) (he i)
    obtain ⟨b,hbB,heb,hbW⟩ := hb.exists_subset_of_mem_open heW hW
    exact ⟨⟨b,hbB⟩,heb,fun a ha => h a (fun j => hbW (ha j))⟩
  choose b heb hmeet using hw
  letI : Countable B := hB.to_subtype
  let L (c : ℕ × B) : Set I := {i | (n i,b i)=c}
  have hfin (c : ℕ × B) : (L c).Finite := by
    by_contra h
    let a (j : Fin (c.1+1)) : I := ((Set.Infinite.natEmbedding (L c) h) j.val).val
    have ha : Function.Injective a := by
      intro j k heq
      apply Fin.ext
      exact (Set.Infinite.natEmbedding (L c) h).injective (Subtype.ext heq)
    have hc (j : Fin (c.1+1)) : (n (a j),b (a j))=c :=
      ((Set.Infinite.natEmbedding (L c) h) j.val).property
    have hn (j : Fin (c.1+1)) : n (a j)=c.1 := congrArg Prod.fst (hc j)
    have hb' (j : Fin (c.1+1)) : b (a j)=c.2 := congrArg Prod.snd (hc j)
    let g : Fin (c.1+1) → E := e ∘ a
    have hg (j : Fin (c.1+1)) : g j ∈ c.2.val := by
      simpa [g,hb' j] using heb (a j)
    let f := meetTuple c.1 g
    apply hcap c.1 a ha hn f
    intro j
    refine ⟨?_,meetTuple_le c.1 g j⟩
    have hh := hmeet (a j)
    rw [hn j,hb' j] at hh
    exact hh g hg
  have hcov : (univ : Set I) ⊆ ⋃ c : ℕ × B, L c :=
    fun i _ => mem_iUnion.mpr ⟨(n i,b i),rfl⟩
  letI : Countable (univ : Set I) := ((Set.countable_iUnion (fun c => (hfin c).countable)).mono hcov).to_subtype
  exact (show Function.Injective (fun i : I => (⟨i,mem_univ i⟩ : (univ : Set I))) from
    fun i j h => congrArg Subtype.val h).countable

#print axioms meetTuple_le
#print axioms meetTuple_const
#print axioms meetTuple_cont
#print axioms finite_meet_neighborhood
#print axioms countable_of_finite_capacity
end FiniteMeetCapacity


namespace CliffordCapacity
open Set Topology InverseFiber
universe w
variable {S : Type w} [Semigroup S]
variable (D : InverseData S)
theorem source_mul_clifford (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (x y : S) :
    source D (x*y)=source D x*source D y := by
  have h : D.inv y*source D x=source D x*D.inv y := hcentral (D.inv y) (sourceIndex D x)
  unfold source
  rw [D.rev]
  calc
    _ = D.inv y*(source D x*y) := by simp only [source,mul_assoc]
    _ = (D.inv y*source D x)*y := (mul_assoc _ _ _).symm
    _ = (source D x*D.inv y)*y := by rw [h]
    _ = source D x*source D y := mul_assoc _ _ _

theorem source_of_idem (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (e : Idem S) : source D e.val=e.val := by
  unfold source
  rw [inv_idem_fixed D (fun e f => hcentral e.val f),e.property]

theorem source_inv_clifford (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (x : S) : source D (D.inv x)=source D x :=
  (source_inv D x).trans (centralizer_Clifford D x (hcentral x)).symm

abbrev GroupFiber (D : InverseData S) (e : Idem S) := {x : S // source D x=e.val}

def fiberGroup (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (e : Idem S) : Group (GroupFiber D e) := by
  letI : Mul (GroupFiber D e) :=
    ⟨fun x y => ⟨x.val*y.val,by
      rw [source_mul_clifford D hcentral,x.property,y.property,e.property]⟩⟩
  letI : Inv (GroupFiber D e) :=
    ⟨fun x => ⟨D.inv x.val,(source_inv_clifford D hcentral x.val).trans x.property⟩⟩
  letI : One (GroupFiber D e) := ⟨⟨e.val,source_of_idem D hcentral e⟩⟩
  apply Group.ofLeftAxioms
  · intro x y z
    exact Subtype.ext (mul_assoc x.val y.val z.val)
  · intro x
    apply Subtype.ext
    change e.val*x.val=x.val
    calc
      e.val*x.val = source D x.val*x.val := congrArg (fun z : S => z*x.val) x.property.symm
      _ = target D x.val*x.val := congrArg (fun z : S => z*x.val) (centralizer_Clifford D x.val (hcentral x.val))
      _ = x.val := D.regular x.val
  · intro x
    exact Subtype.ext x.property

section Topology
variable [TopologicalSpace S] [ContinuousMul S] [T2Space S] [CompactSpace S]

omit [T2Space S] [CompactSpace S] in
def fiberTopologicalGroup (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (hc : Continuous D.inv) (e : Idem S) :
    @IsTopologicalGroup (GroupFiber D e) inferInstance (fiberGroup D hcentral e) := by
  letI := fiberGroup D hcentral e
  exact {
    continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    continuous_inv := (hc.comp continuous_subtype_val).subtype_mk _ }

theorem fiberCompact (hc : Continuous D.inv) (e : Idem S) :
    CompactSpace (GroupFiber D e) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (hc.mul continuous_id)
    continuous_const : IsClosed {x : S | source D x=e.val}).isCompact

/-- The finite number of left translates required at one fiber also
covers every nearby lower fiber, using translations by its own group. -/
theorem local_finite_cover (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (hc : Continuous D.inv) (U : Set S) (hU : IsOpen U)
    (x : S) (hx : x∈U) :
    ∃ n : ℕ, ∃ V : Set (Idem S), IsOpen V ∧ sourceIndex D x∈V ∧
      ∀ f∈V, source D x*f.val=f.val →
        ∃ F : Finset S, F.card≤n ∧
          (∀ a∈F, source D a=f.val) ∧
          ∀ z : S, source D z=f.val → ∃ a∈F, a*z∈U := by
  classical
  let e := sourceIndex D x
  let A := {z : S | source D z=e.val}
  have hA : IsClosed A := isClosed_eq (hc.mul continuous_id) continuous_const
  have hcover : A ⊆ ⋃ a : A, (fun z : S => a.val*z) ⁻¹' U := by
    intro z hz
    let a := x*D.inv z
    have ha : a∈A := by
      change source D (x*D.inv z)=source D x
      rw [source_mul_clifford D hcentral,source_inv_clifford D hcentral]
      change source D z=source D x at hz
      rw [hz,source_idem]
    have haz : a*z=x := by
      change (x*D.inv z)*z=x
      rw [mul_assoc]
      change x*source D z=x
      change source D z=source D x at hz
      rw [hz]
      exact regular_right D x
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by change a*z∈U; rwa [haz]⟩
  obtain ⟨T,hT⟩ := hA.isCompact.elim_finite_subcover
    (fun a : A => (fun z : S => a.val*z) ⁻¹' U)
    (fun _ => hU.preimage (continuous_const.mul continuous_id)) hcover
  let O : Set S := ⋃ a∈T, (fun z : S => a.val*z) ⁻¹' U
  have hO : IsOpen O := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ =>
    hU.preimage (continuous_const.mul continuous_id)))
  have hs : Continuous (sourceIndex D) := (hc.mul continuous_id).subtype_mk _
  letI : T2Space (Idem S) := inferInstanceAs (T2Space {e : S // e*e=e})
  let V : Set (Idem S) := (sourceIndex D '' Oᶜ)ᶜ
  have hV : IsOpen V := (hO.isClosed_compl.isCompact.image hs).isClosed.isOpen_compl
  have heV : e∈V := by
    rintro ⟨z,hz,hze⟩
    exact hz (hT (congrArg Subtype.val hze))
  refine ⟨T.card,V,hV,heV,?_⟩
  intro f hf hfe
  let F : Finset S := T.image (fun a => a.val*f.val)
  refine ⟨F,Finset.card_image_le,?_,?_⟩
  · intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    rw [source_mul_clifford D hcentral,source_of_idem D hcentral]
    exact (congrArg (fun z : S => z*f.val) a.property).trans hfe
  · intro z hz
    have hzO : z∈O := by
      by_contra h
      exact hf ⟨z,h,Subtype.ext hz⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp hzO
    obtain ⟨haT,haz⟩ := mem_iUnion.mp ha
    refine ⟨a.val*f.val,Finset.mem_image.mpr ⟨a,haT,rfl⟩,?_⟩
    change a.val*z∈U at haz
    have hfix : f.val*z=z := by
      calc
        f.val*z = source D z*z := congrArg (fun a : S => a*z) hz.symm
        _ = target D z*z := congrArg (fun a : S => a*z) (centralizer_Clifford D z (hcentral z))
        _ = z := D.regular z
    rwa [mul_assoc,hfix]

end Topology

#print axioms source_mul_clifford
#print axioms fiberGroup
#print axioms fiberTopologicalGroup
#print axioms fiberCompact
#print axioms local_finite_cover
end CliffordCapacity


namespace CliffordCapacity
open Set Topology TopologicalSpace InverseFiber MeasureTheory
open scoped BigOperators ENNReal
universe w

/-- Haar probability rules out n+1 disjoint opens that each cover a compact
group using at most n left translations. No second countability of G. -/
theorem compact_group_capacity {G : Type w} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (n : ℕ) (U : Fin (n+1) → Set G) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcov : ∀ i, ∃ F : Finset G, F.card≤n ∧
      ∀ z : G, ∃ a∈F, a*z∈U i) : False := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (⊤ : PositiveCompacts G)
  haveI : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  have hμ : μ univ=1 := by
    simpa [μ] using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))
  have hmass (i : Fin (n+1)) : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞)*μ (U i) := by
    obtain ⟨F,hF,hcover⟩ := hcov i
    have hsub : (univ : Set G) ⊆ ⋃ a : F, (fun z : G => a.val*z) ⁻¹' U i := by
      intro z _
      obtain ⟨a,ha,haz⟩ := hcover z
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,haz⟩
    calc
      1 = μ univ := hμ.symm
      _ ≤ μ (⋃ a : F, (fun z : G => a.val*z) ⁻¹' U i) := measure_mono hsub
      _ ≤ ∑' a : F, μ ((fun z : G => a.val*z) ⁻¹' U i) := measure_iUnion_le _
      _ = (F.card : ℝ≥0∞)*μ (U i) := by
        rw [tsum_fintype]
        simp only [measure_preimage_mul,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ ≤ (n : ℝ≥0∞)*μ (U i) := mul_le_mul_right' (by exact_mod_cast hF) _
  have hsum : (∑ i : Fin (n+1), μ (U i)) ≤ 1 := by
    rw [← tsum_fintype,← measure_iUnion hd (fun i => (ho i).measurableSet),← hμ]
    exact measure_mono (subset_univ _)
  have hbad : ((n+1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
    calc
      _ = ∑ _i : Fin (n+1), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ i : Fin (n+1), (n : ℝ≥0∞)*μ (U i) :=
        Finset.sum_le_sum (fun i _ => hmass i)
      _ = (n : ℝ≥0∞)*(∑ i : Fin (n+1), μ (U i)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ≥0∞)*1 := mul_le_mul_left' hsum _
      _ = _ := mul_one _
  have hnat : n+1≤n := by exact_mod_cast hbad
  omega

section Semigroup
variable {S : Type w} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]
theorem fiber_cover_capacity (D : InverseData S) (hc : Continuous D.inv)
    (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x) (f : Idem S) (n : ℕ) (U : Fin (n+1) → Set S)
    (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcov : ∀ i, ∃ F : Finset S, F.card≤n ∧
      (∀ a∈F, source D a=f.val) ∧
      ∀ z : S, source D z=f.val → ∃ a∈F, a*z∈U i) : False := by
  classical
  let G := GroupFiber D f
  letI : Group G := fiberGroup D hcentral f
  letI : IsTopologicalGroup G := fiberTopologicalGroup D hcentral hc f
  letI : CompactSpace G := fiberCompact D hc f
  let W (i : Fin (n+1)) : Set G := Subtype.val ⁻¹' U i
  apply compact_group_capacity n W (fun i => (ho i).preimage continuous_subtype_val)
  · intro i j hij
    exact Set.disjoint_left.mpr (fun z hz hw => Set.disjoint_left.mp (hd hij) hz hw)
  · intro i
    obtain ⟨F,hF,hsrc,hc⟩ := hcov i
    let a (z : F) : G := ⟨z.val,hsrc z.val z.property⟩
    let T : Finset G := F.attach.image a
    refine ⟨T,(Finset.card_image_le).trans (by simpa using hF),?_⟩
    intro z
    obtain ⟨b,hb,hbz⟩ := hc z.val z.property
    refine ⟨a ⟨b,hb⟩,Finset.mem_image.mpr ⟨⟨b,hb⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
    exact hbz

/-- Direct Clifford CCC theorem. Compact group Haar and finitely many
controlled meets replace Lawson and metrizability of all groups. -/
theorem Clifford_CCC_secondCountable (D : InverseData S) (hc : Continuous D.inv)
    (hcentral : ∀ (x : S) (e : Idem S), x*e.val=e.val*x)
    [SecondCountableTopology (Idem S)] :
    RelCCC (univ : Set S) := by
  classical
  let hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val := fun e f => hcentral e.val f
  letI : SemilatticeInf (Idem S) := idemSemilattice hcomm
  have hm : Continuous (fun p : Idem S×Idem S => p.1 ⊓ p.2) := by
    change Continuous (fun p : Idem S×Idem S => idemMul hcomm p.1 p.2)
    exact ((idem_val_continuous.comp continuous_fst).mul
      (idem_val_continuous.comp continuous_snd)).subtype_mk _
  intro I U ho hn hd
  choose x hx using hn
  choose n V hV he hcover using
    fun i => local_finite_cover D hcentral hc (U i) (ho i) (x i) (hx i).1
  apply FiniteMeetCapacity.countable_of_finite_capacity hm
    (fun i => sourceIndex D (x i)) V n hV he
  intro k a ha hn' f hf
  apply fiber_cover_capacity D hc hcentral f k (U ∘ a) (fun i => ho (a i))
  · intro i j hij
    have hh := hd (a i) (a j) (ha.ne hij)
    simpa only [Function.comp_apply,inter_univ] using hh
  · intro i
    have hh : (sourceIndex D (x (a i)) ⊓ f : Idem S) = f := inf_eq_right.mpr (hf i).2
    have hle := congrArg (fun e : Idem S => e.val) hh
    change source D (x (a i))*f.val=f.val at hle
    obtain ⟨F,hF,hsrc,hcov⟩ := hcover (a i) f (hf i).1 hle
    exact ⟨F,by simpa only [hn' i] using hF,hsrc,hcov⟩

end Semigroup

#print axioms compact_group_capacity
#print axioms fiber_cover_capacity
#print axioms Clifford_CCC_secondCountable
end CliffordCapacity

namespace InverseFiber
open Set Topology
universe w
variable {S : Type w} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]
variable [T2Space S] [CompactSpace S]

/-- The original P1011(b): only compact topological inverse semigroup
and second-countable idempotents. No Lawson or group-size assumption. -/
theorem P1011b_general (D : InverseData S) (hc : Continuous D.inv)
    (hcomm : ∀ e f : Idem S, e.val*f.val=f.val*e.val)
    [SecondCountableTopology (Idem S)] : RelCCC (univ : Set S) := by
  letI : SecondCountableTopology (Idem (CentralSpace S)) := centralIdem_secondCountable hcomm
  exact CCC_of_centralSpace D hc hcomm
    (CliffordCapacity.Clifford_CCC_secondCountable (centralData D hcomm)
      (centralData_continuous D hc hcomm) central_all_commute)

#print axioms P1011b_general
end InverseFiber
