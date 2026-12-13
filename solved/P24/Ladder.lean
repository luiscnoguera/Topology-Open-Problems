import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.GDelta.UniformSpace
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Separation.Basic
open Set
namespace Ladder
variable {X D P : Type*} [TopologicalSpace X] [T1Space X]

def BCO (B : Set (Set X)) : Prop :=
  (∀ U ∈ B, IsOpen U) ∧
  (∀ x U, IsOpen U → x ∈ U → ∃ V ∈ B, x ∈ V ∧ V ⊆ U) ∧
  ∀ (x : X) (s : ℕ → Set X), (∀ n, s n ∈ B) → (∀ n, s (n+1) ⊂ s n) →
    (∀ n, x ∈ s n) → ∀ U, IsOpen U → x ∈ U → ∃ n, s n ⊆ U

def Escape (path : D → Set P) :=
  ∀ E : List P → P → Set D, (∀ h p, (E h p).Subsingleton) →
    ∃ d, ∀ h : List P, (∀ p ∈ h, p ∈ path d) → ∀ p ∈ path d, d ∉ E h p

theorem trapped {x y : X} (ne : x ≠ y) (s : ℕ → Set X) (hy : ∀ n, y ∈ s n)
    (base : ∀ U, IsOpen U → x ∈ U → ∃ n, s n ⊆ U) : False := by
  obtain ⟨n,hn⟩ := base {y}ᶜ isClosed_singleton.isOpen_compl ne
  exact hn (hy n) rfl

theorem obstruction (path : D → Set P) (C : P → Set X) (a b : D → X)
    (ne : ∀ d, a d ≠ b d)
    (pair : ∀ d, ∀ p ∈ path d, a d ∈ C p ∧ b d ∈ C p)
    (nearby : ∀ d U V, IsOpen U → IsOpen V → a d ∈ U → b d ∈ V →
      ∃ p ∈ path d, ∀ e, p ∈ path e → e ≠ d →
        ∃ q ∈ path e, C q ⊆ U ∨ C q ⊆ V)
    (esc : Escape path) (B : Set (Set X)) (bc : BCO B) : False := by
  classical
  let ok := fun (W : Set X) (p : P) (T : Set X) => T ∈ B ∧ T ⊂ W ∧ C p ⊆ T
  let pick := fun W p => Classical.epsilon (ok W p)
  let cell := fun h : List P => h.foldr (fun p W => pick W p) (univ : Set X)
  let bad := fun h d => ¬ ∃ p ∈ path d, ∃ T, ok (cell h) p T
  let E := fun h p => {d | bad h d ∧ p ∈ path d ∧ ∀ e, bad h e → p ∈ path e → e = d}
  have one : ∀ h p, (E h p).Subsingleton := by
    intro h p d hd e he
    exact he.2.2 d hd.1 hd.2.1
  obtain ⟨d,hd⟩ := esc E one
  let Good := fun h => (∀ p ∈ h, p ∈ path d) ∧ IsOpen (cell h) ∧
    a d ∈ cell h ∧ b d ∈ cell h
  have ext (h : List P) (g : Good h) : ∃ p ∈ path d, ∃ T, ok (cell h) p T := by
    by_contra fail
    obtain ⟨U,u,au,hu⟩ := bc.2.1 (a d) (cell h ∩ {b d}ᶜ)
      (g.2.1.inter isClosed_singleton.isOpen_compl) ⟨g.2.2.1,ne d⟩
    obtain ⟨V,v,bv,hv⟩ := bc.2.1 (b d) (cell h ∩ {a d}ᶜ)
      (g.2.1.inter isClosed_singleton.isOpen_compl) ⟨g.2.2.2,(ne d).symm⟩
    obtain ⟨p,hp,k⟩ := nearby d U V (bc.1 _ u) (bc.1 _ v) au bv
    apply hd h g.1 p hp
    refine ⟨fail,hp,?_⟩
    intro e f pe
    by_contra ed
    obtain ⟨q,hq,m|m⟩ := k e pe ed
    · exact f ⟨q,hq,U,u,⟨fun _ z => (hu z).1,fun z => (hu (z g.2.2.2)).2 rfl⟩,m⟩
    · exact f ⟨q,hq,V,v,⟨fun _ z => (hv z).1,fun z => (hv (z g.2.2.1)).2 rfl⟩,m⟩
  have step (h : Subtype Good) : ∃ j : Subtype Good,
      cell j.val ∈ B ∧ cell j.val ⊂ cell h.val := by
    obtain ⟨p,hp,t⟩ := ext h.val h.property
    have m : ok (cell h.val) p (cell (p :: h.val)) := Classical.epsilon_spec t
    have g : Good (p :: h.val) := by
      refine ⟨?_,bc.1 _ m.1,m.2.2 (pair d p hp).1,m.2.2 (pair d p hp).2⟩
      simpa only [List.forall_mem_cons] using And.intro hp h.property.1
    exact ⟨⟨_,g⟩,m.1,m.2.1⟩
  choose next hn using step
  let start : Subtype Good := ⟨[],by exact ⟨by simp,isOpen_univ,mem_univ _,mem_univ _⟩⟩
  let run := fun n : ℕ => next^[n] start
  have spec (n : ℕ) : cell (run (n+1)).val ∈ B ∧
      cell (run (n+1)).val ⊂ cell (run n).val := by
    unfold run
    rw [Function.iterate_succ_apply']
    exact hn _
  let s := fun n => cell (run (n+1)).val
  exact trapped (ne d) s (fun n => (run (n+1)).property.2.2.2)
    (bc.2.2 _ s (fun n => (spec n).1) (fun n => (spec (n+1)).2)
      (fun n => (run (n+1)).property.2.2.1))
#print axioms trapped
#print axioms obstruction

theorem escape_of_limits [LinearOrder D] [Nonempty D]
    (path low : D → Set P) (small : ∀ d, (low d).Countable)
    (mono : Monotone low)
    (bound : ∀ S : Set D, S.Countable → ∃ d, ∀ e ∈ S, e < d)
    (lim : ∀ f : ℕ → D, StrictMono f → ∃ d, (∀ i, f i < d) ∧
      ∀ p ∈ path d, ∃ i, p ∈ low (f i)) : Escape path := by
  classical
  intro E one
  have step (d : D) : ∃ y, d < y ∧ ∀ h : List P, (∀ p ∈ h, p ∈ low d) →
      ∀ p ∈ low d, ∀ e ∈ E h p, e < y := by
    letI := (small d).to_subtype
    let S := ⋃ h : List (low d), ⋃ p : low d, E (h.map Subtype.val) p.val
    have cs : S.Countable := Set.countable_iUnion fun h =>
      Set.countable_iUnion fun p => (one _ _).countable
    obtain ⟨y,hy⟩ := bound _ (cs.insert d)
    refine ⟨y,hy d (by simp),?_⟩
    intro h hh p hp e he
    apply hy e
    apply Set.mem_insert_of_mem
    refine mem_iUnion.mpr ⟨h.attach.map (fun t => (⟨t.val,hh _ t.property⟩ : low d)),
      mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩⟩
    simpa [List.map_map, Function.comp_def] using he
  choose next hn using step
  let f := fun n : ℕ => next^[n] (Classical.arbitrary D)
  have inc (n : ℕ) : f n < f (n+1) := by
    unfold f
    rw [Function.iterate_succ_apply']
    exact (hn _).1
  have sm := strictMono_nat_of_lt_succ inc
  obtain ⟨d,hd,hp⟩ := lim f sm
  have finite (h : List P) (hh : ∀ p ∈ h, p ∈ path d) :
      ∃ i, ∀ p ∈ h, p ∈ low (f i) := by
    induction h with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨i,hi⟩ := hp a (hh _ (by simp))
      obtain ⟨j,hj⟩ := ih (fun p m => hh p (List.mem_cons_of_mem _ m))
      refine ⟨max i j,?_⟩
      intro p m
      rcases List.mem_cons.mp m with rfl|m
      · exact mono (sm.monotone (le_max_left _ _)) hi
      · exact mono (sm.monotone (le_max_right _ _)) (hj _ m)
  refine ⟨d,?_⟩
  intro h hh p m e
  obtain ⟨i,hi⟩ := finite (p :: h) (by rw [List.forall_mem_cons]; exact ⟨m,hh⟩)
  have lt := (hn (f i)).2 h (fun t mt => hi t (List.mem_cons_of_mem _ mt))
    p (hi p (by simp)) d e
  apply (not_lt_of_ge (hd (i+1)).le)
  unfold f
  rw [Function.iterate_succ_apply']
  exact lt
#print axioms escape_of_limits

theorem noBCO [LinearOrder D] [Nonempty D] [LinearOrder X] [OrderClosedTopology X]
    (path low : D → Set P) (small : ∀ d, (low d).Countable)
    (mono : Monotone low)
    (bound : ∀ S : Set D, S.Countable → ∃ d, ∀ e ∈ S, e < d)
    (lim : ∀ f : ℕ → D, StrictMono f → ∃ d, (∀ i, f i < d) ∧
      ∀ p ∈ path d, ∃ i, p ∈ low (f i))
    (C : P → Set X) (a b : D → X) (ab : ∀ d, a d < b d)
    (sep : ∀ e d, e ≠ d → b e < a d ∨ b d < a e)
    (pair : ∀ d, ∀ p ∈ path d, a d ∈ C p ∧ b d ∈ C p)
    (shrink : ∀ d W, IsOpen W → a d ∈ W → b d ∈ W → ∃ p ∈ path d, C p ⊆ W)
    (B : Set (Set X)) : ¬ BCO B := by
  intro bc
  refine obstruction path C a b (fun d => (ab d).ne) pair ?_
    (escape_of_limits path low small mono bound lim) B bc
  intro d U V hu hv ha hb
  obtain ⟨p,hp,k⟩ := shrink d _ ((hu.inter (isOpen_Iio (a := b d))).union
    (hv.inter (isOpen_Ioi (a := a d)))) (Or.inl ⟨ha,ab d⟩) (Or.inr ⟨hb,ab d⟩)
  refine ⟨p,hp,?_⟩
  intro e pe ed
  have ma := k (pair e p pe).1
  have mb := k (pair e p pe).2
  rcases sep e d ed with l|r
  · obtain ⟨q,hq,s⟩ := shrink e U hu
      (ma.elim And.left (fun z => False.elim ((not_lt_of_ge ((ab e).trans l).le) z.2)))
      (mb.elim And.left (fun z => False.elim ((not_lt_of_ge l.le) z.2)))
    exact ⟨q,hq,Or.inl s⟩
  · obtain ⟨q,hq,s⟩ := shrink e V hv
      (ma.elim (fun z => False.elim ((not_lt_of_ge r.le) z.2)) And.left)
      (mb.elim (fun z => False.elim ((not_lt_of_ge (r.trans (ab e)).le) z.2)) And.left)
    exact ⟨q,hq,Or.inr s⟩
#print axioms noBCO

omit [T1Space X] in
theorem compact_code {Y : Type*} [MetricSpace Y] (K A : Set X) (f : X → Y)
    (hk : IsCompact K) (sub : K ⊆ A) (ga : IsGδ A)
    (hf : Continuous f) (inj : InjOn f A) :
    IsGδ K ∧ TopologicalSpace.MetrizableSpace K := by
  have eq : K = A ∩ f ⁻¹' (f '' K) := by
    ext x
    constructor
    · exact fun h => ⟨sub h,x,h,rfl⟩
    · rintro ⟨hx,y,hy,e⟩
      exact inj (sub hy) hx e ▸ hy
  constructor
  · rw [eq]
    apply ga.inter
    obtain ⟨T,o,c,t⟩ := (hk.image hf).isClosed.isGδ
    refine ⟨(fun U => f ⁻¹' U) '' T,?_,c.image _,?_⟩
    · rintro _ ⟨U,m,rfl⟩
      exact (o U m).preimage hf
    · rw [t]
      ext x
      simp [Set.mem_sInter]
  · letI := isCompact_iff_compactSpace.mp hk
    have emb := (hf.comp (continuous_subtype_val (p := (· ∈ K)))).isClosedEmbedding
      (fun x y h => Subtype.ext (inj (sub x.property) (sub y.property) h))
    exact emb.isEmbedding.metrizableSpace
#print axioms compact_code
end Ladder
