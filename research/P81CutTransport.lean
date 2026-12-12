import P81CutCore
import P81RectangleTransfers

namespace P81CutTransport
open Set Topology
open P81Cut P81Rect TestSpaceCertificates FunctionCertificates DirectSplitting

variable {X L : Type} [TopologicalSpace X] [TopologicalSpace L]

def encode (f : C(X,ℝ)) : Cut X where
  lower q := f ⁻¹' Ioi (q : ℝ)
  upper q := f ⁻¹' Iio (q : ℝ)
  lower_open _ := isOpen_Ioi.preimage f.continuous
  upper_open _ := isOpen_Iio.preimage f.continuous
  lower_nonempty x := by
    obtain ⟨q,_,hq⟩ := exists_rat_btwn (show f x - 1 < f x by linarith)
    exact ⟨q,hq⟩
  upper_nonempty x := by
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (show f x < f x + 1 by linarith)
    exact ⟨q,hq⟩
  lower_mono := by
    intro q r h x hx
    exact (show (q : ℝ) ≤ (r : ℝ) by exact_mod_cast h).trans_lt hx
  upper_mono := by
    intro q r h x hx
    exact hx.trans_le (show (q : ℝ) ≤ (r : ℝ) by exact_mod_cast h)
  lower_round := by
    intro q x hx
    obtain ⟨r,hqr,hr⟩ := exists_rat_btwn (show (q : ℝ) < f x from hx)
    exact ⟨r,by exact_mod_cast hqr,hr⟩
  upper_round := by
    intro q x hx
    obtain ⟨r,hr,hrq⟩ := exists_rat_btwn (show f x < (q : ℝ) from hx)
    exact ⟨r,by exact_mod_cast hrq,hr⟩
  disjoint := by
    intro q r h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hle : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge hle) (hy.trans hx)
  cover := by
    intro q r h
    apply eq_univ_of_forall
    intro x
    have hqr : (q : ℝ) < (r : ℝ) := by exact_mod_cast h
    by_cases hx : (q : ℝ) < f x
    · exact Or.inl hx
    · exact Or.inr ((le_of_not_gt hx).trans_lt hqr)

noncomputable def decode (a : Cut X) : C(X,ℝ) :=
  ⟨value a,value_continuous a⟩

theorem decode_encode (f : C(X,ℝ)) : decode (encode f) = f := by
  apply cut_unique
  intro q
  ext x
  exact (lower_iff (encode f) x q).symm

theorem encode_decode (a : Cut X) : encode (decode a) = a := by
  have hl : (encode (decode a)).lower = a.lower := by
    funext q
    ext x
    exact (lower_iff a x q).symm
  have hu : (encode (decode a)).upper = a.upper := by
    funext q
    ext x
    exact (upper_iff a x q).symm
  cases a
  cases h : encode (decode _) 
  simp_all

noncomputable def cutEquiv : Cut X ≃ C(X,ℝ) :=
  ⟨decode,encode,encode_decode,decode_encode⟩

def ray (s : Bool) (q : ℚ) : Set ℝ :=
  if s then Ioi (q : ℝ) else Iio (q : ℝ)

def cutRay (a : Cut X) (s : Bool) (q : ℚ) : Set X :=
  if s then a.lower q else a.upper q

theorem ray_open (s : Bool) (q : ℚ) : IsOpen (ray s q) := by
  cases s <;> simp [ray,isOpen_Ioi,isOpen_Iio]

theorem cutRay_eq (a : Cut X) (s : Bool) (q : ℚ) :
    cutRay a s q = decode a ⁻¹' ray s q := by
  cases s
  · ext x
    exact upper_iff a x q
  · ext x
    exact lower_iff a x q

abbrev RayIndex (a : Cut X) :=
  {i : X × ℚ × Bool // i.1 ∈ cutRay a i.2.2 i.2.1}

def CutCell (p : L → X) (V : Set X) (s : Bool) (q : ℚ) : Set (Cut X) :=
  {a | p ⁻¹' V ⊆ p ⁻¹' cutRay a s q}

theorem cell_iff (p : L → X) (V : Set X) (a : Cut X) (s : Bool) (q : ℚ) :
    a ∈ CutCell p V s q ↔ decode a ∈ SourceRect p (p ⁻¹' V) (ray s q) := by
  change (p ⁻¹' V ⊆ p ⁻¹' cutRay a s q) ↔ _
  rw [cutRay_eq]
  rfl

def CutStep (p : L → X) (B : Set (Cut X)) : Set (Cut X) :=
  {a | ∃ V : RayIndex a → Set X,
    (∀ i, PatchOpen p (V i) ∧ i.1.1 ∈ V i ∧
      a ∈ CutCell p (V i) i.1.2.2 i.1.2.1) ∧
    FIP B (fun i => CutCell p (V i) i.1.2.2 i.1.2.1)}

theorem common_label_transport {A M I : Type} (e : A ≃ M)
    (B : Set A) (P : I → Set A) (R : I → Set M)
    (h : ∀ a i, a ∈ P i ↔ e a ∈ R i) :
    FIP B P ↔ FIP (e '' B) R := by
  constructor
  · intro H F
    obtain ⟨a,ha,haF⟩ := H F
    exact ⟨e a,⟨a,ha,rfl⟩,fun i hi => (h a i).mp (haF i hi)⟩
  · intro H F
    obtain ⟨g,⟨a,ha,rfl⟩,hg⟩ := H F
    exact ⟨a,ha,fun i hi => (h a i).mpr (hg i hi)⟩

#print axioms decode_encode
#print axioms encode_decode
#print axioms cutEquiv
#print axioms ray_open
#print axioms cutRay_eq
#print axioms cell_iff
#print axioms common_label_transport
end P81CutTransport
