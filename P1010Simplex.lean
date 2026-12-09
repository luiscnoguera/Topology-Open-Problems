import Mathlib

/-! Candidate counterexample to P1010: the four vertices of the
probability simplex and the six edge midpoints, with half the L1 metric.
The lower bound uses only the four singleton cuts, the three 2+2 cuts,
and the equilateral metric. The certificate is an exact integer-weighted
sum of triangle inequalities, norm bounds, and cone linearity identities. -/
namespace P1010Simplex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev A := Fin 4
abbrev X := Fin 10

def ends (x : X) : A × A :=
  match x.val with
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (2,2)
  | 3 => (3,3)
  | 4 => (0,1)
  | 5 => (0,2)
  | 6 => (0,3)
  | 7 => (1,2)
  | 8 => (1,3)
  | _ => (2,3)

def share (x y : X) : Prop :=
  (ends x).1 = (ends y).1 ∨ (ends x).1 = (ends y).2 ∨
  (ends x).2 = (ends y).1 ∨ (ends x).2 = (ends y).2

noncomputable def dist10 (x y : X) : ℝ := by
  classical
  exact if x = y then 0 else if share x y then 1/2 else 1

def embed (a : A) : X := ⟨a.val, by omega⟩

def dist4 (x y : A) : ℝ := if x=y then 0 else 1

theorem embed_dist (a b : A) : dist10 (embed a) (embed b) = dist4 a b := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,share,ends,embed,dist4]

theorem dist10_symm (x y : X) : dist10 x y = dist10 y x := by
  fin_cases x <;> fin_cases y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,share,ends]

theorem dist10_nonneg (x y : X) : 0 ≤ dist10 x y := by
  classical
  by_cases h : x=y
  · simp [dist10,h]
  · by_cases h' : share x y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,h,h']

theorem dist10_zero (x y : X) : dist10 x y = 0 ↔ x=y := by
  classical
  by_cases h : x=y
  · simp [dist10,h]
  · by_cases h' : share x y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,h,h']

theorem dist10_half (x y : X) (h : x≠y) : 1/2 ≤ dist10 x y := by
  classical
  by_cases h' : share x y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,h,h']

theorem dist10_upper (x y : X) : dist10 x y ≤ 1 := by
  classical
  by_cases h : x=y
  · simp [dist10,h]
  · by_cases h' : share x y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10,h,h']

theorem dist10_triangle (x y z : X) : dist10 x z ≤ dist10 x y + dist10 y z := by
  by_cases h : x=y
  · subst y
    have hz := (dist10_zero x x).mpr rfl
    rw [hz,zero_add]
  · by_cases h' : y=z
    · subst z
      have hz := (dist10_zero y y).mpr rfl
      rw [hz,add_zero]
    · linarith [dist10_half x y h,dist10_half y z h',dist10_upper x z]

noncomputable def simplexMetric : MetricSpace X where
  dist := dist10
  dist_self := fun x => (dist10_zero x x).mpr rfl
  dist_comm := dist10_symm
  dist_triangle := dist10_triangle
  eq_of_dist_eq_zero := fun {x y} h => (dist10_zero x y).mp h

noncomputable def scalarE (f : A → ℝ) (x : X) : ℝ :=
  (f (ends x).1 + f (ends x).2)/2

theorem scalar_restrict (f : A → ℝ) (a : A) : scalarE f (embed a) = f a := by
  fin_cases a <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, scalarE,ends,embed] <;> ring_nf <;> congr 1

theorem scalar_add (f g : A → ℝ) : scalarE (f+g) = scalarE f + scalarE g := by
  funext x
  simp only [scalarE,Pi.add_apply]
  ring

theorem scalar_smul (c : ℝ) (f : A → ℝ) : scalarE (c • f) = c • scalarE f := by
  funext x
  simp only [scalarE,Pi.smul_apply,smul_eq_mul]
  ring

theorem scalar_bound (f : A → ℝ) (L : ℝ) (_hL : 0 ≤ L)
    (h : ∀ a b : A, |f a-f b| ≤ L*dist4 a b) :
    ∀ x y : X, |scalarE f x-scalarE f y| ≤ L*dist10 x y := by
  have h01 := abs_le.mp (h 0 1)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h01
  have h02 := abs_le.mp (h 0 2)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h02
  have h03 := abs_le.mp (h 0 3)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h03
  have h12 := abs_le.mp (h 1 2)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h12
  have h13 := abs_le.mp (h 1 3)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h13
  have h23 := abs_le.mp (h 2 3)
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist4] at h23
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, scalarE,dist10,share,ends] <;>
    rw [abs_le] <;> constructor <;>
    linarith [h01.1, h01.2, h02.1, h02.2, h03.1, h03.2, h12.1, h12.2, h13.1, h13.2, h23.1, h23.2]

def bit (i : Fin 8) (a : A) : ℝ :=
  if i.val < 4 then (if a.val=i.val then 1 else 0)
  else (if a.val=0 ∨ a.val=i.val-3 then 1 else 0)

def test (i : Fin 8) (a b : A) : ℝ :=
  if i=7 then dist4 a b else |bit i a-bit i b|

def Pseudo {Y : Type} (p : Y → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x=0) ∧
  (∀ x y, p x y=p y x) ∧ (∀ x y z, p x z ≤ p x y+p y z)

theorem test_pseudo (i : Fin 8) : Pseudo (test i) := by
  by_cases h : i=7
  · subst i
    refine ⟨?_,?_,?_,?_⟩
    · intro x y
      fin_cases x <;> fin_cases y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,dist4]
    · intro x
      simp [test,dist4]
    · intro x y
      fin_cases x <;> fin_cases y <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,dist4]
    · intro x y z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,dist4]
  · refine ⟨?_,?_,?_,?_⟩
    · intro x y
      simp only [test,if_neg h]
      exact abs_nonneg _
    · intro x
      simp [test,h]
    · intro x y
      simp only [test,if_neg h]
      exact abs_sub_comm _ _
    · intro x y z
      simp only [test,if_neg h]
      exact abs_sub_le _ _ _

theorem test_bound (i : Fin 8) (a b : A) : test i a b ≤ dist4 a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,bit,dist4]

theorem pseudo_add {p q : A → A → ℝ} (hp : Pseudo p) (hq : Pseudo q) : Pseudo (p+q) := by
  obtain ⟨hp1,hp2,hp3,hp4⟩ := hp
  obtain ⟨hq1,hq2,hq3,hq4⟩ := hq
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    exact add_nonneg (hp1 x y) (hq1 x y)
  · intro x
    simp [Pi.add_apply,hp2,hq2]
  · intro x y
    simp only [Pi.add_apply,hp3 x y,hq3 x y]
  · intro x y z
    simp only [Pi.add_apply]
    linarith [hp4 x y z,hq4 x y z]

theorem cut_singles : test 0 + test 1 + test 2 + test 3 = (2:ℝ) • test 7 := by
  funext a b
  fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,bit,dist4,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem cut_doubles : test 4 + test 5 + test 6 = (2:ℝ) • test 7 := by
  funext a b
  fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, test,bit,dist4,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- This is exactly the finite-domain cone-extension requirement.
Every pseudometric on the four-point domain is Lipschitz. -/
structure KernelExtension (C : ℝ) where
  op : (A → A → ℝ) → X → X → ℝ
  pseudo : ∀ p, Pseudo p → Pseudo (op p)
  add : ∀ p q, Pseudo p → Pseudo q → op (p+q)=op p+op q
  smul : ∀ (c : ℝ) p, 0≤c → Pseudo p → op (c • p)=c • op p
  restrict : ∀ p, Pseudo p → ∀ a b : A, op p (embed a) (embed b)=p a b
  bound : ∀ p, Pseudo p → (∀ a b : A, p a b≤dist4 a b) →
    ∀ x y : X, op p x y≤C*dist10 x y

/-- Exact dual certificate. The 17 orbit representatives have integer
weights 2,4,4,3,3,12,6,4,2,8,16,4,-1,1,4,6,2.
Expand over the 24 permutations of the terminals; all unknown
distances cancel, leaving 360 <= 336*C. -/
theorem rational_lower_bound (q : Fin 8 → X → X → ℝ) (C : ℝ)
    (hSym : ∀ i x y, q i x y=q i y x)
    (hTri : ∀ i x y z, q i x z≤q i x y+q i y z)
    (hRestrict : ∀ i (a b : A), q i (embed a) (embed b)=test i a b)
    (hBound : ∀ i x y, q i x y≤C*dist10 x y)
    (hSingles : ∀ x y, q 0 x y+q 1 x y+q 2 x y+q 3 x y=2*q 7 x y)
    (hDoubles : ∀ x y, q 4 x y+q 5 x y+q 6 x y=2*q 7 x y) :
    (15:ℝ)/14 ≤ C := by
  have h0 := hTri 0 0 4 1
  rw [hSym 0 4 1] at h0
  have h1 := hTri 0 0 5 2
  rw [hSym 0 5 2] at h1
  have h2 := hTri 0 0 6 3
  rw [hSym 0 6 3] at h2
  have h3 := hTri 1 0 4 1
  rw [hSym 1 4 1] at h3
  have h4 := hTri 1 1 7 2
  rw [hSym 1 7 2] at h4
  have h5 := hTri 1 1 8 3
  rw [hSym 1 8 3] at h5
  have h6 := hTri 2 0 5 2
  rw [hSym 2 5 2] at h6
  have h7 := hTri 2 1 7 2
  rw [hSym 2 7 2] at h7
  have h8 := hTri 2 2 9 3
  rw [hSym 2 9 3] at h8
  have h9 := hTri 3 0 6 3
  rw [hSym 3 6 3] at h9
  have h10 := hTri 3 1 8 3
  rw [hSym 3 8 3] at h10
  have h11 := hTri 3 2 9 3
  rw [hSym 3 9 3] at h11
  have h12 := hTri 0 0 4 9
  have h13 := hTri 0 0 5 8
  have h14 := hTri 0 0 6 7
  have h15 := hTri 1 1 4 9
  have h16 := hTri 1 1 7 6
  rw [hSym 1 7 6] at h16
  have h17 := hTri 1 1 8 5
  rw [hSym 1 8 5] at h17
  have h18 := hTri 2 2 5 8
  have h19 := hTri 2 2 7 6
  rw [hSym 2 7 6] at h19
  have h20 := hTri 2 2 9 4
  rw [hSym 2 9 4] at h20
  have h21 := hTri 3 3 6 7
  have h22 := hTri 3 3 8 5
  rw [hSym 3 8 5] at h22
  have h23 := hTri 3 3 9 4
  rw [hSym 3 9 4] at h23
  have h24 := hTri 0 0 7 1
  rw [hSym 0 7 1] at h24
  have h25 := hTri 0 0 8 1
  rw [hSym 0 8 1] at h25
  have h26 := hTri 0 0 7 2
  rw [hSym 0 7 2] at h26
  have h27 := hTri 0 0 9 2
  rw [hSym 0 9 2] at h27
  have h28 := hTri 0 0 8 3
  rw [hSym 0 8 3] at h28
  have h29 := hTri 0 0 9 3
  rw [hSym 0 9 3] at h29
  have h30 := hTri 1 0 5 1
  rw [hSym 1 5 1] at h30
  have h31 := hTri 1 0 6 1
  rw [hSym 1 6 1] at h31
  have h32 := hTri 1 1 5 2
  rw [hSym 1 5 2] at h32
  have h33 := hTri 1 1 9 2
  rw [hSym 1 9 2] at h33
  have h34 := hTri 1 1 6 3
  rw [hSym 1 6 3] at h34
  have h35 := hTri 1 1 9 3
  rw [hSym 1 9 3] at h35
  have h36 := hTri 2 0 4 2
  rw [hSym 2 4 2] at h36
  have h37 := hTri 2 0 6 2
  rw [hSym 2 6 2] at h37
  have h38 := hTri 2 1 4 2
  rw [hSym 2 4 2] at h38
  have h39 := hTri 2 1 8 2
  rw [hSym 2 8 2] at h39
  have h40 := hTri 2 2 6 3
  rw [hSym 2 6 3] at h40
  have h41 := hTri 2 2 8 3
  rw [hSym 2 8 3] at h41
  have h42 := hTri 3 0 4 3
  rw [hSym 3 4 3] at h42
  have h43 := hTri 3 0 5 3
  rw [hSym 3 5 3] at h43
  have h44 := hTri 3 1 4 3
  rw [hSym 3 4 3] at h44
  have h45 := hTri 3 1 7 3
  rw [hSym 3 7 3] at h45
  have h46 := hTri 3 2 5 3
  rw [hSym 3 5 3] at h46
  have h47 := hTri 3 2 7 3
  rw [hSym 3 7 3] at h47
  have h48 := hTri 4 0 4 2
  rw [hSym 4 4 2] at h48
  have h49 := hTri 4 0 4 3
  rw [hSym 4 4 3] at h49
  have h50 := hTri 5 0 5 1
  rw [hSym 5 5 1] at h50
  have h51 := hTri 5 0 5 3
  rw [hSym 5 5 3] at h51
  have h52 := hTri 6 0 6 1
  rw [hSym 6 6 1] at h52
  have h53 := hTri 6 0 6 2
  rw [hSym 6 6 2] at h53
  have h54 := hTri 4 1 4 2
  rw [hSym 4 4 2] at h54
  have h55 := hTri 4 1 4 3
  rw [hSym 4 4 3] at h55
  have h56 := hTri 6 0 7 1
  rw [hSym 6 7 1] at h56
  have h57 := hTri 6 1 7 3
  rw [hSym 6 7 3] at h57
  have h58 := hTri 5 0 8 1
  rw [hSym 5 8 1] at h58
  have h59 := hTri 5 1 8 2
  rw [hSym 5 8 2] at h59
  have h60 := hTri 5 1 5 2
  rw [hSym 5 5 2] at h60
  have h61 := hTri 5 2 5 3
  rw [hSym 5 5 3] at h61
  have h62 := hTri 6 0 7 2
  rw [hSym 6 7 2] at h62
  have h63 := hTri 6 2 7 3
  rw [hSym 6 7 3] at h63
  have h64 := hTri 4 0 9 2
  rw [hSym 4 9 2] at h64
  have h65 := hTri 4 1 9 2
  rw [hSym 4 9 2] at h65
  have h66 := hTri 6 1 6 3
  rw [hSym 6 6 3] at h66
  have h67 := hTri 6 2 6 3
  rw [hSym 6 6 3] at h67
  have h68 := hTri 5 0 8 3
  rw [hSym 5 8 3] at h68
  have h69 := hTri 5 2 8 3
  rw [hSym 5 8 3] at h69
  have h70 := hTri 4 0 9 3
  rw [hSym 4 9 3] at h70
  have h71 := hTri 4 1 9 3
  rw [hSym 4 9 3] at h71
  have h72 := hTri 4 0 4 9
  have h73 := hTri 5 0 5 8
  have h74 := hTri 6 0 6 7
  have h75 := hTri 4 1 4 9
  have h76 := hTri 6 1 7 6
  rw [hSym 6 7 6] at h76
  have h77 := hTri 5 1 8 5
  rw [hSym 5 8 5] at h77
  have h78 := hTri 5 2 5 8
  have h79 := hTri 6 2 7 6
  rw [hSym 6 7 6] at h79
  have h80 := hTri 4 2 9 4
  rw [hSym 4 9 4] at h80
  have h81 := hTri 6 3 6 7
  have h82 := hTri 5 3 8 5
  rw [hSym 5 8 5] at h82
  have h83 := hTri 4 3 9 4
  rw [hSym 4 9 4] at h83
  have h84 := hTri 4 1 0 5
  rw [hSym 4 1 0] at h84
  have h85 := hTri 4 1 0 6
  rw [hSym 4 1 0] at h85
  have h86 := hTri 5 2 0 4
  rw [hSym 5 2 0] at h86
  have h87 := hTri 5 2 0 6
  rw [hSym 5 2 0] at h87
  have h88 := hTri 6 3 0 4
  rw [hSym 6 3 0] at h88
  have h89 := hTri 6 3 0 5
  rw [hSym 6 3 0] at h89
  have h90 := hTri 4 0 1 7
  have h91 := hTri 4 0 1 8
  have h92 := hTri 6 2 1 4
  rw [hSym 6 2 1] at h92
  have h93 := hTri 6 2 1 8
  rw [hSym 6 2 1] at h93
  have h94 := hTri 5 3 1 4
  rw [hSym 5 3 1] at h94
  have h95 := hTri 5 3 1 7
  rw [hSym 5 3 1] at h95
  have h96 := hTri 5 0 2 7
  have h97 := hTri 5 0 2 9
  have h98 := hTri 6 1 2 5
  have h99 := hTri 6 1 2 9
  have h100 := hTri 4 3 2 5
  rw [hSym 4 3 2] at h100
  have h101 := hTri 4 3 2 7
  rw [hSym 4 3 2] at h101
  have h102 := hTri 6 0 3 8
  have h103 := hTri 6 0 3 9
  have h104 := hTri 5 1 3 6
  have h105 := hTri 5 1 3 9
  have h106 := hTri 4 2 3 6
  have h107 := hTri 4 2 3 8
  have h108 := hTri 4 0 8 2
  rw [hSym 4 8 2] at h108
  have h109 := hTri 4 0 7 3
  rw [hSym 4 7 3] at h109
  have h110 := hTri 5 0 9 1
  rw [hSym 5 9 1] at h110
  have h111 := hTri 5 0 7 3
  rw [hSym 5 7 3] at h111
  have h112 := hTri 6 0 9 1
  rw [hSym 6 9 1] at h112
  have h113 := hTri 6 0 8 2
  rw [hSym 6 8 2] at h113
  have h114 := hTri 4 1 6 2
  rw [hSym 4 6 2] at h114
  have h115 := hTri 4 1 5 3
  rw [hSym 4 5 3] at h115
  have h116 := hTri 6 1 5 3
  rw [hSym 6 5 3] at h116
  have h117 := hTri 5 1 6 2
  rw [hSym 5 6 2] at h117
  have h118 := hTri 5 2 4 3
  rw [hSym 5 4 3] at h118
  have h119 := hTri 6 2 4 3
  rw [hSym 6 4 3] at h119
  have h120 := hTri 4 4 5 9
  have h121 := hTri 4 4 6 9
  have h122 := hTri 5 5 4 8
  rw [hSym 5 5 4] at h122
  have h123 := hTri 5 5 6 8
  have h124 := hTri 6 6 4 7
  rw [hSym 6 6 4] at h124
  have h125 := hTri 6 6 5 7
  rw [hSym 6 6 5] at h125
  have h126 := hTri 4 4 7 9
  have h127 := hTri 4 4 8 9
  have h128 := hTri 6 6 8 7
  rw [hSym 6 8 7] at h128
  have h129 := hTri 5 5 7 8
  have h130 := hTri 5 5 9 8
  rw [hSym 5 9 8] at h130
  have h131 := hTri 6 6 9 7
  rw [hSym 6 9 7] at h131
  have h132 := hTri 4 6 5 7
  rw [hSym 4 6 5] at h132
  have h133 := hTri 4 5 6 8
  have h134 := hTri 5 6 4 7
  rw [hSym 5 6 4] at h134
  have h135 := hTri 5 4 6 9
  have h136 := hTri 6 5 4 8
  rw [hSym 6 5 4] at h136
  have h137 := hTri 6 4 5 9
  have h138 := hTri 4 5 7 8
  have h139 := hTri 4 6 8 7
  rw [hSym 4 8 7] at h139
  have h140 := hTri 6 4 8 9
  have h141 := hTri 5 4 7 9
  have h142 := hTri 5 6 9 7
  rw [hSym 5 9 7] at h142
  have h143 := hTri 6 5 9 8
  rw [hSym 6 9 8] at h143
  have h144 : q 7 4 5 ≤ C/2 := by
    have hh := hBound 7 4 5
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h145 : q 7 4 6 ≤ C/2 := by
    have hh := hBound 7 4 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h146 : q 7 5 6 ≤ C/2 := by
    have hh := hBound 7 5 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h147 : q 7 4 7 ≤ C/2 := by
    have hh := hBound 7 4 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h148 : q 7 4 8 ≤ C/2 := by
    have hh := hBound 7 4 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h149 : q 7 7 8 ≤ C/2 := by
    have hh := hBound 7 7 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h150 : q 7 5 7 ≤ C/2 := by
    have hh := hBound 7 5 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h151 : q 7 5 9 ≤ C/2 := by
    have hh := hBound 7 5 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h152 : q 7 7 9 ≤ C/2 := by
    have hh := hBound 7 7 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h153 : q 7 6 8 ≤ C/2 := by
    have hh := hBound 7 6 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h154 : q 7 6 9 ≤ C/2 := by
    have hh := hBound 7 6 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h155 : q 7 8 9 ≤ C/2 := by
    have hh := hBound 7 8 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h156 : q 7 0 4 ≤ C/2 := by
    have hh := hBound 7 0 4
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h157 : q 7 0 5 ≤ C/2 := by
    have hh := hBound 7 0 5
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h158 : q 7 0 6 ≤ C/2 := by
    have hh := hBound 7 0 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h159 : q 7 1 4 ≤ C/2 := by
    have hh := hBound 7 1 4
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h160 : q 7 1 7 ≤ C/2 := by
    have hh := hBound 7 1 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h161 : q 7 1 8 ≤ C/2 := by
    have hh := hBound 7 1 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h162 : q 7 2 5 ≤ C/2 := by
    have hh := hBound 7 2 5
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h163 : q 7 2 7 ≤ C/2 := by
    have hh := hBound 7 2 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h164 : q 7 2 9 ≤ C/2 := by
    have hh := hBound 7 2 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h165 : q 7 3 6 ≤ C/2 := by
    have hh := hBound 7 3 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h166 : q 7 3 8 ≤ C/2 := by
    have hh := hBound 7 3 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h167 : q 7 3 9 ≤ C/2 := by
    have hh := hBound 7 3 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h168 : q 0 0 4 ≤ C/2 := by
    have hh := hBound 0 0 4
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h169 : q 0 0 5 ≤ C/2 := by
    have hh := hBound 0 0 5
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h170 : q 0 0 6 ≤ C/2 := by
    have hh := hBound 0 0 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h171 : q 1 1 4 ≤ C/2 := by
    have hh := hBound 1 1 4
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h172 : q 1 1 7 ≤ C/2 := by
    have hh := hBound 1 1 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h173 : q 1 1 8 ≤ C/2 := by
    have hh := hBound 1 1 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h174 : q 2 2 5 ≤ C/2 := by
    have hh := hBound 2 2 5
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h175 : q 2 2 7 ≤ C/2 := by
    have hh := hBound 2 2 7
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h176 : q 2 2 9 ≤ C/2 := by
    have hh := hBound 2 2 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h177 : q 3 3 6 ≤ C/2 := by
    have hh := hBound 3 3 6
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h178 : q 3 3 8 ≤ C/2 := by
    have hh := hBound 3 3 8
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h179 : q 3 3 9 ≤ C/2 := by
    have hh := hBound 3 3 9
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, dist10, share, ends] at hh
    linarith only [hh]
  have h180 := hDoubles 4 9
  have h181 := hDoubles 5 8
  have h182 := hDoubles 6 7
  have h183 := hSingles 4 9
  have h184 := hSingles 5 8
  have h185 := hSingles 6 7
  have h186 := hDoubles 4 5
  have h187 := hDoubles 4 6
  have h188 := hDoubles 5 6
  have h189 := hDoubles 4 7
  have h190 := hDoubles 4 8
  have h191 := hDoubles 7 8
  have h192 := hDoubles 5 7
  have h193 := hDoubles 5 9
  have h194 := hDoubles 7 9
  have h195 := hDoubles 6 8
  have h196 := hDoubles 6 9
  have h197 := hDoubles 8 9
  have h198 := hDoubles 0 4
  have h199 := hDoubles 0 5
  have h200 := hDoubles 0 6
  have h201 := hDoubles 1 4
  have h202 := hDoubles 1 7
  have h203 := hDoubles 1 8
  have h204 := hDoubles 2 5
  have h205 := hDoubles 2 7
  have h206 := hDoubles 2 9
  have h207 := hDoubles 3 6
  have h208 := hDoubles 3 8
  have h209 := hDoubles 3 9
  have h210 := hSingles 0 4
  have h211 := hSingles 0 5
  have h212 := hSingles 0 6
  have h213 := hSingles 1 4
  have h214 := hSingles 1 7
  have h215 := hSingles 1 8
  have h216 := hSingles 2 5
  have h217 := hSingles 2 7
  have h218 := hSingles 2 9
  have h219 := hSingles 3 6
  have h220 := hSingles 3 8
  have h221 := hSingles 3 9
  have r222 : q 0 0 1 = 1 := by
    have hh := hRestrict 0 0 1
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r223 : q 0 0 2 = 1 := by
    have hh := hRestrict 0 0 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r224 : q 0 0 3 = 1 := by
    have hh := hRestrict 0 0 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r225 : q 1 0 1 = 1 := by
    have hh := hRestrict 1 0 1
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r226 : q 1 1 2 = 1 := by
    have hh := hRestrict 1 1 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r227 : q 1 1 3 = 1 := by
    have hh := hRestrict 1 1 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r228 : q 2 0 2 = 1 := by
    have hh := hRestrict 2 0 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r229 : q 2 1 2 = 1 := by
    have hh := hRestrict 2 1 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r230 : q 2 2 3 = 1 := by
    have hh := hRestrict 2 2 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r231 : q 3 0 3 = 1 := by
    have hh := hRestrict 3 0 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r232 : q 3 1 3 = 1 := by
    have hh := hRestrict 3 1 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r233 : q 3 2 3 = 1 := by
    have hh := hRestrict 3 2 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r234 : q 4 0 2 = 1 := by
    have hh := hRestrict 4 0 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r235 : q 4 0 3 = 1 := by
    have hh := hRestrict 4 0 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r236 : q 5 0 1 = 1 := by
    have hh := hRestrict 5 0 1
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r237 : q 5 0 3 = 1 := by
    have hh := hRestrict 5 0 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r238 : q 6 0 1 = 1 := by
    have hh := hRestrict 6 0 1
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r239 : q 6 0 2 = 1 := by
    have hh := hRestrict 6 0 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r240 : q 4 1 2 = 1 := by
    have hh := hRestrict 4 1 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r241 : q 4 1 3 = 1 := by
    have hh := hRestrict 4 1 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r242 : q 6 1 3 = 1 := by
    have hh := hRestrict 6 1 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r243 : q 5 1 2 = 1 := by
    have hh := hRestrict 5 1 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r244 : q 5 2 3 = 1 := by
    have hh := hRestrict 5 2 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r245 : q 6 2 3 = 1 := by
    have hh := hRestrict 6 2 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r246 : q 4 0 1 = 0 := by
    have hh := hRestrict 4 0 1
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r247 : q 5 0 2 = 0 := by
    have hh := hRestrict 5 0 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r248 : q 6 0 3 = 0 := by
    have hh := hRestrict 6 0 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r249 : q 6 1 2 = 0 := by
    have hh := hRestrict 6 1 2
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r250 : q 5 1 3 = 0 := by
    have hh := hRestrict 5 1 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have r251 : q 4 2 3 = 0 := by
    have hh := hRestrict 4 2 3
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, embed, test, bit, dist4] at hh
    exact hh
  have hcertificate : (360:ℝ) ≤ 336*C := by
    linear_combination 4 * h0
    + 4 * h1
    + 4 * h2
    + 4 * h3
    + 4 * h4
    + 4 * h5
    + 4 * h6
    + 4 * h7
    + 4 * h8
    + 4 * h9
    + 4 * h10
    + 4 * h11
    + 8 * h12
    + 8 * h13
    + 8 * h14
    + 8 * h15
    + 8 * h16
    + 8 * h17
    + 8 * h18
    + 8 * h19
    + 8 * h20
    + 8 * h21
    + 8 * h22
    + 8 * h23
    + 4 * h24
    + 4 * h25
    + 4 * h26
    + 4 * h27
    + 4 * h28
    + 4 * h29
    + 4 * h30
    + 4 * h31
    + 4 * h32
    + 4 * h33
    + 4 * h34
    + 4 * h35
    + 4 * h36
    + 4 * h37
    + 4 * h38
    + 4 * h39
    + 4 * h40
    + 4 * h41
    + 4 * h42
    + 4 * h43
    + 4 * h44
    + 4 * h45
    + 4 * h46
    + 4 * h47
    + 3 * h48
    + 3 * h49
    + 3 * h50
    + 3 * h51
    + 3 * h52
    + 3 * h53
    + 3 * h54
    + 3 * h55
    + 3 * h56
    + 3 * h57
    + 3 * h58
    + 3 * h59
    + 3 * h60
    + 3 * h61
    + 3 * h62
    + 3 * h63
    + 3 * h64
    + 3 * h65
    + 3 * h66
    + 3 * h67
    + 3 * h68
    + 3 * h69
    + 3 * h70
    + 3 * h71
    + 6 * h72
    + 6 * h73
    + 6 * h74
    + 6 * h75
    + 6 * h76
    + 6 * h77
    + 6 * h78
    + 6 * h79
    + 6 * h80
    + 6 * h81
    + 6 * h82
    + 6 * h83
    + 12 * h84
    + 12 * h85
    + 12 * h86
    + 12 * h87
    + 12 * h88
    + 12 * h89
    + 12 * h90
    + 12 * h91
    + 12 * h92
    + 12 * h93
    + 12 * h94
    + 12 * h95
    + 12 * h96
    + 12 * h97
    + 12 * h98
    + 12 * h99
    + 12 * h100
    + 12 * h101
    + 12 * h102
    + 12 * h103
    + 12 * h104
    + 12 * h105
    + 12 * h106
    + 12 * h107
    + 12 * h108
    + 12 * h109
    + 12 * h110
    + 12 * h111
    + 12 * h112
    + 12 * h113
    + 12 * h114
    + 12 * h115
    + 12 * h116
    + 12 * h117
    + 12 * h118
    + 12 * h119
    + 8 * h120
    + 8 * h121
    + 8 * h122
    + 8 * h123
    + 8 * h124
    + 8 * h125
    + 8 * h126
    + 8 * h127
    + 8 * h128
    + 8 * h129
    + 8 * h130
    + 8 * h131
    + 4 * h132
    + 4 * h133
    + 4 * h134
    + 4 * h135
    + 4 * h136
    + 4 * h137
    + 4 * h138
    + 4 * h139
    + 4 * h140
    + 4 * h141
    + 4 * h142
    + 4 * h143
    + 16 * h144
    + 16 * h145
    + 16 * h146
    + 16 * h147
    + 16 * h148
    + 16 * h149
    + 16 * h150
    + 16 * h151
    + 16 * h152
    + 16 * h153
    + 16 * h154
    + 16 * h155
    + 32 * h156
    + 32 * h157
    + 32 * h158
    + 32 * h159
    + 32 * h160
    + 32 * h161
    + 32 * h162
    + 32 * h163
    + 32 * h164
    + 32 * h165
    + 32 * h166
    + 32 * h167
    + 8 * h168
    + 8 * h169
    + 8 * h170
    + 8 * h171
    + 8 * h172
    + 8 * h173
    + 8 * h174
    + 8 * h175
    + 8 * h176
    + 8 * h177
    + 8 * h178
    + 8 * h179
    - 8 * h180
    - 8 * h181
    - 8 * h182
    + 8 * h183
    + 8 * h184
    + 8 * h185
    + 8 * h186
    + 8 * h187
    + 8 * h188
    + 8 * h189
    + 8 * h190
    + 8 * h191
    + 8 * h192
    + 8 * h193
    + 8 * h194
    + 8 * h195
    + 8 * h196
    + 8 * h197
    + 12 * h198
    + 12 * h199
    + 12 * h200
    + 12 * h201
    + 12 * h202
    + 12 * h203
    + 12 * h204
    + 12 * h205
    + 12 * h206
    + 12 * h207
    + 12 * h208
    + 12 * h209
    + 4 * h210
    + 4 * h211
    + 4 * h212
    + 4 * h213
    + 4 * h214
    + 4 * h215
    + 4 * h216
    + 4 * h217
    + 4 * h218
    + 4 * h219
    + 4 * h220
    + 4 * h221
    - 12 * r222
    - 12 * r223
    - 12 * r224
    - 12 * r225
    - 12 * r226
    - 12 * r227
    - 12 * r228
    - 12 * r229
    - 12 * r230
    - 12 * r231
    - 12 * r232
    - 12 * r233
    - 18 * r234
    - 18 * r235
    - 18 * r236
    - 18 * r237
    - 18 * r238
    - 18 * r239
    - 18 * r240
    - 18 * r241
    - 18 * r242
    - 18 * r243
    - 18 * r244
    - 18 * r245
    + 48 * r246
    + 48 * r247
    + 48 * r248
    + 48 * r249
    + 48 * r250
    + 48 * r251
  linarith

theorem kernel_lower (C : ℝ) (T : KernelExtension C) : (15:ℝ)/14 ≤ C := by
  let q : Fin 8 → X → X → ℝ := fun i => T.op (test i)
  have hP (i : Fin 8) := T.pseudo (test i) (test_pseudo i)
  apply rational_lower_bound q C
  · exact fun i => (hP i).2.2.1
  · exact fun i => (hP i).2.2.2
  · exact fun i => T.restrict _ (test_pseudo i)
  · exact fun i => T.bound _ (test_pseudo i) (test_bound i)
  · intro x y
    have h := congrArg T.op cut_singles
    rw [T.add _ _ (pseudo_add (pseudo_add (test_pseudo 0) (test_pseudo 1)) (test_pseudo 2)) (test_pseudo 3),
      T.add _ _ (pseudo_add (test_pseudo 0) (test_pseudo 1)) (test_pseudo 2),
      T.add _ _ (test_pseudo 0) (test_pseudo 1),
      T.smul 2 _ (by norm_num) (test_pseudo 7)] at h
    exact congrFun (congrFun h x) y
  · intro x y
    have h := congrArg T.op cut_doubles
    rw [T.add _ _ (pseudo_add (test_pseudo 4) (test_pseudo 5)) (test_pseudo 6),
      T.add _ _ (test_pseudo 4) (test_pseudo 5),
      T.smul 2 _ (by norm_num) (test_pseudo 7)] at h
    exact congrFun (congrFun h x) y

/-- The scalar extension has norm at most one, but all cone-linear
pseudometric extensions have norm at least 15/14. -/
theorem P1010_counterexample :
    (∃ E : (A → ℝ) → X → ℝ,
      (∀ f a, E f (embed a)=f a) ∧
      (∀ f g, E (f+g)=E f+E g) ∧
      (∀ (c : ℝ) f, E (c • f)=c • E f) ∧
      (∀ f L, 0≤L → (∀ a b : A, |f a-f b|≤L*dist4 a b) →
        ∀ x y : X, |E f x-E f y|≤L*dist10 x y)) ∧
    (∀ C : ℝ, KernelExtension C → (15:ℝ)/14≤C) := by
  exact ⟨⟨scalarE,scalar_restrict,scalar_add,scalar_smul,scalar_bound⟩,kernel_lower⟩

#print axioms simplexMetric
#print axioms embed_dist
#print axioms scalar_bound
#print axioms rational_lower_bound
#print axioms kernel_lower
#print axioms P1010_counterexample
end P1010Simplex


namespace P1010Simplex
section ExactUpper

def termPair (i : Fin 6) : A × A :=
  match i.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)

def numeratorRow (a b : ℕ) : Fin 6 → ℕ :=
  match a,b with
  | 0, 1 => ![28,0,0,0,0,0]
  | 0, 2 => ![0,28,0,0,0,0]
  | 0, 3 => ![0,0,28,0,0,0]
  | 0, 4 => ![13,1,1,0,0,0]
  | 0, 5 => ![1,13,1,0,0,0]
  | 0, 6 => ![1,1,13,0,0,0]
  | 0, 7 => ![13,13,1,0,0,0]
  | 0, 8 => ![13,1,13,0,0,0]
  | 0, 9 => ![1,13,13,0,0,0]
  | 1, 2 => ![0,0,0,28,0,0]
  | 1, 3 => ![0,0,0,0,28,0]
  | 1, 4 => ![13,0,0,1,1,0]
  | 1, 5 => ![13,0,0,13,1,0]
  | 1, 6 => ![13,0,0,1,13,0]
  | 1, 7 => ![1,0,0,13,1,0]
  | 1, 8 => ![1,0,0,1,13,0]
  | 1, 9 => ![1,0,0,13,13,0]
  | 2, 3 => ![0,0,0,0,0,28]
  | 2, 4 => ![0,13,0,13,0,1]
  | 2, 5 => ![0,13,0,1,0,1]
  | 2, 6 => ![0,13,0,1,0,13]
  | 2, 7 => ![0,1,0,13,0,1]
  | 2, 8 => ![0,1,0,13,0,13]
  | 2, 9 => ![0,1,0,1,0,13]
  | 3, 4 => ![0,0,13,0,13,1]
  | 3, 5 => ![0,0,13,0,1,13]
  | 3, 6 => ![0,0,13,0,1,1]
  | 3, 7 => ![0,0,1,0,13,13]
  | 3, 8 => ![0,0,1,0,13,1]
  | 3, 9 => ![0,0,1,0,1,13]
  | 4, 5 => ![3,3,0,9,0,0]
  | 4, 6 => ![3,0,3,0,9,0]
  | 4, 7 => ![3,9,0,3,0,0]
  | 4, 8 => ![3,0,9,0,3,0]
  | 4, 9 => ![0,6,6,6,6,0]
  | 5, 6 => ![0,3,3,0,0,9]
  | 5, 7 => ![9,3,0,3,0,0]
  | 5, 8 => ![6,0,6,6,0,6]
  | 5, 9 => ![0,3,9,0,0,3]
  | 6, 7 => ![6,6,0,0,6,6]
  | 6, 8 => ![9,0,3,0,3,0]
  | 6, 9 => ![0,9,3,0,0,3]
  | 7, 8 => ![0,0,0,3,3,9]
  | 7, 9 => ![0,0,0,3,9,3]
  | 8, 9 => ![0,0,0,9,3,3]
  | _,_ => 0

def coef (x y : X) (i : Fin 6) : ℕ :=
  numeratorRow (min x.val y.val) (max x.val y.val) i

def dist2 (x y : X) : ℕ :=
  if x.val=y.val then 0 else
  if (ends x).1.val=(ends y).1.val ∨ (ends x).1.val=(ends y).2.val ∨
     (ends x).2.val=(ends y).1.val ∨ (ends x).2.val=(ends y).2.val then 1 else 2

theorem dist2_spec (x y : X) : (dist2 x y : ℝ) = 2*dist10 x y := by
  fin_cases x <;> fin_cases y <;>
    norm_num [dist2,dist10,share,ends,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

def cutIndex (i : Fin 7) : Fin 8 := ⟨i.val,by omega⟩
def cutBit (i : Fin 7) (a : A) : Bool :=
  if i.val<4 then decide (a.val=i.val) else decide (a.val=0 ∨ a.val=i.val-3)
def cutNat (i : Fin 7) (a b : A) : ℕ := if cutBit i a = cutBit i b then 0 else 1

theorem cutNat_spec (i : Fin 7) (a b : A) :
    (cutNat i a b : ℝ) = test (cutIndex i) a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [cutNat,cutBit,cutIndex,test,bit,dist4,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

def qNat (i : Fin 7) (x y : X) : ℕ :=
  ∑ k : Fin 6, coef x y k * cutNat i (termPair k).1 (termPair k).2

theorem nat_triangles : ∀ (i : Fin 7) (x y z : X),
    qNat i x z ≤ qNat i x y + qNat i y z := by
  decide

theorem nat_symmetry : ∀ (i : Fin 7) (x y : X), qNat i x y=qNat i y x := by
  decide

theorem nat_diagonal : ∀ (i : Fin 7) (x : X), qNat i x x=0 := by
  decide

theorem nat_restrict : ∀ (i : Fin 7) (a b : A),
    qNat i (embed a) (embed b)=28*cutNat i a b := by
  decide

theorem nat_norm : ∀ x y : X, (∑ k : Fin 6, coef x y k) ≤ 15*dist2 x y := by
  decide

noncomputable def U (p : A → A → ℝ) (x y : X) : ℝ :=
  (∑ k : Fin 6, (coef x y k : ℝ)*p (termPair k).1 (termPair k).2)/28

theorem U_add (p q : A → A → ℝ) : U (p+q)=U p+U q := by
  funext x y
  simp only [U,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem U_smul (c : ℝ) (p : A → A → ℝ) : U (c • p)=c • U p := by
  funext x y
  simp only [U,Pi.smul_apply,smul_eq_mul]
  simp_rw [show ∀ a b : ℝ, a*(c*b)=c*(a*b) by intros; ring,← Finset.mul_sum]
  ring

theorem U_cut (i : Fin 7) (x y : X) :
    U (test (cutIndex i)) x y = (qNat i x y : ℝ)/28 := by
  simp only [U,qNat,Nat.cast_sum,Nat.cast_mul,cutNat_spec]

theorem U_cut_pseudo (i : Fin 7) : Pseudo (U (test (cutIndex i))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rw [U_cut]
    positivity
  · intro x
    rw [U_cut,nat_diagonal]
    norm_num
  · intro x y
    rw [U_cut,U_cut,nat_symmetry i x y]
  · intro x y z
    rw [U_cut,U_cut,U_cut]
    have h : (qNat i x z : ℝ) ≤ (qNat i x y : ℝ)+(qNat i y z : ℝ) := by
      exact_mod_cast nat_triangles i x y z
    linarith

theorem U_cut_restrict (i : Fin 7) (a b : A) :
    U (test (cutIndex i)) (embed a) (embed b)=test (cutIndex i) a b := by
  rw [U_cut,nat_restrict]
  push_cast
  rw [cutNat_spec]
  ring

noncomputable def maxPairSum (p : A → A → ℝ) : ℝ :=
  max (p 0 1+p 2 3) (max (p 0 2+p 1 3) (p 0 3+p 1 2))

noncomputable def weight (p : A → A → ℝ) (i : Fin 7) : ℝ :=
  let M := maxPairSum p
  match i.val with
  | 0 => (p 0 1+p 0 2+p 0 3-M)/2
  | 1 => (p 0 1+p 1 2+p 1 3-M)/2
  | 2 => (p 0 2+p 1 2+p 2 3-M)/2
  | 3 => (p 0 3+p 1 3+p 2 3-M)/2
  | 4 => (M-(p 0 1+p 2 3))/2
  | 5 => (M-(p 0 2+p 1 3))/2
  | _ => (M-(p 0 3+p 1 2))/2

theorem weight_nonneg (p : A → A → ℝ) (hp : Pseudo p) (i : Fin 7) :
    0 ≤ weight p i := by
  obtain ⟨_,_,hs,ht⟩ := hp
  have h0 : maxPairSum p ≤ p 0 1+p 0 2+p 0 3 := by
    unfold maxPairSum
    apply max_le
    · linarith [ht 2 0 3,hs 2 0]
    · apply max_le
      · linarith [ht 1 0 3,hs 1 0]
      · linarith [ht 1 0 2,hs 1 0]
  have h1 : maxPairSum p ≤ p 0 1+p 1 2+p 1 3 := by
    unfold maxPairSum
    apply max_le
    · linarith [ht 2 1 3,hs 2 1]
    · apply max_le
      · linarith [ht 0 1 2]
      · linarith [ht 0 1 3]
  have h2 : maxPairSum p ≤ p 0 2+p 1 2+p 2 3 := by
    unfold maxPairSum
    apply max_le
    · linarith [ht 0 2 1,hs 2 1]
    · apply max_le
      · linarith [ht 1 2 3]
      · linarith [ht 0 2 3]
  have h3 : maxPairSum p ≤ p 0 3+p 1 3+p 2 3 := by
    unfold maxPairSum
    apply max_le
    · linarith [ht 0 3 1,hs 3 1]
    · apply max_le
      · linarith [ht 0 3 2,hs 3 2]
      · linarith [ht 1 3 2,hs 3 2]
  have h4 : p 0 1+p 2 3 ≤ maxPairSum p := le_max_left _ _
  have h5 : p 0 2+p 1 3 ≤ maxPairSum p := (le_max_left _ _).trans (le_max_right _ _)
  have h6 : p 0 3+p 1 2 ≤ maxPairSum p := (le_max_right _ _).trans (le_max_right _ _)
  fin_cases i <;> norm_num [weight] <;> linarith

set_option linter.unusedTactic false in
/-- Every four-point pseudometric is a nonnegative combination of the
seven cut metrics; this explicit coefficient formula avoids polyhedral
assumptions or floating-point calculations. -/
theorem cut_decomposition (p : A → A → ℝ) (hp : Pseudo p) :
    p = ∑ i : Fin 7, weight p i • test (cutIndex i) := by
  obtain ⟨_,hz,hs,_⟩ := hp
  have sum7 (g : Fin 7 → ℝ) : (∑ i, g i) =
      g 0+g 1+g 2+g 3+g 4+g 5+g 6 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero,add_zero]
    change g 0+(g 1+(g 2+(g 3+(g 4+(g 5+g 6))))) = _
    ring
  funext a b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum7]
  fin_cases a <;> fin_cases b <;>
    norm_num [weight,cutIndex,test,bit,dist4,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  all_goals first
    | exact hz _
    | (try rw [hs 1 0]); (try rw [hs 2 0]); (try rw [hs 3 0]);
      (try rw [hs 2 1]); (try rw [hs 3 1]); (try rw [hs 3 2]); ring <;> first | rfl | exact hs _ _

theorem U_sum (s : Finset (Fin 7)) (p : Fin 7 → A → A → ℝ) :
    U (∑ i ∈ s, p i)=∑ i ∈ s, U (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x y
    simp [U,Pi.zero_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,U_add,ih]

theorem U_decomposed (p : A → A → ℝ) (hp : Pseudo p) :
    U p = ∑ i : Fin 7, weight p i • U (test (cutIndex i)) := by
  calc
    U p = U (∑ i : Fin 7, weight p i • test (cutIndex i)) :=
      congrArg U (cut_decomposition p hp)
    _ = ∑ i : Fin 7, U (weight p i • test (cutIndex i)) := U_sum _ _
    _ = _ := by simp only [U_smul]

theorem U_pseudo (p : A → A → ℝ) (hp : Pseudo p) : Pseudo (U p) := by
  have he := U_decomposed p hp
  have hP (i : Fin 7) := U_cut_pseudo i
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (weight_nonneg p hp i) ((hP i).1 x y))
  · intro x
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero (fun i _ => by rw [(hP i).2.1 x,mul_zero])
  · intro x y
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [(hP i).2.2.1 x y])
  · intro x y z
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,← mul_add]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left ((hP i).2.2.2 x y z) (weight_nonneg p hp i))

theorem U_restrict (p : A → A → ℝ) (hp : Pseudo p) (a b : A) :
    U p (embed a) (embed b)=p a b := by
  have hd := congrFun (congrFun (cut_decomposition p hp) a) b
  rw [U_decomposed p hp]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,U_cut_restrict] at hd ⊢
  exact hd.symm

theorem U_bound (p : A → A → ℝ)
    (h : ∀ a b : A, p a b ≤ dist4 a b) (x y : X) :
    U p x y ≤ (15/14:ℝ)*dist10 x y := by
  have hd (a b : A) : dist4 a b ≤ 1 := by
    by_cases he : a=b <;> simp [dist4,he]
  have hsum : (∑ k : Fin 6, (coef x y k : ℝ)*p (termPair k).1 (termPair k).2) ≤
      ∑ k : Fin 6, (coef x y k : ℝ) := by
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ (coef x y k : ℝ)*1 :=
        mul_le_mul_of_nonneg_left ((h _ _).trans (hd _ _)) (by positivity)
      _ = _ := mul_one _
  have hn : (∑ k : Fin 6, (coef x y k : ℝ)) ≤ 15*(dist2 x y : ℝ) := by
    exact_mod_cast nat_norm x y
  rw [dist2_spec] at hn
  unfold U
  linarith

noncomputable def exactUpper : KernelExtension (15/14:ℝ) where
  op := U
  pseudo := U_pseudo
  add := fun p q _ _ => U_add p q
  smul := fun c p _ _ => U_smul c p
  restrict := U_restrict
  bound := fun p _ h => U_bound p h

theorem exact_kernel_constant :
    Nonempty (KernelExtension (15/14:ℝ)) ∧ ∀ C, KernelExtension C → (15/14:ℝ)≤C :=
  ⟨⟨exactUpper⟩,kernel_lower⟩

end ExactUpper
#print axioms cut_decomposition
#print axioms nat_triangles
#print axioms exactUpper
#print axioms exact_kernel_constant
end P1010Simplex
