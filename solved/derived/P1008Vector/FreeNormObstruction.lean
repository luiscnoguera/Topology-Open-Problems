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
section StrictCone
def Strict (p : A → A → ℝ) : Prop :=
  Pseudo p ∧ ∀ a b, a ≠ b → 0 < p a b

def d0 : A → A → ℝ := test 7

theorem d0_spec (a b : A) : d0 a b = dist4 a b := by simp [d0,test]

theorem d0_strict : Strict d0 := by
  refine ⟨test_pseudo 7,?_⟩
  intro a b h
  simp [d0_spec,dist4,h]

theorem pseudo_scale {p : A → A → ℝ} (hp : Pseudo p) (t : ℝ) (ht : 0 ≤ t) :
    Pseudo (t • p) := by
  obtain ⟨hn,hz,hs,hh⟩ := hp
  refine ⟨fun a b => mul_nonneg ht (hn a b),?_,?_,?_⟩
  · intro a
    simp [Pi.smul_apply,hz]
  · intro a b
    simp only [Pi.smul_apply,hs a b]
  · intro a b c
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left (hh a b c) ht

theorem strict_add {p q : A → A → ℝ} (hp : Strict p) (hq : Strict q) :
    Strict (p+q) :=
  ⟨pseudo_add hp.1 hq.1,fun a b h => add_pos (hp.2 a b h) (hq.2 a b h)⟩

theorem strict_scale {p : A → A → ℝ} (hp : Strict p) (t : ℝ) (ht : 0 < t) :
    Strict (t • p) :=
  ⟨pseudo_scale hp.1 t ht.le,fun a b h => mul_pos ht (hp.2 a b h)⟩

theorem strict_shift (p : A → A → ℝ) (hp : Pseudo p) (t : ℝ) (ht : 0 < t) :
    Strict (p+t • d0) :=
  ⟨pseudo_add hp (pseudo_scale d0_strict.1 t ht.le),
    fun a b h => add_pos_of_nonneg_of_pos (hp.1 a b) (mul_pos ht (d0_strict.2 a b h))⟩

structure StrictKernel where
  op : (A → A → ℝ) → X → X → ℝ
  pseudo : ∀ p, Strict p → Pseudo (op p)
  add : ∀ p q, Strict p → Strict q → op (p+q)=op p+op q
  smul : ∀ (t : ℝ) p, 0<t → Strict p → op (t • p)=t • op p
  restrict : ∀ p, Strict p → ∀ a b, op p (embed a) (embed b)=p a b
  bound : ∀ p L, Strict p → 0≤L → (∀ a b, p a b≤L*dist4 a b) →
    ∀ x y, op p x y≤L*dist10 x y

def lift (T : StrictKernel) (p : A → A → ℝ) : X → X → ℝ :=
  T.op (p+d0)-T.op d0

theorem plus_strict (p : A → A → ℝ) (hp : Pseudo p) : Strict (p+d0) := by
  simpa using strict_shift p hp 1 zero_lt_one

theorem shift_lift (T : StrictKernel) (p : A → A → ℝ) (hp : Pseudo p)
    (t : ℝ) (ht : 0<t) :
    T.op (p+t • d0)=lift T p+t • T.op d0 := by
  have he : (p+d0)+t • d0=(p+t • d0)+d0 := by abel
  have h := congrArg T.op he
  rw [T.add _ _ (plus_strict p hp) (strict_scale d0_strict t ht),
    T.add _ _ (strict_shift p hp t ht) d0_strict,
    T.smul t d0 ht d0_strict] at h
  funext x y
  have hh := congrFun (congrFun h x) y
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  simp only [lift,Pi.sub_apply]
  linarith

theorem lift_add (T : StrictKernel) (p q : A → A → ℝ)
    (hp : Pseudo p) (hq : Pseudo q) : lift T (p+q)=lift T p+lift T q := by
  have he : (p+d0)+(q+d0)=(p+q+d0)+d0 := by abel
  have h := congrArg T.op he
  rw [T.add _ _ (plus_strict p hp) (plus_strict q hq),
    T.add _ _ (plus_strict (p+q) (pseudo_add hp hq)) d0_strict] at h
  funext x y
  have hh := congrFun (congrFun h x) y
  simp only [Pi.add_apply] at hh
  simp only [lift,Pi.sub_apply,Pi.add_apply]
  linarith

theorem lift_smul (T : StrictKernel) (t : ℝ) (p : A → A → ℝ)
    (ht : 0≤t) (hp : Pseudo p) : lift T (t • p)=t • lift T p := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    simp [lift]
  · have h := shift_lift T (t • p) (pseudo_scale hp t ht.le) t ht
    rw [← smul_add,T.smul t (p+d0) ht (plus_strict p hp)] at h
    funext x y
    have hh := congrFun (congrFun h x) y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
    simp only [lift,Pi.sub_apply] at hh ⊢
    nlinarith

theorem nonneg_of_shift (a b : ℝ) (h : ∀ t : ℝ, 0<t → 0≤a+t*b) : 0≤a := by
  by_contra! hn
  let t := -a/(2*(|b|+1))
  have hden : 0 < 2*(|b|+1) := by positivity
  have ht : 0<t := by
    dsimp [t]
    exact div_pos (neg_pos.mpr hn) hden
  have he : t*(2*(|b|+1)) = -a := by
    dsimp [t]
    field_simp [ne_of_gt hden]
  have hmul := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hh := h t ht
  nlinarith

theorem lift_pseudo (T : StrictKernel) (p : A → A → ℝ) (hp : Pseudo p) :
    Pseudo (lift T p) := by
  have hP := T.pseudo _ (plus_strict p hp)
  have hd := T.pseudo d0 d0_strict
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    apply nonneg_of_shift _ (T.op d0 x y)
    intro t ht
    have hh := (T.pseudo _ (strict_shift p hp t ht)).1 x y
    rw [shift_lift T p hp t ht] at hh
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh
  · intro x
    simp [lift,hP.2.1,hd.2.1]
  · intro x y
    simp only [lift,Pi.sub_apply,hP.2.2.1 x y,hd.2.2.1 x y]
  · intro x y z
    have hnon : 0 ≤ lift T p x y+lift T p y z-lift T p x z := by
      apply nonneg_of_shift _ (T.op d0 x y+T.op d0 y z-T.op d0 x z)
      intro t ht
      have hh := (T.pseudo _ (strict_shift p hp t ht)).2.2.2 x y z
      rw [shift_lift T p hp t ht] at hh
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
      linarith
    linarith

theorem lift_bound (T : StrictKernel) (p : A → A → ℝ) (hp : Pseudo p)
    (h : ∀ a b, p a b≤dist4 a b) (x y : X) :
    lift T p x y ≤ dist10 x y := by
  have hn : 0 ≤ dist10 x y-lift T p x y := by
    apply nonneg_of_shift _ (dist10 x y-T.op d0 x y)
    intro t ht
    have hb : ∀ a b, (p+t • d0) a b≤(1+t)*dist4 a b := by
      intro a b
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d0_spec]
      linarith [h a b]
    have hh := T.bound _ (1+t) (strict_shift p hp t ht) (by positivity) hb x y
    rw [shift_lift T p hp t ht] at hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    linarith
  linarith

def liftKernel (T : StrictKernel) : KernelExtension 1 where
  op := lift T
  pseudo := lift_pseudo T
  add := lift_add T
  smul := lift_smul T
  restrict := by
    intro p hp a b
    simp only [lift,Pi.sub_apply,T.restrict _ (plus_strict p hp),
      T.restrict d0 d0_strict,Pi.add_apply]
    ring
  bound := by
    intro p hp h x y
    simpa using lift_bound T p hp h x y

theorem no_strict_kernel : IsEmpty StrictKernel :=
  ⟨fun T => by have h := kernel_lower 1 (liftKernel T); norm_num at h⟩

end StrictCone

section FreeNorm
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def NormLike (N : V → ℝ) : Prop :=
  (∀ z, 0≤N z) ∧ N 0=0 ∧
  (∀ (c : ℝ) z, N (c • z)=|c| * N z) ∧
  (∀ x y, N (x+y)≤N x+N y)

noncomputable def bary (v : A → V) (x : X) : V :=
  (1/2:ℝ) • (v (ends x).1+v (ends x).2)

theorem bary_embed (v : A → V) (a : A) : bary v (embed a)=v a := by
  have he : ends (embed a)=(a,a) := by fin_cases a <;> rfl
  unfold bary
  rw [he]
  module

theorem norm_pseudo (N : V → ℝ) (h : NormLike N) (v : A → V) :
    Pseudo (fun x y : X => N (bary v x-bary v y)) := by
  obtain ⟨hn,hz,hs,ht⟩ := h
  refine ⟨fun _ _ => hn _,fun x => by dsimp; rw [sub_self,hz],?_,?_⟩
  · intro x y
    dsimp
    have he : bary v x-bary v y=(-1:ℝ) • (bary v y-bary v x) := by module
    rw [he,hs]
    norm_num
  · intro x y z
    dsimp
    rw [show bary v x-bary v z=(bary v x-bary v y)+(bary v y-bary v z) by abel]
    exact ht _ _

theorem norm_bound (N : V → ℝ) (h : NormLike N) (v : A → V) (L : ℝ)
    (hL : 0≤L) (hb : ∀ a b, N (v a-v b)≤L*dist4 a b) (x y : X) :
    N (bary v x-bary v y)≤L*dist10 x y := by
  classical
  obtain ⟨hn,hz,hs,ht⟩ := h
  have hu (a b : A) : N (v a-v b)≤L := by
    apply (hb a b).trans
    have hd : dist4 a b≤1 := by by_cases h : a=b <;> simp [dist4,h]
    simpa using mul_le_mul_of_nonneg_left hd hL
  have hhalf (a b : A) : N ((1/2:ℝ) • (v a-v b))≤L*(1/2) := by
    rw [hs]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [hu a b]
  by_cases he : x=y
  · subst y
    rw [sub_self,hz,(dist10_zero x x).mpr rfl,mul_zero]
  · by_cases hh : share x y
    · have hdist : dist10 x y=1/2 := by simp [dist10,he,hh]
      rw [hdist]
      rcases hh with h1 | h2 | h3 | h4
      · rw [show bary v x-bary v y=(1/2:ℝ) • (v (ends x).2-v (ends y).2) by
          unfold bary; rw [h1]; module]
        exact hhalf _ _
      · rw [show bary v x-bary v y=(1/2:ℝ) • (v (ends x).2-v (ends y).1) by
          unfold bary; rw [h2]; module]
        exact hhalf _ _
      · rw [show bary v x-bary v y=(1/2:ℝ) • (v (ends x).1-v (ends y).2) by
          unfold bary; rw [h3]; module]
        exact hhalf _ _
      · rw [show bary v x-bary v y=(1/2:ℝ) • (v (ends x).1-v (ends y).1) by
          unfold bary; rw [h4]; module]
        exact hhalf _ _
    · have hdist : dist10 x y=1 := by simp [dist10,he,hh]
      rw [hdist,show bary v x-bary v y=(1/2:ℝ) •
          ((v (ends x).1-v (ends y).1)+(v (ends x).2-v (ends y).2)) by
            unfold bary; module,hs,mul_one]
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [ht (v (ends x).1-v (ends y).1) (v (ends x).2-v (ends y).2),
        hu (ends x).1 (ends y).1,hu (ends x).2 (ends y).2]

/-- Even seminorms are impossible under additive and positively homogeneous
simultaneous extension of all genuine metrics on four generators.
No continuity of the assignment is assumed. -/
theorem no_linear_norm_extension (v : A → V)
    (N : (A → A → ℝ) → V → ℝ)
    (hn : ∀ p, Strict p → NormLike (N p))
    (ha : ∀ p q, Strict p → Strict q → N (p+q)=N p+N q)
    (hs : ∀ (t : ℝ) p, 0<t → Strict p → N (t • p)=t • N p)
    (hr : ∀ p, Strict p → ∀ a b, N p (v a-v b)=p a b) : False := by
  let T : StrictKernel := {
    op := fun p x y => N p (bary v x-bary v y)
    pseudo := fun p hp => norm_pseudo (N p) (hn p hp) v
    add := by
      intro p q hp hq
      rw [ha p q hp hq]
      rfl
    smul := by
      intro t p ht hp
      rw [hs t p ht hp]
      rfl
    restrict := by
      intro p hp a b
      rw [bary_embed,bary_embed]
      exact hr p hp a b
    bound := by
      intro p L hp hL hb
      apply norm_bound (N p) (hn p hp) v L hL
      intro a b
      rw [hr p hp]
      exact hb a b
  }
  exact (no_strict_kernel.false T)

end FreeNorm
#print axioms liftKernel
#print axioms no_strict_kernel
#print axioms no_linear_norm_extension
end P1010Simplex
