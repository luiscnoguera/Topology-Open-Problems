import Mathlib

namespace TangentCompression
open Set
abbrev Point := ℝ × ℝ

noncomputable def score (x : ℝ) (p : Point) : ℝ :=
  ((p.1 - x)^2 + p.2^2) / (2*p.2)

def Near (p q : Point) : Prop :=
  0 < p.2 ∧ 0 < q.2 ∧ p.2 ≤ 2*q.2 ∧ q.2 ≤ 2*p.2 ∧
    |q.1-p.1| ≤ p.2 ∧ |p.1-q.1| ≤ q.2

theorem near_symm {p q : Point} (h : Near p q) : Near q p :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem score_positive (x : ℝ) (p : Point) (hp : 0 < p.2) : 0 < score x p := by
  unfold score
  positivity

theorem score_le (x : ℝ) {p q : Point} (h : Near p q) :
    score x q ≤ 16 * score x p := by
  rcases h with ⟨hp,hq,hpq,hqp,hab,_⟩
  have hdiff : (q.1-p.1)^2 ≤ p.2^2 := by
    have h1 := (abs_le.mp hab).1
    have h2 := (abs_le.mp hab).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (le_of_lt hp) (by linarith : 0 ≤ p.2+(q.1-p.1)))]
  have hheight : q.2^2 ≤ 4*p.2^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqp) (by positivity : 0 ≤ 2*p.2+q.2)]
  have hnum : (q.1-x)^2+q.2^2 ≤ 8*((p.1-x)^2+p.2^2) := by
    nlinarith [sq_nonneg ((p.1-x)-(q.1-p.1)),sq_nonneg (p.1-x),sq_nonneg p.2]
  have hnon : 0 ≤ (p.1-x)^2+p.2^2 := by positivity
  unfold score
  calc
    ((q.1-x)^2+q.2^2)/(2*q.2) ≤
        (8*((p.1-x)^2+p.2^2))/(2*q.2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (8*((p.1-x)^2+p.2^2))/p.2 :=
      div_le_div_of_nonneg_left (by positivity) hp hpq
    _ = 16*(((p.1-x)^2+p.2^2)/(2*p.2)) := by ring

def Safe (X : Set ℝ) (E : Set Point) : Prop :=
  ∀ x ∈ X, ∃ s : ℝ, 0 < s ∧ ∀ p ∈ E, s ≤ score x p

def Hit (X : Set ℝ) (r : ℝ → ℝ) (E : Set Point) : Prop :=
  ∀ x ∈ X, ∃ p ∈ E, score x p < r x

def Box (m : ℝ) : Set Point :=
  {p | |p.1| ≤ m ∧ 1/m ≤ p.2 ∧ p.2 ≤ m}

def BoxFinite (E : Set Point) : Prop :=
  ∀ m : ℝ, 1 ≤ m → (E ∩ Box m).Finite

/-- Both the forbidden boundary disks and the hitting radii survive a
relative displacement, simultaneously for every boundary point. -/
theorem transfer_safe_hit (X : Set ℝ) (r : ℝ → ℝ) (E : Set Point)
    (f : Point → Point) (hn : ∀ p ∈ E, Near p (f p))
    (hs : Safe X E) (hh : Hit X (fun x => r x / 16) E) :
    Safe X (f '' E) ∧ Hit X r (f '' E) := by
  constructor
  · intro x hx
    obtain ⟨s,hs,hall⟩ := hs x hx
    refine ⟨s/16,by positivity,?_⟩
    rintro q ⟨p,hp,rfl⟩
    have h := score_le x (near_symm (hn p hp))
    linarith [hall p hp]
  · intro x hx
    obtain ⟨p,hp,hpr⟩ := hh x hx
    exact ⟨f p,⟨p,hp,rfl⟩,by linarith [score_le x (hn p hp)]⟩

theorem transfer_box_finite (E : Set Point) (f : Point → Point)
    (hn : ∀ p ∈ E, Near p (f p)) (hf : BoxFinite E) :
    BoxFinite (f '' E) := by
  intro m hm
  have hmpos : 0 < m := by linarith
  apply (hf (3*m) (by linarith)).image f |>.subset
  rintro q ⟨⟨p,hp,rfl⟩,hq⟩
  rcases hn p hp with ⟨hpv,hqv,hpq,hqp,hab,_⟩
  rcases hq with ⟨hqx,hql,hqu⟩
  refine ⟨p,⟨hp,?_⟩,rfl⟩
  have hpu : p.2 ≤ 2*m := by linarith
  have hpl : 1/(3*m) ≤ p.2 := by
    have h : 1/(3*m) ≤ (1/m)/2 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hpx : |p.1| ≤ 3*m := by
    have hh : |p.1| ≤ |(f p).1|+|p.1-(f p).1| := by
      calc
        |p.1| = |(f p).1+(p.1-(f p).1)| := by rw [add_sub_cancel_left]
        _ ≤ _ := abs_add_le _ _
    have hsym : |p.1-(f p).1| = |(f p).1-p.1| := abs_sub_comm _ _
    rw [hsym] at hh
    linarith
  exact ⟨hpx,hpl,by linarith⟩

/-- Eliminate the set of selected lattice points: keep every point outside
the chosen forbidden disks. Local finiteness is inherited from the lattice. -/
theorem lattice_threshold_iff (X : Set ℝ) (L : Set Point) (r : ℝ → ℝ)
    (hL : BoxFinite L) :
    (∃ E ⊆ L, Safe X E ∧ Hit X r E ∧ BoxFinite E) ↔
      ∃ s : ℝ → ℝ, (∀ x ∈ X, 0 < s x) ∧
        ∀ x ∈ X, ∃ p ∈ L, score x p < r x ∧ ∀ y ∈ X, s y ≤ score y p := by
  classical
  constructor
  · rintro ⟨E,hEL,hs,hh,_⟩
    have hchoose : ∀ x : ℝ, ∃ s : ℝ, x ∈ X →
        0 < s ∧ ∀ p ∈ E, s ≤ score x p := by
      intro x
      by_cases hx : x ∈ X
      · obtain ⟨s,hs,hp⟩ := hs x hx
        exact ⟨s,fun _ => ⟨hs,hp⟩⟩
      · exact ⟨1,fun h => False.elim (hx h)⟩
    choose s hs using hchoose
    refine ⟨s,fun x hx => (hs x hx).1,?_⟩
    intro x hx
    obtain ⟨p,hp,hpr⟩ := hh x hx
    exact ⟨p,hEL hp,hpr,fun y hy => (hs y hy).2 p hp⟩
  · rintro ⟨s,hs,hh⟩
    let E := {p ∈ L | ∀ y ∈ X, s y ≤ score y p}
    refine ⟨E,fun _ hp => hp.1,?_,?_,?_⟩
    · intro x hx
      exact ⟨s x,hs x hx,fun p hp => hp.2 x hx⟩
    · intro x hx
      obtain ⟨p,hp,hpr,hall⟩ := hh x hx
      exact ⟨p,⟨hp,hall⟩,hpr⟩
    · intro m hm
      exact (hL m hm).subset (fun _ hp => ⟨hp.1.1,hp.2⟩)

#print axioms score_le
#print axioms transfer_safe_hit
#print axioms transfer_box_finite
#print axioms lattice_threshold_iff
end TangentCompression
