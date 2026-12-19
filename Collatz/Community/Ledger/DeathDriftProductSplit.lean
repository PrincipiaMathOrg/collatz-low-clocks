import Mathlib

/-!
# Death/drift product split and the `dn` pair bound

Abstract finite formalization for the windowed defect estimator
(thinking-g, part `lean-32797baeac66`).

For a mass `m t ≥ 0` (nonincreasing in the intended application) and a
conditional `c t`, put `a t = m t * c t`.  Each step splits exactly into a
*death* term `(m (t+1) - m t) * c (t+1)` and a *drift* term
`m t * (c (t+1) - c t)`.  The downward variation
`dn = ∑ max (-(a (t+1) - a t)) 0` is bounded by the sum of the absolute
negative parts of the two mechanisms.  The reverse comparison
`dn ≥ |death-|` is false in general (positive drift can cancel death);
a concrete counterexample is included.  Under monotone hypotheses the
drift negative part vanishes, and if the drift term itself vanishes at
every step then `dn = |death-|` exactly.

No persistence, census, or Collatz-specific input is used: every
hypothesis is explicit.
-/

namespace DeathDriftProductSplit

open Finset

/-- The product observable `a t = m t * c t`. -/
def a (m c : ℕ → ℝ) (t : ℕ) : ℝ := m t * c t

/-- Death term of step `t`: mass change at the new conditional. -/
def death (m c : ℕ → ℝ) (t : ℕ) : ℝ := (m (t + 1) - m t) * c (t + 1)

/-- Drift term of step `t`: conditional change at the old mass. -/
def drift (m c : ℕ → ℝ) (t : ℕ) : ℝ := m t * (c (t + 1) - c t)

/-- Downward variation of `a` over `n` steps. -/
def dn (m c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, max (-(a m c (t + 1) - a m c t)) 0

/-- Negative part of the death mechanism over `n` steps (`≤ 0`). -/
def deathNeg (m c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, min (death m c t) 0

/-- Negative part of the drift mechanism over `n` steps (`≤ 0`). -/
def driftNeg (m c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, min (drift m c t) 0

/-- (1) Exact step split: `a (t+1) - a t = death + drift`. -/
theorem step_split (m c : ℕ → ℝ) (t : ℕ) :
    a m c (t + 1) - a m c t = death m c t + drift m c t := by
  simp only [a, death, drift]
  ring

/-- Negative part of a sum is at most the sum of negative parts. -/
theorem negPart_add_le (x y : ℝ) :
    max (-(x + y)) 0 ≤ max (-x) 0 + max (-y) 0 := by
  have h1 : -(x + y) ≤ max (-x) 0 + max (-y) 0 := by
    have hx : -x ≤ max (-x) 0 := le_max_left _ _
    have hy : -y ≤ max (-y) 0 := le_max_left _ _
    linarith
  have h2 : (0 : ℝ) ≤ max (-x) 0 + max (-y) 0 :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  exact max_le h1 h2

/-- `min x 0 = -max (-x) 0`. -/
theorem min_zero_eq (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ -x), neg_neg]
  · rw [min_eq_right h, max_eq_right (by linarith : -x ≤ 0), neg_zero]

/-- Absolute value of a sum of negative parts. -/
theorem abs_sum_min_zero (f : ℕ → ℝ) (n : ℕ) :
    |∑ t ∈ range n, min (f t) 0| = ∑ t ∈ range n, max (-(f t)) 0 := by
  have h : (∑ t ∈ range n, min (f t) 0)
      = -∑ t ∈ range n, max (-(f t)) 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => min_zero_eq (f t)
  rw [h, abs_neg]
  exact abs_of_nonneg (Finset.sum_nonneg fun t _ => le_max_right _ _)

/-- (2) The pair bound: `dn ≤ |death-| + |drift-|`. -/
theorem dn_le (m c : ℕ → ℝ) (n : ℕ) :
    dn m c n ≤ |deathNeg m c n| + |driftNeg m c n| := by
  rw [deathNeg, driftNeg, abs_sum_min_zero, abs_sum_min_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [step_split]
  exact negPart_add_le _ _

/-- `dn` is nonnegative. -/
theorem dn_nonneg (m c : ℕ → ℝ) (n : ℕ) : 0 ≤ dn m c n :=
  Finset.sum_nonneg fun t _ => le_max_right _ _

/-- The negative parts are nonpositive. -/
theorem deathNeg_nonpos (m c : ℕ → ℝ) (n : ℕ) : deathNeg m c n ≤ 0 :=
  Finset.sum_nonpos fun t _ => min_le_right _ _

theorem driftNeg_nonpos (m c : ℕ → ℝ) (n : ℕ) : driftNeg m c n ≤ 0 :=
  Finset.sum_nonpos fun t _ => min_le_right _ _

/-- (2′) `dn ≥ |death-|` is **false** in general, even with `m`
nonincreasing, `c` nondecreasing, and both nonnegative: positive drift
cancels most of the death term.  Here `dn = 1` but `|death-| = 10`. -/
theorem dn_not_ge_abs_deathNeg :
    ∃ m c : ℕ → ℝ,
      (∀ t, 0 ≤ m t) ∧ (∀ t, m (t + 1) ≤ m t) ∧
      (∀ t, 0 ≤ c t) ∧ (∀ t, c t ≤ c (t + 1)) ∧
      dn m c 1 < |deathNeg m c 1| := by
  refine ⟨fun t => if t = 0 then 10 else 90 / 19,
    fun t => if t = 0 then 1 else 19 / 10, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; by_cases h : t = 0 <;> simp [h] <;> norm_num
  · intro t
    by_cases h : t = 0
    · subst h; norm_num
    · have h1 : t + 1 ≠ 0 := by omega
      simp [h, h1]
  · intro t; by_cases h : t = 0 <;> simp [h] <;> norm_num
  · intro t
    by_cases h : t = 0
    · subst h; norm_num
    · have h1 : t + 1 ≠ 0 := by omega
      simp [h, h1]
  · norm_num [dn, deathNeg, a, death]

/-- (3a) If `m ≥ 0` and `c` is nondecreasing step by step, every drift
term is nonnegative, so `drift- = 0`. -/
theorem driftNeg_eq_zero (m c : ℕ → ℝ) (n : ℕ)
    (hm : ∀ t, 0 ≤ m t) (hc : ∀ t, c t ≤ c (t + 1)) :
    driftNeg m c n = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have h : 0 ≤ drift m c t :=
    mul_nonneg (hm t) (by linarith [hc t])
  exact min_eq_right h

/-- (3b) Under the monotone hypotheses (`m ≥ 0` nonincreasing,
`c` nondecreasing, `c (t+1) ≥ 0`), death alone bounds `dn`:
`dn ≤ |death-|`.  Positive drift can only shrink the downward step. -/
theorem dn_le_abs_deathNeg (m c : ℕ → ℝ) (n : ℕ)
    (hm : ∀ t, 0 ≤ m t) (hmd : ∀ t, m (t + 1) ≤ m t)
    (hc : ∀ t, c t ≤ c (t + 1)) (hc0 : ∀ t, 0 ≤ c (t + 1)) :
    dn m c n ≤ |deathNeg m c n| := by
  have h := dn_le m c n
  rw [driftNeg_eq_zero m c n hm hc] at h
  simpa using h

/-- (3c) If `a` steps down only via death — the drift term vanishes at
every step — and the death term is nonpositive at every step (e.g.
`m` nonincreasing and `c (t+1) ≥ 0`), then `dn = |death-|` exactly and
`drift- = 0`. -/
theorem dn_eq_abs_deathNeg (m c : ℕ → ℝ) (n : ℕ)
    (hdrift : ∀ t, drift m c t = 0)
    (hdeath : ∀ t, death m c t ≤ 0) :
    dn m c n = |deathNeg m c n| ∧ driftNeg m c n = 0 := by
  constructor
  · rw [deathNeg, abs_sum_min_zero]
    apply Finset.sum_congr rfl
    intro t _
    rw [step_split, hdrift t, add_zero]
  · apply Finset.sum_eq_zero
    intro t _
    rw [hdrift t, min_self]

/-- (3d) Sufficient monotone package for (3c): `m` nonincreasing,
`c (t+1) ≥ 0`, and the drift term vanishes at every step. -/
theorem dn_eq_abs_deathNeg_of_mono (m c : ℕ → ℝ) (n : ℕ)
    (hmd : ∀ t, m (t + 1) ≤ m t) (hc0 : ∀ t, 0 ≤ c (t + 1))
    (hdrift : ∀ t, drift m c t = 0) :
    dn m c n = |deathNeg m c n| ∧ driftNeg m c n = 0 :=
  dn_eq_abs_deathNeg m c n hdrift fun t =>
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hmd t]) (hc0 t)

end DeathDriftProductSplit
