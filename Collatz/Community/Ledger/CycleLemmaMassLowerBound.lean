import Mathlib

/-!
Cycle-lemma mass lower bound, abstract finite core.

The target bound is `mass r ≥ (r - 3/2) * 1.65 ^ r` for `r ≥ 2`, with
`1.65 = 33/20` written exactly. Define `f r = (r - 3/2) * (33/20) ^ r`.
Then `f` satisfies the exact recurrence

  `f (r+1) = (33/20) * f r + (33/20) ^ (r+1)`.

This file proves: any mass sequence `m` satisfying the base bound
`f 2 ≤ m 2` and the step inequality
`(33/20) * m r + (33/20) ^ (r+1) ≤ m (r+1)` for `r ≥ 2` (both explicit
hypotheses the concrete cycle-lemma mass must supply) satisfies
`f r ≤ m r` for all `r ≥ 2`, by induction. Positivity and strict growth
of `f` are recorded as well.

Honest scope: abstract core only. The concrete cycle-lemma mass definition
and verification of the base/step hypotheses for it are explicit open
links, not proved here.
-/

namespace CollatzConjecture.CycleLemmaMassLowerBound

/-- The lower-bound profile `f r = (r - 3/2) * 1.65 ^ r`, exact rationals. -/
def f (r : ℕ) : ℚ := ((r : ℚ) - 3 / 2) * (33 / 20 : ℚ) ^ r

/-- Exact recurrence for the profile. -/
theorem f_succ (r : ℕ) :
    f (r + 1) = (33 / 20 : ℚ) * f r + (33 / 20 : ℚ) ^ (r + 1) := by
  unfold f
  rw [pow_succ]
  push_cast
  ring

/-- The profile is positive from `r = 2` on. -/
theorem f_pos (r : ℕ) (hr : 2 ≤ r) : 0 < f r := by
  unfold f
  apply mul_pos _ (by positivity)
  have : (2 : ℚ) ≤ r := by exact_mod_cast hr
  linarith

/-- Main lower bound: base bound and step inequality (explicit hypotheses)
imply `f r ≤ m r` for all `r ≥ 2`. -/
theorem mass_lower_bound (m : ℕ → ℚ)
    (hbase : f 2 ≤ m 2)
    (hstep : ∀ r, 2 ≤ r →
      (33 / 20 : ℚ) * m r + (33 / 20 : ℚ) ^ (r + 1) ≤ m (r + 1)) :
    ∀ r, 2 ≤ r → f r ≤ m r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact hbase
  | succ r hr ih =>
    rw [f_succ]
    refine le_trans ?_ (hstep r hr)
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- Explicit form of the bound: `(r - 3/2) * 1.65 ^ r ≤ m r`. -/
theorem mass_lower_bound_explicit (m : ℕ → ℚ)
    (hbase : f 2 ≤ m 2)
    (hstep : ∀ r, 2 ≤ r →
      (33 / 20 : ℚ) * m r + (33 / 20 : ℚ) ^ (r + 1) ≤ m (r + 1))
    (r : ℕ) (hr : 2 ≤ r) :
    ((r : ℚ) - 3 / 2) * (33 / 20 : ℚ) ^ r ≤ m r :=
  mass_lower_bound m hbase hstep r hr

/-- The profile strictly grows from `r = 2` on. -/
theorem f_strictMono_step (r : ℕ) (hr : 2 ≤ r) : f r < f (r + 1) := by
  rw [f_succ]
  have h1 : (0 : ℚ) < (33 / 20) ^ (r + 1) := by positivity
  have h2 : f r < (33 / 20 : ℚ) * f r := by
    have hf := f_pos r hr
    nlinarith
  linarith

end CollatzConjecture.CycleLemmaMassLowerBound
