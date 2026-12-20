import Collatz.Community.Ledger.TriplingSparseWitness
import Mathlib.Tactic

/-!
# Case B trajectory formulas on the sparse block

For `B = 10 + 144 * k`, `X₀ = 9 * B - 1`, and `17 + 243 * k = 2 ^ L * w`
with `w > 0`: `X₁ = 134 + 1944 * k`, `X₂ = 67 + 972 * k`,
`X₃ = 6 * (17 + 243 * k) - 1`, and for `r ≤ L + 1`,
`X_{3+r} = 3 ^ (r + 1) * 2 ^ (L + 1 - r) * w - 1` (the long initial
all-odd run).  These are the trajectory inputs to the Case B quadratic
Kraft forward-contact bound.
-/

namespace CollatzConjecture.CaseBTrajectory

open Function

theorem step_one (k : ℕ) :
    shortcutStep (9 * (10 + 144 * k) - 1) = 134 + 1944 * k := by
  have h : 9 * (10 + 144 * k) - 1 = 89 + 2 ^ 1 * (648 * k) := by omega
  have h1 : shortcutStep (89 + 2 ^ 1 * (648 * k))
      = shortcutStep^[1] (89 + 2 ^ 1 * (648 * k)) := by simp
  rw [h, h1, shortcutIterate_add_pow]
  norm_num [shortcutSlope, shortcutStep]
  ring

theorem step_two (k : ℕ) :
    shortcutStep^[2] (9 * (10 + 144 * k) - 1) = 67 + 972 * k := by
  have h : 9 * (10 + 144 * k) - 1 = 89 + 2 ^ 2 * (324 * k) := by omega
  rw [h, shortcutIterate_add_pow]
  norm_num [shortcutSlope, shortcutStep]
  ring

theorem step_three (k : ℕ) :
    shortcutStep^[3] (9 * (10 + 144 * k) - 1) = 6 * (17 + 243 * k) - 1 := by
  have h : 9 * (10 + 144 * k) - 1 = 89 + 2 ^ 3 * (162 * k) := by omega
  rw [h, shortcutIterate_add_pow]
  norm_num [shortcutSlope, shortcutStep]
  omega

theorem step_three_add {k L w r : ℕ} (hw : 0 < w)
    (ht : 17 + 243 * k = 2 ^ L * w) (hr : r ≤ L + 1) :
    shortcutStep^[3 + r] (9 * (10 + 144 * k) - 1)
      = 3 ^ (r + 1) * 2 ^ (L + 1 - r) * w - 1 := by
  have h3 : shortcutStep^[3] (9 * (10 + 144 * k) - 1)
      = 2 ^ (L + 1) * (3 * w) - 1 := by
    rw [step_three, ht]
    have : 6 * (2 ^ L * w) = 2 ^ (L + 1) * (3 * w) := by
      rw [pow_succ]; ring
    rw [this]
  rw [show 3 + r = r + 3 by omega, iterate_add_apply, h3,
    TriplingSparseWitness.tower_prefix r (L + 1) (3 * w) hr (by omega)]
  congr 1
  rw [pow_succ]
  ring

theorem step_three_add_add_one {k L w r : ℕ} (hw : 0 < w)
    (ht : 17 + 243 * k = 2 ^ L * w) (hr : r ≤ L + 1) :
    shortcutStep^[3 + r] (9 * (10 + 144 * k) - 1) + 1
      = 3 ^ (r + 1) * 2 ^ (L + 1 - r) * w := by
  rw [step_three_add hw ht hr]
  have hpos : 0 < 3 ^ (r + 1) * 2 ^ (L + 1 - r) * w := by positivity
  omega

end CollatzConjecture.CaseBTrajectory
