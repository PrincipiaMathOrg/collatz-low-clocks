import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314DirectQuarterMeetings
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

private theorem affine_meeting (clock base units : ℕ) (positive : 0 < base)
    (initial : shortcutStep^[clock] base = shortcutStep^[clock] (9*base-1))
    (slope : shortcutSlope clock base = 9*shortcutSlope clock (9*base-1)) (t : ℕ) :
    let b := base+2^clock*(units*t)
    shortcutStep^[clock] b = shortcutStep^[clock] (9*b-1) := by
  dsimp only
  have upper : 9*(base+2^clock*(units*t))-1 =
      (9*base-1)+2^clock*((9*units)*t) := by
    have distribution : 9*(base+2^clock*(units*t)) =
        9*base+2^clock*((9*units)*t) := by ring
    omega
  rw [upper, shortcutIterate_add_pow, shortcutIterate_add_pow, initial, slope]
  ring

/-- Exactly the t=2 modulo4 subfamily of canonical DirectImages.ray4. -/
theorem ray4_subfamily_meet (t : ℕ) :
    let b := 14750664850+19327352832*t
    shortcutStep^[31] b = shortcutStep^[31] (9*b-1) := by
  have h := affine_meeting 31 14750664850 9 (by decide)
    (by norm_num [Function.iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]) t
  simpa only [show (2:ℕ)^31=2147483648 by decide, ← Nat.mul_assoc] using h

/-- Exactly the t=2 modulo4 subfamily of canonical DirectImages.ray13. -/
theorem ray13_subfamily_meet (t : ℕ) :
    let b := 548714816722+695784701952*t
    shortcutStep^[33] b = shortcutStep^[33] (9*b-1) := by
  have h := affine_meeting 33 548714816722 81 (by decide)
    (by norm_num [Function.iterate_succ_apply, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff]) t
  simpa only [show (2:ℕ)^33=8589934592 by decide, ← Nat.mul_assoc] using h

#print axioms ray4_subfamily_meet
#print axioms ray13_subfamily_meet
end CollatzConjecture.Row314DirectQuarterMeetings
