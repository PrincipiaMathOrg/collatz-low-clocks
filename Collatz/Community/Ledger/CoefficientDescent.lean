import Mathlib
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Coefficient descent on a residue class (Terras / Everett)

On the class `r + 2^k t`, `T^k` is `T^k r + 3^e t` where `3^e = shortcutSlope k r` counts the odd
steps.  If `3^e < 2^k` then every start in the class with `t ≥ T^k r` (and `r > 0`) descends
below itself within `k` steps; the class has a finite exceptional set. -/

namespace CollatzConjecture.CoefficientDescent


open CollatzConjecture ParityVectorBijection

theorem descent_of_slope_lt {k r t : ℕ} (hr : 0 < r) (hs : shortcutSlope k r < 2 ^ k)
    (ht : shortcutStep^[k] r ≤ t) :
    shortcutStep^[k] (r + 2 ^ k * t) < r + 2 ^ k * t := by
  rw [shortcutIterate_add_pow]
  have h1 : (shortcutSlope k r + 1) * t ≤ 2 ^ k * t := Nat.mul_le_mul_right t hs
  rw [add_mul, one_mul] at h1
  generalize shortcutSlope k r * t = A at *
  generalize 2 ^ k * t = B at *
  generalize shortcutStep^[k] r = C at *
  omega

/-- The same criterion phrased with the odd-step count. -/
theorem descent_of_odd_count {k r t : ℕ} (hr : 0 < r)
    (hs : 3 ^ (∑ i ∈ Finset.range k, shortcutStep^[i] r % 2) < 2 ^ k)
    (ht : shortcutStep^[k] r ≤ t) :
    shortcutStep^[k] (r + 2 ^ k * t) < r + 2 ^ k * t :=
  descent_of_slope_lt hr (by rw [slope_eq_three_pow_sum]; exact hs) ht

/-- Every `n ≥ 2^k (T^k (n mod 2^k) + 1)` whose class has slope below `2^k` descends in `k`
steps (the residue `n mod 2^k` must be positive). -/
theorem descent_of_large {k n : ℕ} (hr : 0 < n % 2 ^ k)
    (hs : shortcutSlope k (n % 2 ^ k) < 2 ^ k)
    (hn : 2 ^ k * shortcutStep^[k] (n % 2 ^ k) ≤ n) :
    shortcutStep^[k] n < n := by
  have e := Nat.mod_add_div n (2 ^ k)
  have ht : shortcutStep^[k] (n % 2 ^ k) ≤ n / 2 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hn)
  have := descent_of_slope_lt hr hs ht
  rwa [e] at this

end CollatzConjecture.CoefficientDescent
