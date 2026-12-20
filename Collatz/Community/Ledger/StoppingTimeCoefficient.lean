import Mathlib
import Collatz.Community.Ledger.CoefficientDescent
import Collatz.Ledger.OddMergerObstruction

/-! # Descent and the coefficient of `T^k` (Terras's `τ ≤ σ`)

`slope_lt_of_descent`: if `T^k n < n` then the slope `3^e` of `T^k` on the class of `n` is below
`2^k`, since `3^e n ≤ 2^k T^k n` (`shortcutSlope_mul_le_shortcutIterate`). So the coefficient
stopping time never exceeds the stopping time.
`descent_iff_slope`: for `n` large in its class (`n mod 2^k > 0` and
`n ≥ 2^k T^k (n mod 2^k)`), `T^k n < n` exactly when the slope is below `2^k`
(`CoefficientDescent.descent_of_large`). -/

namespace CollatzConjecture.StoppingTimeCoefficient



open CollatzConjecture

theorem slope_lt_of_descent {k n : ℕ} (h : shortcutStep^[k] n < n) :
    shortcutSlope k n < 2 ^ k := by
  have h1 := shortcutSlope_mul_le_shortcutIterate k n
  by_contra hge
  push_neg at hge
  have h2 : 2 ^ k * n ≤ shortcutSlope k n * n := Nat.mul_le_mul_right n hge
  have h3 : 2 ^ k * shortcutStep^[k] n < 2 ^ k * n :=
    Nat.mul_lt_mul_of_pos_left h (by positivity)
  omega

theorem descent_iff_slope {k n : ℕ} (hr : 0 < n % 2 ^ k)
    (hn : 2 ^ k * shortcutStep^[k] (n % 2 ^ k) ≤ n) :
    shortcutStep^[k] n < n ↔ shortcutSlope k n < 2 ^ k := by
  have hc : shortcutSlope k n = shortcutSlope k (n % 2 ^ k) :=
    ParityVectorBijection.slope_congr (Nat.mod_mod n (2 ^ k)).symm
  refine ⟨slope_lt_of_descent, fun hs => ?_⟩
  rw [hc] at hs
  exact CoefficientDescent.descent_of_large hr hs hn

end CollatzConjecture.StoppingTimeCoefficient
