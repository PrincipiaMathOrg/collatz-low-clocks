import Collatz.Community.Ledger.PhiReachBound

/-!
# Min descent under `Live(4B-1)` (Q(B) on S, parity length lemma)

`T = shortcutStep`. `Live x sz`: `x ≤ T^j x` for all `j ≤ sz`.

* `arm_two_steps`: `T(4B-1) = 6B-1`, `T(6B-1) = 9B-1`, so `T^(t+2)(4B-1) = T^t(9B-1)`.
* `min_descent`: if `B ≥ 1`, `Live(4B-1, sz)` and `T^t(9B-1) < B`, then `sz < t + 2`.
-/

namespace CollatzConjecture.LiveMinDescent

open PhiReachBound

/-- `x` is not undercut during its first `sz` shortcut steps. -/
def Live (x sz : ℕ) : Prop := ∀ j ≤ sz, x ≤ shortcutStep^[j] x

theorem arm_two_steps {B : ℕ} (hB : 1 ≤ B) (t : ℕ) :
    shortcutStep^[t + 2] (4 * B - 1) = shortcutStep^[t] (9 * B - 1) := by
  have h1 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
    rw [step_odd (by omega)]
    omega
  have h2 : shortcutStep (6 * B - 1) = 9 * B - 1 := by
    rw [step_odd (by omega)]
    omega
  rw [Function.iterate_add_apply]
  congr 1
  show shortcutStep (shortcutStep (4 * B - 1)) = 9 * B - 1
  rw [h1, h2]

theorem min_descent {B t sz : ℕ} (hB : 1 ≤ B) (hlive : Live (4 * B - 1) sz)
    (hdesc : shortcutStep^[t] (9 * B - 1) < B) : sz < t + 2 := by
  by_contra hc
  have := hlive (t + 2) (by omega)
  rw [arm_two_steps hB t] at this
  omega

end CollatzConjecture.LiveMinDescent
