import Mathlib
import Collatz.Community.Ledger.OrbitCycleEquation
import Collatz.Community.Ledger.CycleSumLowerBound

/-!
# Lower bound for every element of a periodic orbit

Combining `OrbitCycleEquation.cycle_eq` with `CycleSumLowerBound.lower`: if
`3 y + 1 = 2^(e y) f y`, `f^[k] x = x` and every `e(x_i) ≥ 1`, then
`3^k x + 3^k ≤ 2^K x + 2^k`, i.e. `x (2^K - 3^k) ≥ 3^k - 2^k`.
-/

namespace CollatzConjecture.OrbitElementLower

open Finset

theorem lower (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k : ℕ}
    (hk : f^[k] x = x) (he : ∀ i, 1 ≤ e (f^[i] x)) :
    3 ^ k * x + 3 ^ k ≤ 2 ^ (∑ j ∈ range k, e (f^[j] x)) * x + 2 ^ k := by
  have h1 := CollatzConjecture.OrbitCycleEquation.cycle_eq f e hstep hk
  have h2 := CollatzConjecture.CycleSumLowerBound.lower (e := fun i => e (f^[i] x)) he k
  omega

end CollatzConjecture.OrbitElementLower
