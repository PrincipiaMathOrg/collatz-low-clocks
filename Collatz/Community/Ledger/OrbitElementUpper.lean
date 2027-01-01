import Mathlib
import Collatz.Community.Ledger.OrbitCycleEquation
import Collatz.Community.Ledger.CycleSumUpperBound

/-!
# Upper bound for every element of a periodic orbit

Combining `OrbitCycleEquation.cycle_eq` with `CycleSumUpperBound.upper`: if
`3 y + 1 = 2^(e y) f y`, `f^[k] x = x` and every `e(x_i) ≥ 1`, then
`2^k 2^K x + 2^K 2^k ≤ 2^K 3^k + 2^k 3^k x`, i.e. `2^k x (2^K - 3^k) ≤ 2^K (3^k - 2^k)`.
-/

namespace CollatzConjecture.OrbitElementUpper

open Finset

theorem upper (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k : ℕ}
    (hk : f^[k] x = x) (he : ∀ i, 1 ≤ e (f^[i] x)) :
    2 ^ k * (2 ^ (∑ j ∈ range k, e (f^[j] x)) * x) + 2 ^ (∑ j ∈ range k, e (f^[j] x)) * 2 ^ k ≤
      2 ^ (∑ j ∈ range k, e (f^[j] x)) * 3 ^ k + 2 ^ k * (3 ^ k * x) := by
  have h1 := CollatzConjecture.OrbitCycleEquation.cycle_eq f e hstep hk
  have h2 := CollatzConjecture.CycleSumUpperBound.upper (e := fun i => e (f^[i] x)) he k
  rw [h1, mul_add]
  generalize (∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e (f^[i] x))) = S at h2 ⊢
  generalize (2 : ℕ) ^ (∑ j ∈ range k, e (f^[j] x)) = P at h2 ⊢
  nlinarith [h2]

end CollatzConjecture.OrbitElementUpper
