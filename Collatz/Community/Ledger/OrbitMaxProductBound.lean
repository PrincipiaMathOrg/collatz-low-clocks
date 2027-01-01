import Mathlib
import Collatz.Community.Ledger.OrbitProductIdentity

/-!
# Product bound from the orbit maximum

From `OrbitProductIdentity.orbit_prod`: if every `x_n = f^[n] x` satisfies `x_n ≤ M` and all
`x_n ≥ 1`, then `(3M+1)^k ≤ 2^K M^k`, `K = ∑_(n<k) e(x_n)`
(since `(3x+1)/x ≥ (3M+1)/M` for `x ≤ M`). With `OrbitMinProductBound` this sandwiches
`2^K` between `(3 + 1/M)^k` and `(3 + 1/m)^k`.
-/

namespace CollatzConjecture.OrbitMaxProductBound

open Finset CollatzConjecture.OrbitProductIdentity

theorem bound (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k M : ℕ}
    (hk : f^[k] x = x) (hpos : ∀ n, 1 ≤ f^[n] x) (hmax : ∀ n, f^[n] x ≤ M) :
    (3 * M + 1) ^ k ≤ 2 ^ (∑ n ∈ range k, e (f^[n] x)) * M ^ k := by
  have hid := orbit_prod f e hstep hk
  generalize hK : ∑ n ∈ range k, e (f^[n] x) = K at hid ⊢
  have hP : 0 < ∏ n ∈ range k, f^[n] x := prod_pos (fun n _ => hpos n)
  have hle : ∏ n ∈ range k, ((3 * M + 1) * f^[n] x) ≤ ∏ n ∈ range k, ((3 * f^[n] x + 1) * M) :=
    prod_le_prod (fun n _ => by have := hmax n; nlinarith)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range, hid] at hle
  have h2 : (3 * M + 1) ^ k * ∏ n ∈ range k, f^[n] x ≤
      (2 ^ K * M ^ k) * ∏ n ∈ range k, f^[n] x := by
    calc (3 * M + 1) ^ k * ∏ n ∈ range k, f^[n] x ≤ 2 ^ K * (∏ n ∈ range k, f^[n] x) * M ^ k := hle
      _ = (2 ^ K * M ^ k) * ∏ n ∈ range k, f^[n] x := by ring
  exact le_of_mul_le_mul_right h2 hP

end CollatzConjecture.OrbitMaxProductBound
