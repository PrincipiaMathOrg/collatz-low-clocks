import Mathlib
import Collatz.Community.Ledger.OrbitProductIdentity

/-!
# Product bound from the orbit minimum

From `OrbitProductIdentity.orbit_prod`: if every `x_n = f^[n] x` satisfies `m ≤ x_n` (`m` the
minimum) and all `x_n ≥ 1`, then `2^K m^k ≤ (3m+1)^k`, `K = ∑_(n<k) e(x_n)`
(since `(3x+1)/x ≤ (3m+1)/m` for `x ≥ m`).
-/

namespace CollatzConjecture.OrbitMinProductBound

open Finset CollatzConjecture.OrbitProductIdentity

theorem bound (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k m : ℕ}
    (hk : f^[k] x = x) (hpos : ∀ n, 1 ≤ f^[n] x) (hmin : ∀ n, m ≤ f^[n] x) :
    2 ^ (∑ n ∈ range k, e (f^[n] x)) * m ^ k ≤ (3 * m + 1) ^ k := by
  have hid := orbit_prod f e hstep hk
  generalize hK : ∑ n ∈ range k, e (f^[n] x) = K at hid ⊢
  have hP : 0 < ∏ n ∈ range k, f^[n] x := prod_pos (fun n _ => hpos n)
  have hle : ∏ n ∈ range k, ((3 * f^[n] x + 1) * m) ≤ ∏ n ∈ range k, ((3 * m + 1) * f^[n] x) :=
    prod_le_prod (fun n _ => by have := hmin n; nlinarith)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_range, hid] at hle
  have h2 : (2 ^ K * m ^ k) * ∏ n ∈ range k, f^[n] x ≤
      (3 * m + 1) ^ k * ∏ n ∈ range k, f^[n] x := by
    calc (2 ^ K * m ^ k) * ∏ n ∈ range k, f^[n] x
        = 2 ^ K * (∏ n ∈ range k, f^[n] x) * m ^ k := by ring
      _ ≤ _ := hle
  exact le_of_mul_le_mul_right h2 hP

end CollatzConjecture.OrbitMinProductBound
