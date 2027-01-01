import Mathlib
import Collatz.Community.Ledger.OrbitProductIdentity

/-!
# Halving-count bounds along a periodic orbit

From `OrbitProductIdentity.orbit_prod` with every `x_n ≥ 1` and `k ≥ 1`:
`3^k < 2^K` and `2^K ≤ 4^k`, where `K = ∑_(n<k) e(x_n)`.
-/

namespace CollatzConjecture.OrbitHalvingBounds

open Finset CollatzConjecture.OrbitProductIdentity

theorem bounds (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k : ℕ}
    (hk : f^[k] x = x) (hk1 : 1 ≤ k) (hpos : ∀ n, 1 ≤ f^[n] x) :
    3 ^ k < 2 ^ (∑ n ∈ range k, e (f^[n] x)) ∧ 2 ^ (∑ n ∈ range k, e (f^[n] x)) ≤ 4 ^ k := by
  have hid := orbit_prod f e hstep hk
  have hP : 0 < ∏ n ∈ range k, f^[n] x := prod_pos (fun n _ => hpos n)
  generalize hK : ∑ n ∈ range k, e (f^[n] x) = K at hid ⊢
  constructor
  · have hle : ∏ n ∈ range k, (3 * f^[n] x) ≤ ∏ n ∈ range k, (3 * f^[n] x + 1) :=
      prod_le_prod (fun n _ => by omega)
    rw [prod_mul_distrib, prod_const, card_range, hid] at hle
    have hle3 : 3 ^ k ≤ 2 ^ K := le_of_mul_le_mul_right hle hP
    refine lt_of_le_of_ne hle3 ?_
    intro heq
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · have := Nat.one_lt_pow (by omega : k ≠ 0) (by norm_num : 1 < 3)
      rw [heq, h0] at this; simp at this
    · have h2 : 2 ∣ 3 ^ k := by rw [heq]; exact dvd_pow_self 2 (by omega)
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
  · have hle : ∏ n ∈ range k, (3 * f^[n] x + 1) ≤ ∏ n ∈ range k, (4 * f^[n] x) :=
      prod_le_prod (fun n _ => by have := hpos n; omega)
    rw [prod_mul_distrib, prod_const, card_range, hid] at hle
    exact le_of_mul_le_mul_right hle hP

end CollatzConjecture.OrbitHalvingBounds
