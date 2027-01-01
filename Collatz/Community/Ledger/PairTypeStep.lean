import Collatz.Community.Ledger.QBDirectMeeting

/-!
# Pair dictionary: one shortcut step on `3^k · (2y) + r` and `3^k · (2w+1) + r`

Lean form of draft D1 in work/steer-comparisons/delegate_drafts.txt of makmanalp/principia-coordinator (Dingus88,
n-1971837c92). `T` is the landed `shortcutStep` on `ℕ`. For all `k y w e`:

* (a) `T (2y) = y` and `T (3^k (2y) + 2e) = 3^k y + e`;
* (b) `T (3^k (2y) + (2e+1)) = 3^(k+1) y + (3e+2)`;
* (c) `T (2w+1) = 3w+2` and `2 T (3^k (2w+1) + 2e) = 2·3^k (3w+2) + (6e + 1 - 3^k)` (in `ℤ`);
* (d) `2 T (3^(k+1) (2w+1) + (2e+1)) = 2·3^k (3w+2) + (2e + 1 - 3^k)` (in `ℤ`).

Connection to Collatz: no chain to noDivergentOrbit / noNontrivialCycle by itself; exact affine identities that
pair-type catalogue rows and audits can cite instead of paper.
-/

namespace CollatzConjecture.PairTypeStep

open CollatzConjecture

theorem T_two_mul (m : ℕ) : shortcutStep (2 * m) = m := by
  rw [QBDirectMeeting.step_even (by omega)]; omega

theorem T_two_mul_add_one (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  rw [QBDirectMeeting.step_odd (by omega)]; omega

theorem odd_pow_three (k : ℕ) : ∃ q, 3 ^ k = 2 * q + 1 := by
  obtain ⟨q, hq⟩ := Odd.pow (n := k) (by decide : Odd (3 : ℕ))
  exact ⟨q, hq⟩

/-- (a) -/
theorem step_a (k y e : ℕ) :
    shortcutStep (2 * y) = y ∧ shortcutStep (3 ^ k * (2 * y) + 2 * e) = 3 ^ k * y + e := by
  refine ⟨T_two_mul y, ?_⟩
  rw [show 3 ^ k * (2 * y) + 2 * e = 2 * (3 ^ k * y + e) by ring, T_two_mul]

/-- (b) -/
theorem step_b (k y e : ℕ) :
    shortcutStep (3 ^ k * (2 * y) + (2 * e + 1)) = 3 ^ (k + 1) * y + (3 * e + 2) := by
  rw [show 3 ^ k * (2 * y) + (2 * e + 1) = 2 * (3 ^ k * y + e) + 1 by ring, T_two_mul_add_one]
  ring

/-- (c) -/
theorem step_c (k w e : ℕ) :
    shortcutStep (2 * w + 1) = 3 * w + 2 ∧
      (2 * (shortcutStep (3 ^ k * (2 * w + 1) + 2 * e) : ℤ))
        = 2 * 3 ^ k * (3 * (w : ℤ) + 2) + (6 * e + 1 - 3 ^ k) := by
  refine ⟨T_two_mul_add_one w, ?_⟩
  obtain ⟨q, hq⟩ := odd_pow_three k
  have harg : 3 ^ k * (2 * w + 1) + 2 * e = 2 * (2 * q * w + q + w + e) + 1 := by rw [hq]; ring
  rw [harg, T_two_mul_add_one]
  have hqZ : (3 : ℤ) ^ k = 2 * q + 1 := by exact_mod_cast hq
  rw [hqZ]; push_cast; ring

/-- (d) -/
theorem step_d (k w e : ℕ) :
    (2 * (shortcutStep (3 ^ (k + 1) * (2 * w + 1) + (2 * e + 1)) : ℤ))
      = 2 * 3 ^ k * (3 * (w : ℤ) + 2) + (2 * e + 1 - 3 ^ k) := by
  obtain ⟨q, hq⟩ := odd_pow_three k
  have harg : 3 ^ (k + 1) * (2 * w + 1) + (2 * e + 1) = 2 * (6 * q * w + 3 * w + 3 * q + e + 2) := by
    rw [pow_succ, hq]; ring
  rw [harg, T_two_mul]
  have hqZ : (3 : ℤ) ^ k = 2 * q + 1 := by exact_mod_cast hq
  rw [hqZ]; push_cast; ring

end CollatzConjecture.PairTypeStep
