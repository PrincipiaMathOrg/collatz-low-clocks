import Mathlib
import Collatz.Community.Ledger.TerrasDropCount
import Collatz.Community.Ledger.OddHeavyTail

/-!
# Exponential Terras drop density in every window

`nondrop_exp q u`: among the `32^q` consecutive starts `u ≤ t < u + 32^q`, those with
`t > 3^(5q)` and `T^(5q) t ≥ t` number at most `3125^q / 108^q`, i.e.
`108^q · #{…} ≤ 3125^q`. The surviving fraction is at most `(3125/3456)^q < 0.905^q`.
-/

namespace CollatzConjecture.TerrasDropDensity


open Finset

theorem tail_le (q : ℕ) :
    TerrasDropCount.tail (5 * q) ≤ ∑ a ∈ Ico (3 * q) (5 * q + 1), (5 * q).choose a := by
  unfold TerrasDropCount.tail
  apply sum_le_sum_of_subset
  intro a ha
  rw [mem_filter, mem_range] at ha
  rw [mem_Ico]
  refine ⟨?_, ha.1⟩
  by_contra h
  push_neg at h
  have h1 : 3 ^ a ≤ 3 ^ (3 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (3 : ℕ) ^ (3 * q) < 2 ^ (5 * q) ∨ q = 0 := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · right; exact h0
    · left
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  rcases h2 with h2 | h2
  · have := ha.2; omega
  · subst h2; omega

theorem nondrop_exp (q u : ℕ) :
    108 ^ q * ((Ico u (u + 32 ^ q)).filter
      (fun t => 3 ^ (5 * q) < t ∧ t ≤ shortcutStep^[5 * q] t)).card ≤ 3125 ^ q := by
  have e : (32 : ℕ) ^ q = 2 ^ (5 * q) := by rw [pow_mul]; norm_num
  rw [e]
  calc 108 ^ q * _ ≤ 108 ^ q * ∑ a ∈ Ico (3 * q) (5 * q + 1), (5 * q).choose a :=
        Nat.mul_le_mul_left _ ((TerrasDropCount.nondrop_card (5 * q) u).trans (tail_le q))
    _ ≤ 3125 ^ q := OddHeavyTail.binom_tail q

end CollatzConjecture.TerrasDropDensity
