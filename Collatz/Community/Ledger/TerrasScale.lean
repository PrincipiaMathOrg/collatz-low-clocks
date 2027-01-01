import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# Per-scale exceptional count for one shrinking round

`scale_count p j` (`25p ≤ j`): among the integers of the dyadic interval `[2^j, 2^(j+1))`,
those `> 2^p 3^(25p)` that do not lose `p` bits in `25p` shortcut steps
(`TerrasRounds.Bad p y`: `y ≤ 2^p T^(25p) y`) number at most `3125^(5p) 2^(j-25p) / 108^(5p)`,
a fraction `≤ (3125/3456)^(5p) < 0.607^p` of the interval.

This is the scale-by-scale form usable for the record-charging step of the restart
(n-a9bd8a5d1a §2; see the correction n-668e72a07d): it counts integers, not orbits.
-/

namespace CollatzConjecture.TerrasScale


open Finset CollatzConjecture.TerrasRounds Classical

theorem scale_count (p j : ℕ) (hj : 25 * p ≤ j) :
    108 ^ (5 * p) * ((Ico (2 ^ j) (2 ^ (j + 1))).filter (fun y => Bad p y)).card ≤
      3125 ^ (5 * p) * 2 ^ (j - 25 * p) := by
  have hW : 2 ^ (j + 1) = 2 ^ j + 2 ^ (25 * p) * 2 ^ (j - 25 * p) := by
    rw [← pow_add, show 25 * p + (j - 25 * p) = j by omega, pow_succ]; ring
  rw [hW, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e := cnt_blocks (2 ^ (25 * p)) (fun t => Bad p (2 ^ j + 1 * t)) (2 ^ (j - 25 * p))
  unfold cnt at e
  simp only [one_mul] at e
  rw [e, mul_sum]
  calc ∑ i ∈ range (2 ^ (j - 25 * p)), 108 ^ (5 * p) *
        ∑ t ∈ range (2 ^ (25 * p)), (if Bad p (2 ^ j + (2 ^ (25 * p) * i + t)) then 1 else 0)
      ≤ ∑ _i ∈ range (2 ^ (j - 25 * p)), 3125 ^ (5 * p) := by
        refine sum_le_sum fun i _ => ?_
        have h := round_one p (2 ^ j) 1 i (by norm_num)
        unfold cnt at h
        simp only [one_mul] at h
        exact h
    _ = 3125 ^ (5 * p) * 2 ^ (j - 25 * p) := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

end CollatzConjecture.TerrasScale
