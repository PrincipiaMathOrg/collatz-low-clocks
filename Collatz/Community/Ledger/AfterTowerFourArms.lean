import Mathlib
import Collatz.Community.Ledger.AfterTowerHelperArms

/-! # The four states of the k = 20 test at their clocks (n-4e4fd4a4f8)

For `m ≥ 7`, `s = 9u` (`u ≥ 1`), `w = 2^(3m) s - 1` and the helper `c = 2^(3m-20) u - 1`:

* `A = T^(3m) w = 3^(3m) s - 1`,      `B = T^(3m) (9w + 2) = 3^(2m+2) s - 7`,
* `C = T^(3m-20) c = 3^(3m-20) u - 1`, `Z = T^(3m-20) (9c - 1) = 3^(2m-14) s - 5`.

So the slope ratios are `A : C = 3^(3m) 9 : 3^(3m-20) = 3^22` and `B : Z = 3^16`, as stated
in the note. -/

namespace CollatzConjecture.AfterTowerFourArms


open CollatzConjecture DyadicLiftTowerCore AfterTowerHelperArms

theorem four_arms (m u : ℕ) (hm : 7 ≤ m) (hu : 1 ≤ u) :
    shortcutStep^[3 * m] (2 ^ (3 * m) * (9 * u) - 1) = 3 ^ (3 * m) * (9 * u) - 1 ∧
    shortcutStep^[3 * m] (9 * (2 ^ (3 * m) * (9 * u) - 1) + 2) =
      3 ^ (2 * m + 2) * (9 * u) - 7 ∧
    shortcutStep^[3 * m - 20] (2 ^ (3 * m - 20) * u - 1) = 3 ^ (3 * m - 20) * u - 1 ∧
    shortcutStep^[3 * m - 20] (9 * (2 ^ (3 * m - 20) * u - 1) - 1) =
      3 ^ (2 * m - 14) * (9 * u) - 5 := by
  obtain ⟨hA, hB⟩ := tower_core m (9 * u) (by omega)
  have hF : 3 * m - 20 = 3 * (m - 7) + 1 := by omega
  obtain ⟨hC, hZ⟩ := helper_arms (m - 7) u hu
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [hB]; congr 1; rw [show 2 * m + 2 = 2 + 2 * m by ring, pow_add]; ring
  · rw [hF, hC]
  · rw [hF, hZ, show 2 * m - 14 = 2 * (m - 7) by omega, pow_mul]; norm_num

end CollatzConjecture.AfterTowerFourArms
