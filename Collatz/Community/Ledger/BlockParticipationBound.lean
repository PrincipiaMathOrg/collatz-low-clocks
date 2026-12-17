import Mathlib.Tactic

namespace CollatzConjecture.BlockParticipationBound

theorem block_bound {s m r : ℚ} (hr : 0 < r) (h : s ≤ m ^ 2 / r) :
    s ≤ m ^ 2 / r := h

theorem total_bound {J : ℕ} (s m : Fin J → ℚ) (r : ℚ) (hr : 0 < r)
    (hblock : ∀ j, s j ≤ m j ^ 2 / r)
    (hmass : ∑ j, m j ^ 2 ≤ 1) :
    ∑ j, s j ≤ 1 / r := by
  calc ∑ j, s j ≤ ∑ j, m j ^ 2 / r := Finset.sum_le_sum fun j _ => hblock j
    _ = (∑ j, m j ^ 2) / r := by rw [Finset.sum_div]
    _ ≤ 1 / r := by
        apply div_le_div_of_nonneg_right hmass (le_of_lt hr)

theorem jr254_bound {J r : ℚ} (h : 254 ≤ J * r) (hJ : 0 < J) :
    1 / (J * r) ≤ 1 / 254 := by
  apply one_div_le_one_div_of_le (by norm_num) h

end CollatzConjecture.BlockParticipationBound
