import Mathlib
import Collatz.Community.Ledger.CycleShortPeriod

/-! # Every positive cycle of period at most 40 contains `1`

The argument of `CycleShortPeriod.contains_one` with the cut `y = 147`: `148^e < 2^k 147^e`
whenever `3^e < 2^k ≤ 2^40` (`numeric`; the tightest case is `(k, e) = (27, 17)`), so the least
point of such a cycle is at most `146`, and a finite check (`finite`) shows no `2 ≤ x ≤ 146`
returns to itself within `40` steps without first going below `x`. -/

namespace CollatzConjecture.CycleShortPeriodForty


open CollatzConjecture CycleOddFraction CycleShortPeriod Finset

theorem numeric : ∀ k < 41, ∀ e < 41, 3 ^ e < 2 ^ k → (3 * 147 + 1) ^ e < 2 ^ k * 147 ^ e := by
  decide

set_option maxRecDepth 100000 in
theorem finite : ∀ x ∈ Icc 2 146, ∀ k ∈ Icc 1 40, shortcutStep^[k] x = x →
    ∃ j ∈ range k, shortcutStep^[j] x < x := by
  decide

/-- **Short cycles.** Every positive cycle `T^k n = n` with `0 < k ≤ 40` passes through `1`. -/
theorem contains_one {k n : ℕ} (hk : 0 < k) (hk40 : k ≤ 40) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  obtain ⟨i, hi, hcx, hmin⟩ := exists_min_point hk hc
  have hxpos : 0 < shortcutStep^[i] n := iterate_pos hn i
  by_cases h1 : shortcutStep^[i] n = 1
  · exact ⟨i, hi, h1⟩
  exfalso
  generalize shortcutStep^[i] n = x at hxpos h1 hcx hmin
  have hpow := CycleProductBound.cycle_pow_le hxpos hcx (fun j _ => hmin j)
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hcx
    (ParityVectorBijection.slope_eq_three_pow_sum k x)
  generalize ∑ i ∈ range k, shortcutStep^[i] x % 2 = e at hpow h3
  have he : e < 41 := by
    by_contra hge
    push_neg at hge
    have a : 3 ^ 41 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hge
    have b : 2 ^ k ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hk40
    have c : (2 : ℕ) ^ 40 < 3 ^ 41 := by norm_num
    linarith
  have hx : x < 147 := by
    by_contra hge
    push_neg at hge
    exact absurd (bound_mono hge hxpos hpow) (not_le.mpr (numeric k (by omega) e he h3))
  obtain ⟨j, -, hj⟩ := finite x (mem_Icc.2 ⟨by omega, by omega⟩) k (mem_Icc.2 ⟨hk, hk40⟩) hcx
  exact absurd (hmin j) (not_le.mpr hj)

end CollatzConjecture.CycleShortPeriodForty
