import Mathlib
import Collatz.Community.Ledger.CycleShortPeriod

/-! # Every positive cycle of period at most 100 contains `1`

`contains_one_of_descent` turns a verified descent range into a period bound: if every
`2 ≤ x ≤ B` eventually falls below `x`, the least point of a positive cycle avoiding `1` exceeds
`B`, so by `CycleProductBound.cycle_pow_le` and `CycleShortPeriod.bound_mono`,
`2^k (B+1)^e ≤ (3(B+1)+1)^e` with `3^e < 2^k`.  The descent below `1193` is checked with the
fuelled test `descends` (`descent_small`, at most `100` steps; the worst start below `1193` needs
`81`), and exact arithmetic (`numeric`) excludes every period `k ≤ 100` with the cut `1193`. -/

namespace CollatzConjecture.CycleShortPeriodHundred


open CollatzConjecture CycleOddFraction CycleShortPeriod Finset

/-- `descends x f n`: within `f` steps from `n` the orbit falls below `x`. -/
def descends (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => decide (n < x) || descends x f (shortcutStep n)

theorem descends_spec (x : ℕ) : ∀ f n, descends x f n = true → ∃ j, shortcutStep^[j] n < x
  | 0, n, h => by simp [descends] at h
  | f + 1, n, h => by
    simp only [descends, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := descends_spec x f _ h
      exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

/-- **Verified descent bounds the period.** -/
theorem contains_one_of_descent {B k n : ℕ}
    (hB : ∀ x, 2 ≤ x → x ≤ B → ∃ j, shortcutStep^[j] x < x)
    (hnum : ∀ e, 3 ^ e < 2 ^ k → (3 * (B + 1) + 1) ^ e < 2 ^ k * (B + 1) ^ e)
    (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n) :
    ∃ i < k, shortcutStep^[i] n = 1 := by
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
  by_cases hxB : x ≤ B
  · obtain ⟨j, hj⟩ := hB x (by omega) hxB
    exact absurd (hmin j) (not_le.mpr hj)
  · exact absurd (bound_mono (by omega : B + 1 ≤ x) hxpos hpow) (not_le.mpr (hnum e h3))

set_option maxRecDepth 100000 in
theorem descent_check : ∀ x ∈ Icc 2 1192, descends x 100 (shortcutStep x) = true := by
  decide

theorem descent_small (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 1192) : ∃ j, shortcutStep^[j] x < x := by
  obtain ⟨j, hj⟩ := descends_spec x 100 _ (descent_check x (mem_Icc.2 ⟨h2, hx⟩))
  exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

set_option maxRecDepth 100000 in
theorem numeric : ∀ k < 101, ∀ e < 101, 3 ^ e < 2 ^ k →
    (3 * (1192 + 1) + 1) ^ e < 2 ^ k * (1192 + 1) ^ e := by
  decide

/-- **Short cycles.** Every positive cycle `T^k n = n` with `0 < k ≤ 100` passes through `1`. -/
theorem contains_one {k n : ℕ} (hk : 0 < k) (hk100 : k ≤ 100) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  refine contains_one_of_descent descent_small (fun e h3 => ?_) hk hn hc
  have he : e < 101 := by
    by_contra hge
    push_neg at hge
    have a : 3 ^ 101 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hge
    have b : 2 ^ k ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) hk100
    have c : (2 : ℕ) ^ 100 < 3 ^ 101 := by norm_num
    linarith
  exact numeric k (by omega) e he h3

end CollatzConjecture.CycleShortPeriodHundred
