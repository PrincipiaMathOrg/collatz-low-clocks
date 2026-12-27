import Mathlib
import Collatz.Community.Ledger.CycleOddFraction
import Collatz.Community.Ledger.SlopeGrowthBound
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Every positive cycle of period at most 20 contains `1`

Let `x` be the least point of a positive cycle of period `k`, with `e` odd steps.  Then
`3^e < 2^k` (`SlopeGrowthBound.three_pow_lt_of_cycle`) and `2^k x^e ≤ (3x+1)^e`
(`CycleProductBound.cycle_pow_le`).  The second bound passes down to every `y ≤ x`
(`bound_mono`); at `y = 33` it contradicts `100^e < 2^k 33^e`, which holds whenever
`3^e < 2^k ≤ 2^20` (`numeric`).  So `x ≤ 32`, and a finite check (`finite`) shows that no
`2 ≤ x ≤ 32` returns to itself within `20` steps without first going below `x`. -/

namespace CollatzConjecture.CycleShortPeriod


open CollatzConjecture CycleOddFraction Finset

theorem bound_mono {K x y e : ℕ} (hyx : y ≤ x) (hx : 0 < x)
    (h : K * x ^ e ≤ (3 * x + 1) ^ e) : K * y ^ e ≤ (3 * y + 1) ^ e := by
  have hxe : 0 < x ^ e := pow_pos hx e
  have h1 : ((3 * x + 1) * y) ^ e ≤ ((3 * y + 1) * x) ^ e := Nat.pow_le_pow_left (by nlinarith) e
  rw [mul_pow, mul_pow] at h1
  have : K * y ^ e * x ^ e ≤ (3 * y + 1) ^ e * x ^ e := by
    calc K * y ^ e * x ^ e = (K * x ^ e) * y ^ e := by ring
      _ ≤ (3 * x + 1) ^ e * y ^ e := Nat.mul_le_mul_right _ h
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_right this hxe

theorem numeric : ∀ k < 21, ∀ e < 21, 3 ^ e < 2 ^ k → (3 * 33 + 1) ^ e < 2 ^ k * 33 ^ e := by
  decide

theorem finite : ∀ x ∈ Icc 2 32, ∀ k ∈ Icc 1 20, shortcutStep^[k] x = x →
    ∃ j ∈ range k, shortcutStep^[j] x < x := by
  decide

theorem exists_min_point {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n) :
    ∃ i < k, shortcutStep^[k] (shortcutStep^[i] n) = shortcutStep^[i] n ∧
      ∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n) := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range k) (fun i => shortcutStep^[i] n)
    ⟨0, by simpa using hk⟩
  have hp : Function.IsPeriodicPt shortcutStep k n := hc
  refine ⟨i, by simpa using hi, ?_, fun j => ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc]
  · rw [← Function.iterate_add_apply, ← hp.iterate_mod_apply (j + i)]
    exact hmin _ (by simpa using Nat.mod_lt (j + i) hk)

/-- **Short cycles.** Every positive cycle `T^k n = n` with `0 < k ≤ 20` passes through `1`. -/
theorem contains_one {k n : ℕ} (hk : 0 < k) (hk20 : k ≤ 20) (hn : 0 < n)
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
  have he : e < 21 := by
    by_contra hge
    push_neg at hge
    have a : 3 ^ 21 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hge
    have b : 2 ^ k ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hk20
    have c : (2 : ℕ) ^ 20 < 3 ^ 21 := by norm_num
    linarith
  have hx33 : x < 33 := by
    by_contra hge
    push_neg at hge
    exact absurd (bound_mono hge hxpos hpow) (not_le.mpr (numeric k (by omega) e he h3))
  obtain ⟨j, -, hj⟩ := finite x (mem_Icc.2 ⟨by omega, by omega⟩) k (mem_Icc.2 ⟨hk, hk20⟩) hcx
  exact absurd (hmin j) (not_le.mpr hj)

end CollatzConjecture.CycleShortPeriod
