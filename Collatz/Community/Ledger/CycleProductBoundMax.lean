import Mathlib
import Collatz.Community.Ledger.CycleOddFraction

/-! # The product bound for cycles, from the maximum

Companion of `CycleProductBound.cycle_pow_le`: if every point of a positive cycle `T^k n = n` is at
most `M`, then `(3 x + 1) M ≥ (3 M + 1) x` on each odd point, and multiplying over the cycle
gives `(3 M + 1)^e ≤ 2^k M^e` (`pow_le_cycle`), `e` the number of odd steps.  So
`(3 + 1/M)^e ≤ 2^k ≤ (3 + 1/m)^e` for a cycle with minimum `m` and maximum `M`. -/

namespace CollatzConjecture.CycleProductBoundMax


open CollatzConjecture CycleOddFraction Finset

theorem step_ge (x M : ℕ) (hM : x ≤ M) :
    (3 * M + 1) ^ (x % 2) * x ≤ 2 * shortcutStep x * M ^ (x % 2) := by
  rcases Nat.even_or_odd x with h | h
  · have h2 : x % 2 = 0 := Nat.even_iff.mp h
    simp only [shortcutStep, h, if_true, h2, pow_zero, mul_one, one_mul]
    omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp h
    have hne : ¬ Even x := Nat.not_even_iff_odd.mpr h
    simp only [shortcutStep, hne, if_false, h2, pow_one]
    have : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    rw [this]
    nlinarith

theorem prod_ge (n M : ℕ) (hM : ∀ i, shortcutStep^[i] n ≤ M) : ∀ j,
    (3 * M + 1) ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) *
        ∏ i ∈ range j, shortcutStep^[i] n ≤
      2 ^ j * (∏ i ∈ range j, shortcutStep^[i + 1] n) *
        M ^ (∑ i ∈ range j, shortcutStep^[i] n % 2)
  | 0 => by simp
  | j + 1 => by
    have ih := prod_ge n M hM j
    have hs := step_ge (shortcutStep^[j] n) M (hM j)
    rw [← Function.iterate_succ_apply' shortcutStep j n] at hs
    simp only [prod_range_succ, sum_range_succ, pow_succ, pow_add]
    calc (3 * M + 1) ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) *
          (3 * M + 1) ^ (shortcutStep^[j] n % 2) *
          ((∏ i ∈ range j, shortcutStep^[i] n) * shortcutStep^[j] n)
        = ((3 * M + 1) ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) *
            ∏ i ∈ range j, shortcutStep^[i] n) *
          ((3 * M + 1) ^ (shortcutStep^[j] n % 2) * shortcutStep^[j] n) := by ring
      _ ≤ (2 ^ j * (∏ i ∈ range j, shortcutStep^[i + 1] n) *
            M ^ (∑ i ∈ range j, shortcutStep^[i] n % 2)) *
          (2 * shortcutStep^[j + 1] n * M ^ (shortcutStep^[j] n % 2)) :=
        Nat.mul_le_mul ih hs
      _ = _ := by ring

/-- **Product bound from the maximum.** A cycle `T^k n = n`, `n > 0`, all of whose points are
`≤ M` satisfies `(3 M + 1)^e ≤ 2^k M^e` with `e` its number of odd steps. -/
theorem pow_le_cycle {k n M : ℕ} (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (hM : ∀ i < k, shortcutStep^[i] n ≤ M) :
    (3 * M + 1) ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) ≤
      2 ^ k * M ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hM' : ∀ i, shortcutStep^[i] n ≤ M := by
    intro i
    have h := hM (i % k) (Nat.mod_lt _ hk)
    rwa [Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt shortcutStep k n from hc)] at h
  have hP : 0 < ∏ i ∈ range k, shortcutStep^[i] n := prod_pos fun i _ => iterate_pos hn i
  have hshift : ∏ i ∈ range k, shortcutStep^[i + 1] n = ∏ i ∈ range k, shortcutStep^[i] n := by
    have h1 := prod_range_succ (fun i => shortcutStep^[i] n) k
    have h2 := prod_range_succ' (fun i => shortcutStep^[i] n) k
    rw [h1, hc] at h2
    simp only [Function.iterate_zero, id] at h2
    exact (Nat.eq_of_mul_eq_mul_right hn (by simpa using h2)).symm
  have h := prod_ge n M hM' k
  rw [hshift] at h
  have e : 2 ^ k * (∏ i ∈ range k, shortcutStep^[i] n) * M ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)
      = (2 ^ k * M ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)) * ∏ i ∈ range k, shortcutStep^[i] n := by
    ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h hP

end CollatzConjecture.CycleProductBoundMax
