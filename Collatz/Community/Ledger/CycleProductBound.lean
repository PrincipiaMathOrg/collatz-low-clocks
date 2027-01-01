import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # The product bound for cycles

Along a shortcut orbit `x_i = T^i n`, `2 T x = x` on even `x` and `2 T x = 3 x + 1` on odd `x`.
If every `x_i` (`i < k`) is at least `m ≥ 1` then `(3 x + 1) m ≤ (3 m + 1) x`, and multiplying
over a cycle (`T^k n = n`) gives `2^k m^e ≤ (3 m + 1)^e`, where `e` is the number of odd steps
(`cycle_pow_le`).  Together with `3^e < 2^k` this pins `k / e` between `log 3 / log 2` and
`log (3 + 1/m) / log 2`. -/

namespace CollatzConjecture.CycleProductBound


open CollatzConjecture Finset

theorem step_le (x m : ℕ) (hm : m ≤ x) :
    2 * shortcutStep x * m ^ (x % 2) ≤ (3 * m + 1) ^ (x % 2) * x := by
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

theorem prod_le (n m : ℕ) (hm : ∀ i, m ≤ shortcutStep^[i] n) : ∀ j,
    2 ^ j * (∏ i ∈ range j, shortcutStep^[i + 1] n) *
        m ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) ≤
      (3 * m + 1) ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) *
        ∏ i ∈ range j, shortcutStep^[i] n
  | 0 => by simp
  | j + 1 => by
    have ih := prod_le n m hm j
    have hs := step_le (shortcutStep^[j] n) m (hm j)
    rw [← Function.iterate_succ_apply' shortcutStep j n] at hs
    simp only [prod_range_succ, sum_range_succ, pow_succ, pow_add]
    calc 2 ^ j * 2 * ((∏ i ∈ range j, shortcutStep^[i + 1] n) * shortcutStep^[j + 1] n) *
          (m ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) * m ^ (shortcutStep^[j] n % 2))
        = (2 ^ j * (∏ i ∈ range j, shortcutStep^[i + 1] n) *
            m ^ (∑ i ∈ range j, shortcutStep^[i] n % 2)) *
          (2 * shortcutStep^[j + 1] n * m ^ (shortcutStep^[j] n % 2)) := by ring
      _ ≤ ((3 * m + 1) ^ (∑ i ∈ range j, shortcutStep^[i] n % 2) *
            ∏ i ∈ range j, shortcutStep^[i] n) *
          ((3 * m + 1) ^ (shortcutStep^[j] n % 2) * shortcutStep^[j] n) :=
        Nat.mul_le_mul ih hs
      _ = _ := by ring

/-- **Product bound.** A cycle `T^k n = n` all of whose points are `≥ m ≥ 1` satisfies
`2^k m^e ≤ (3 m + 1)^e` with `e` its number of odd steps. -/
theorem cycle_pow_le {k n m : ℕ} (hm1 : 1 ≤ m) (hc : shortcutStep^[k] n = n)
    (hm : ∀ i < k, m ≤ shortcutStep^[i] n) :
    2 ^ k * m ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) ≤
      (3 * m + 1) ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hm' : ∀ i, m ≤ shortcutStep^[i] n := by
    intro i
    have h := hm (i % k) (Nat.mod_lt _ hk)
    rwa [Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt shortcutStep k n from hc)] at h
  have hP : 0 < ∏ i ∈ range k, shortcutStep^[i] n :=
    prod_pos fun i _ => lt_of_lt_of_le hm1 (hm' i)
  have hshift : ∏ i ∈ range k, shortcutStep^[i + 1] n = ∏ i ∈ range k, shortcutStep^[i] n := by
    have h1 := prod_range_succ (fun i => shortcutStep^[i] n) k
    have h2 := prod_range_succ' (fun i => shortcutStep^[i] n) k
    rw [h1, hc] at h2
    simp only [Function.iterate_zero, id] at h2
    exact (Nat.eq_of_mul_eq_mul_right (lt_of_lt_of_le hm1 (hm' 0)) (by simpa using h2)).symm
  have h := prod_le n m hm' k
  rw [hshift] at h
  have e : 2 ^ k * (∏ i ∈ range k, shortcutStep^[i] n) * m ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)
      = (2 ^ k * m ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)) * ∏ i ∈ range k, shortcutStep^[i] n := by
    ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h hP

end CollatzConjecture.CycleProductBound
