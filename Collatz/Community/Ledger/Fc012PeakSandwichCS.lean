import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichL2

/-! Fc012PeakSandwichCS backup draft, do-not-submit until L2 landed
and this is delegated+taken. Finite-window Cauchy-Schwarz from
squared-gap bound. Abstract/conditional; Gamma/concrete NOT
established. Collatz not proved. -/
namespace Fc012PeakSandwichCS

open Fc012CorrectedStage1

theorem window_sum_sq_le {N k : ℕ} (hN : 16 ≤ N) :
    (∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))) ^ 2
      ≤ k * ((144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun _ : ℕ => (1 : ℝ))
    (fun n : ℕ => (5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hcs
  refine le_trans hcs ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (Summable.sum_le_tsum (Finset.range k)
    (fun n _ => sq_nonneg _)
    (Fc012PeakSandwichL2.shifted_gap_sq_summable_of_ge hN)) ?_
  exact Fc012PeakSandwichL2.shifted_tsum_gap_sq_le_of_ge hN

theorem window_mean_sq_le {N k : ℕ} (hN : 16 ≤ N) (hk : 0 < k) :
    ((∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))) / k) ^ 2
      ≤ ((144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := window_sum_sq_le hN (k := k)
  rw [div_pow]
  have h2 : ((144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N) / k
      = (k * ((144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N)) / (k : ℝ) ^ 2 := by
    field_simp
  rw [h2, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem window_mean_sq_numeric {k : ℕ} (hk : 0 < k) :
    ((∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))) / k) ^ 2
      ≤ (1 / 1000 : ℝ) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_trans (window_mean_sq_le (le_refl 16) hk) ?_
  have h4 : (4 / 9 : ℝ) ^ 4 < 1 / 25 := by norm_num
  have h16 : (4 / 9 : ℝ) ^ 16 < (1 / 25 : ℝ) ^ 4 := by
    have heq : (4 / 9 : ℝ) ^ 16 = ((4 / 9 : ℝ) ^ 4) ^ 4 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have hnum : (144 / 5 : ℝ) * (4 / 9 : ℝ) ^ 16 ≤ 1 / 1000 := by
    have h25 : (1 / 25 : ℝ) ^ 4 = 1 / 390625 := by norm_num
    linarith [h16, h25]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (by positivity)

end Fc012PeakSandwichCS
