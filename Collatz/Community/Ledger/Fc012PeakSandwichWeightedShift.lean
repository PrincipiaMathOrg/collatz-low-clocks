import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichWeighted

/-! Fc012PeakSandwichWeightedShift backup draft, do-not-submit until
Weighted landed, delegated and taken. Weight (n+1) first-moment gap
tsum via Weighted + Uniform shifted gap tsum.
Abstract/conditional; Gamma/concrete NOT established.
Collatz not proved. -/
namespace Fc012PeakSandwichWeightedShift

open Fc012CorrectedStage1 Filter Topology

theorem weighted_shift_summable_of_ge {N : ℕ} (hN : 16 ≤ N) :
    Summable (fun n : ℕ =>
      ((n : ℝ) + 1) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))) := by
  have h := (Fc012PeakSandwichWeighted.weighted_summable_of_ge hN).add
    (Fc012PeakSandwichUniform.shifted_gap_summable_of_ge hN)
  refine h.congr (fun n => ?_)
  ring

theorem weighted_shift_tsum_le_of_ge {N : ℕ} (hN : 16 ≤ N) :
    ∑' n : ℕ, ((n : ℝ) + 1) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ 140 * (2 / 3 : ℝ) ^ N := by
  have hsplit : (∑' n : ℕ,
        ((n : ℝ) + 1) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))))
      = (∑' n : ℕ, (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))))
        + ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) := by
    have hsum := ((Fc012PeakSandwichWeighted.weighted_summable_of_ge hN).hasSum).add
      ((Fc012PeakSandwichUniform.shifted_gap_summable_of_ge hN).hasSum)
    rw [← hsum.tsum_eq]
    refine tsum_congr (fun n => ?_)
    ring
  have h1 := Fc012PeakSandwichWeighted.weighted_tsum_le_of_ge hN
  have h2 := Fc012PeakSandwichUniform.shifted_tsum_gap_le_of_ge hN
  linarith [hsplit.le, h1, h2]

theorem weighted_shift_tsum_numeric :
    ∑' n : ℕ, ((n : ℝ) + 1) * ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))
      < 1 / 4 := by
  have h := weighted_shift_tsum_le_of_ge (le_refl 16)
  have h8 : (2 / 3 : ℝ) ^ 8 < 391 / 10000 := by norm_num
  have h16 : (2 / 3 : ℝ) ^ 16 < (391 / 10000 : ℝ) ^ 2 := by
    have heq : (2 / 3 : ℝ) ^ 16 = ((2 / 3 : ℝ) ^ 8) ^ 2 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h8 (by positivity) (by norm_num)
  have hnum : 140 * (2 / 3 : ℝ) ^ 16 < 1 / 4 := by
    have hsq : (391 / 10000 : ℝ) ^ 2 = 152881 / 100000000 := by norm_num
    linarith [h16, hsq]
  linarith [h, hnum]

theorem weighted_shift_finset_sum_le_of_ge {N : ℕ} (hN : 16 ≤ N)
    (s : Finset ℕ) :
    ∑ n ∈ s, ((n : ℝ) + 1) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ 140 * (2 / 3 : ℝ) ^ N := by
  refine le_trans ?_ (weighted_shift_tsum_le_of_ge hN)
  refine Summable.sum_le_tsum s (fun n _ => ?_)
    (weighted_shift_summable_of_ge hN)
  have hs : 16 ≤ n + N := by omega
  have hgap := Fc012PeakSandwichTail.gap_nonneg_le hs
  exact mul_nonneg (by positivity) hgap.1

end Fc012PeakSandwichWeightedShift
