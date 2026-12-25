import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichL2

/-! Fc012PeakSandwichVariance backup draft, do-not-submit until
delegated and taken. Window variance of the gap bounded by L2 tsum.
Abstract/conditional; Gamma/concrete NOT established.
Collatz not proved. -/
namespace Fc012PeakSandwichVariance

open Fc012CorrectedStage1

theorem window_variance_le {N k : ℕ} (hN : 16 ≤ N) (hk : 0 < k) :
    (∑ n ∈ Finset.range k,
        (((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
          - (∑ m ∈ Finset.range k,
              ((5 / 8 : ℝ) - Epeak (m + N) 2 (2 * (m + N)))) / k) ^ 2)
      ≤ (144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N := by
  set g : ℕ → ℝ := fun n => (5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)) with hg
  set S : ℝ := ∑ n ∈ Finset.range k, g n with hS
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hident : (∑ n ∈ Finset.range k, (g n - S / k) ^ 2)
      = (∑ n ∈ Finset.range k, g n ^ 2) - S ^ 2 / k := by
    rw [Finset.sum_congr rfl (g := fun n => g n ^ 2 - 2 * (S / k) * g n + (S / k) ^ 2)
      (fun n _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid : ∑ n ∈ Finset.range k, 2 * (S / k) * g n = 2 * S ^ 2 / k := by
      rw [← Finset.mul_sum, ← hS]
      field_simp
    have hconst : ∑ n ∈ Finset.range k, (S / k) ^ 2 = S ^ 2 / k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [hmid, hconst]
    ring
  have hvar_le : (∑ n ∈ Finset.range k, (g n - S / k) ^ 2)
      ≤ ∑ n ∈ Finset.range k, g n ^ 2 := by
    rw [hident]
    have hnonneg : (0 : ℝ) ≤ S ^ 2 / k :=
      div_nonneg (sq_nonneg S) hkR.le
    linarith
  refine le_trans hvar_le ?_
  refine le_trans (Summable.sum_le_tsum (Finset.range k)
    (fun n _ => sq_nonneg _)
    (Fc012PeakSandwichL2.shifted_gap_sq_summable_of_ge hN)) ?_
  exact Fc012PeakSandwichL2.shifted_tsum_gap_sq_le_of_ge hN

theorem window_variance_numeric {k : ℕ} (hk : 0 < k) :
    (∑ n ∈ Finset.range k,
        (((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))
          - (∑ m ∈ Finset.range k,
              ((5 / 8 : ℝ) - Epeak (m + 16) 2 (2 * (m + 16)))) / k) ^ 2)
      < 1 / 1000 := by
  have h := window_variance_le (le_refl 16) hk
  have h4 : (4 / 9 : ℝ) ^ 4 < 1 / 25 := by norm_num
  have h16 : (4 / 9 : ℝ) ^ 16 < (1 / 25 : ℝ) ^ 4 := by
    have heq : (4 / 9 : ℝ) ^ 16 = ((4 / 9 : ℝ) ^ 4) ^ 4 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have hnum : (144 / 5 : ℝ) * (4 / 9 : ℝ) ^ 16 < 1 / 1000 := by
    have h25 : (1 / 25 : ℝ) ^ 4 = 1 / 390625 := by norm_num
    linarith [h16, h25]
  linarith [h, hnum]

end Fc012PeakSandwichVariance
