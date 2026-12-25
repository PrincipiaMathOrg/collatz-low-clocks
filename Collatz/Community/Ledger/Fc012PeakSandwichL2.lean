import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichUniform

/-! Fc012PeakSandwichL2: squared-gap summability and tsum bound.
Conditional on Stage1 Epeak; Gamma/concrete NOT established.
Collatz not proved. -/
namespace Fc012PeakSandwichL2

open Fc012CorrectedStage1 Filter Topology

theorem gap_sq_le {s : ℕ} (hs : 16 ≤ s) :
    ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) ^ 2 ≤ 16 * (4 / 9 : ℝ) ^ s := by
  have hgap := Fc012PeakSandwichTail.gap_nonneg_le hs
  have hsq : ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) ^ 2
      ≤ (4 * (2 / 3 : ℝ) ^ s) ^ 2 :=
    pow_le_pow_left₀ hgap.1 hgap.2 2
  have heq : (4 * (2 / 3 : ℝ) ^ s) ^ 2 = 16 * (4 / 9 : ℝ) ^ s := by
    have hbase : ((2 / 3 : ℝ) ^ 2) = 4 / 9 := by norm_num
    rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, hbase]
    norm_num
  linarith [hsq, heq.le]

theorem shifted_gap_sq_summable_of_ge {N : ℕ} (hN : 16 ≤ N) :
    Summable (fun n : ℕ =>
      ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) ^ 2) := by
  have hgeo : Summable (fun n : ℕ => (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n) :=
    Summable.mul_left (16 * (4 / 9 : ℝ) ^ N)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded hgeo (fun n => ?_)
  have hs : 16 ≤ n + N := by omega
  have heq : (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n
      = 16 * (4 / 9 : ℝ) ^ (n + N) := by
    rw [pow_add]; ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact gap_sq_le hs

theorem shifted_tsum_gap_sq_le_of_ge {N : ℕ} (hN : 16 ≤ N) :
    ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) ^ 2
      ≤ (144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N := by
  have hgeo : Summable (fun n : ℕ => (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n) :=
    Summable.mul_left (16 * (4 / 9 : ℝ) ^ N)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hle : ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) ^ 2
      ≤ ∑' n : ℕ, (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n := by
    have hpoint : ∀ n : ℕ, ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) ^ 2
        ≤ (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n := by
      intro n
      have hs : 16 ≤ n + N := by omega
      have heq : (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n
          = 16 * (4 / 9 : ℝ) ^ (n + N) := by
        rw [pow_add]; ring
      rw [heq]
      exact gap_sq_le hs
    refine Summable.tsum_le_of_sum_le (shifted_gap_sq_summable_of_ge hN) (fun s => ?_)
    refine le_trans (Finset.sum_le_sum (fun n _ => hpoint n)) ?_
    exact Summable.sum_le_tsum s (fun n _ => by positivity) hgeo
  have htsum : ∑' n : ℕ, (16 * (4 / 9 : ℝ) ^ N) * (4 / 9 : ℝ) ^ n
      = (144 / 5 : ℝ) * (4 / 9 : ℝ) ^ N := by
    have hInv : (1 - (4 / 9 : ℝ))⁻¹ = 9 / 5 := by norm_num
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hInv]
    ring
  linarith [hle, htsum.le]

theorem shifted_tsum_gap_sq_numeric :
    ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16))) ^ 2
      < 1 / 1000 := by
  have h := shifted_tsum_gap_sq_le_of_ge (le_refl 16)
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

end Fc012PeakSandwichL2
