import Mathlib
import Collatz.Community.Ledger.RowZeroBallotRotationLower
import Collatz.Community.Ledger.RowZeroBallotBand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Entropy enclosure for Ryan Sandford’s ballot argument. The rational bounds below were formalized by a gpt-6.2-sol collaborator. -/
namespace CollatzConjecture.RowZeroBallotEntropyScale

open Real Finset

/-- Two rational bounds from truncating the logarithm's odd-power series. -/
private theorem logBounds (y : ℝ) (hy : 1 ≤ y) (n : ℕ) :
    let x := (y - 1) / (y + 1)
    let s := ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1)
    2 * s ≤ log y ∧ log y ≤ 2 * (s + x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  dsimp only
  set x := (y - 1) / (y + 1) with hx
  have hd : 0 < y + 1 := by linarith
  have h0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hy) hd.le
  have h1 : x < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have he : (1 + x) / (1 - x) = y := by
    rw [div_eq_iff (show 1 - x ≠ 0 by linarith), hx]
    field_simp
    ring
  have hlo := sum_range_le_log_div h0 h1 n
  have hhi := log_div_le_sum_range_add h0 h1 n
  rw [he] at hlo hhi
  constructor <;> linarith

private theorem log_inv_upper_p :
    (46056074 / 10^8 : ℝ) < log (1 / (630929756 / 10^9 : ℝ)) := by
  have h := (logBounds (1 / (630929756 / 10^9 : ℝ)) (by norm_num) 6).1
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_inv_upper_q :
    (99676827 / 10^8 : ℝ) < log (1 / (1 - 630929751 / 10^9 : ℝ)) := by
  have h := (logBounds (1 / (1 - 630929751 / 10^9 : ℝ)) (by norm_num) 11).1
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_scale_upper :
    log (1931813 / 10^6 : ℝ) < 65845895 / 10^8 := by
  have h := (logBounds (1931813 / 10^6 : ℝ) (by norm_num) 8).2
  norm_num [sum_range_succ] at h ⊢
  linarith only [h]

/-- The row-zero exponential scale is at least the rational scale used by the
finite convolution certificate. -/
theorem entropy_scale_lower :
    let p := log 2 / log 3
    (1931813 / 10^6 : ℝ) ≤ p ^ (-p) * (1 - p) ^ (-(1 - p)) := by
  dsimp only
  set p := log 2 / log 3 with hpdef
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h2l := log_two_gt_d9
  have h2u := log_two_lt_d9
  have h3l := log_three_gt_d9
  have h3u := log_three_lt_d9
  norm_num at h2l h2u h3l h3u
  have hpl : (630929751 / 10^9 : ℝ) < p := by
    rw [hpdef, lt_div_iff₀ h3]
    linarith
  have hpu : p < (630929756 / 10^9 : ℝ) := by
    rw [hpdef, div_lt_iff₀ h3]
    linarith
  have hp : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hlp : (46056074 / 10^8 : ℝ) ≤ -log p := by
    calc
      _ ≤ log (1 / (630929756 / 10^9 : ℝ)) := log_inv_upper_p.le
      _ ≤ log (1 / p) := log_le_log (by positivity) (one_div_le_one_div_of_le hp hpu.le)
      _ = -log p := by rw [one_div, log_inv]
  have hlq : (99676827 / 10^8 : ℝ) ≤ -log (1 - p) := by
    calc
      _ ≤ log (1 / (1 - 630929751 / 10^9 : ℝ)) := log_inv_upper_q.le
      _ ≤ log (1 / (1 - p)) :=
        log_le_log (by positivity) (one_div_le_one_div_of_le hq (by linarith))
      _ = -log (1 - p) := by rw [one_div, log_inv]
  have hpw : 0 < p ^ (-p) := rpow_pos_of_pos hp _
  have hqw : 0 < (1-p) ^ (-(1-p)) := rpow_pos_of_pos hq _
  apply (log_le_log_iff (by norm_num) (mul_pos hpw hqw)).mp
  rw [log_mul hpw.ne' hqw.ne', log_rpow hp, log_rpow hq]
  have hpm := mul_le_mul hpl.le hlp (by norm_num : (0 : ℝ) ≤ 46056074 / 10^8) hp.le
  have hqm := mul_le_mul (show (1 - 630929756 / 10^9 : ℝ) ≤ 1-p by linarith)
    hlq (by norm_num : (0 : ℝ) ≤ 99676827 / 10^8) hq.le
  nlinarith only [log_scale_upper, hpm, hqm]

#print axioms entropy_scale_lower

end CollatzConjecture.RowZeroBallotEntropyScale


namespace CollatzConjecture.RowZeroRotationLower
open Finset RowZeroBallotConvolution

/-- With the original explicit entropy scale and its lower bound discharged,
only the two upper-tail inequalities remain in the all-length ballot bound. -/
theorem inequality_of_upper_tails
    (tailA : ∀ n : ℕ, 1493 ≤ n → mass A ballotRho n ≤ (7/4)*rate n)
    (tailW : ∀ n : ℕ, 1493 ≤ n → mass W ballotRho n ≤ 750*rate n)
    (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L-15), A j * W (L-16-j)) ≤ 16 * M L := by
  have scale : (1931813/10^6 : ℝ) ≤ ballotRho := by
    rw [ballotRho_eq]
    exact RowZeroBallotEntropyScale.entropy_scale_lower
  exact RowZeroBallotBand.inequality_of_tails ballotRho scale tailA tailW lowerM L hL

#print axioms inequality_of_upper_tails
end CollatzConjecture.RowZeroRotationLower
