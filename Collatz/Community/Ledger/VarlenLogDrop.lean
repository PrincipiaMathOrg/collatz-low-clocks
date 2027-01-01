import Mathlib
import Collatz.Community.Ledger.VarlenGamma
import Collatz.Community.Ledger.VarlenSlope

/- Variable-length lookahead block, log-potential drop stage
(lean-f60de97913eb stage 4, source n-b6d4159c15). Stages 1-3 landed
VarlenGamma / VarlenSlope / VarlenLift. This file converts the slope
bound 3^A/2^S <= 2^(-(S/1.62 + 1/20)) plus an explicit additive-error
threshold into the per-block log-potential drop
log2 |m'| <= log2 |m| - S/1.62, which is exactly the hypothesis shape
consumed by VarlenGamma.total_block_length_le on the way to
L(m) <= 1.62 * log2 |m| + C'. Word existence per odd residue class
mod 2^26, the extraction table, and max |c| remain explicit
hypotheses / open stages (paper + finite check); nothing about actual
block words is proved here, and Gamma = 1.62 is NOT established
unconditionally. -/

namespace VarlenLogDrop

/-- The 1/20 exponent margin in VarlenSlope.slope_le_rpow is worth a
factor below 97/100: 2^(-1/20) < 97/100, since (97/100)^20 > 1/2. -/
theorem rpow_neg_twentieth_lt : (2 : ℝ) ^ (-(1 / 20 : ℝ)) < 97 / 100 := by
  by_contra h
  push_neg at h
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) <= 97 / 100) h 20
  have heq : ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ 20 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-(1 / 20 : ℝ)) * ((20 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [heq] at hpow
  norm_num at hpow

/-- Threshold form of the block contraction: if the additive error
bound `C / 256` is at most 3/100 of the target contraction
`2^(-(S/1.62)) * |m|`, then one block step contracts by the full
`2^(-(S/1.62))` factor. The slope margin 2^(-1/20) < 97/100 absorbs
the remaining 3/100. -/
theorem block_abs_le_rpow {A S : ℕ} (hS8 : 8 <= S) (hS25 : S <= 25)
    (h4 : 4 * A + 1 <= S) {m c C : ℝ} (hc : |c| <= C)
    (hthr : C / 256 <= (3 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m|) :
    |(3 : ℝ) ^ A * m + c| / (2 : ℝ) ^ S
      <= (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m| := by
  have hC0 : 0 <= C := le_trans (abs_nonneg c) hc
  have htarget_pos : (0 : ℝ) < (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hslope := VarlenSlope.slope_le_rpow hS8 hS25 h4
  have hsplit : (2 : ℝ) ^ (-((S : ℝ) / (162 / 100) + 1 / 20))
      = (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * (2 : ℝ) ^ (-(1 / 20 : ℝ)) := by
    rw [show -((S : ℝ) / (162 / 100) + 1 / 20)
        = -((S : ℝ) / (162 / 100)) + -(1 / 20 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hslope' : (3 : ℝ) ^ A / 2 ^ S
      <= (97 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) := by
    rw [hsplit] at hslope
    have h := mul_le_mul_of_nonneg_left rpow_neg_twentieth_lt.le
      htarget_pos.le
    linarith [hslope, h]
  have h256 : (256 : ℝ) <= (2 : ℝ) ^ S := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ <= (2 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) hS8
  have hcS : |c| / (2 : ℝ) ^ S <= C / 256 := by
    have hinv : ((2 : ℝ) ^ S)⁻¹ <= (256 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h256
    calc |c| / (2 : ℝ) ^ S = |c| * ((2 : ℝ) ^ S)⁻¹ := by ring
      _ <= C * ((2 : ℝ) ^ S)⁻¹ :=
          mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (by positivity))
      _ <= C * (256 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv hC0
      _ = C / 256 := by ring
  have haffine := VarlenGamma.affine_block_abs_le
    (m := m) (m' := ((3 : ℝ) ^ A * m + c) / (2 : ℝ) ^ S) (c := c)
    (A := A) (S := S) rfl
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)] at haffine
  have hmul : ((3 : ℝ) ^ A / (2 : ℝ) ^ S) * |m|
      <= ((97 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100)))) * |m| :=
    mul_le_mul_of_nonneg_right hslope' (abs_nonneg m)
  linarith [haffine, hmul, hcS, hthr]

/-- Per-block log-potential drop, in the exact hypothesis shape of
VarlenGamma.total_block_length_le: under the same threshold,
log2 |m'| <= log2 |m| - S / 1.62. -/
theorem block_logb_drop {A S : ℕ} (hS8 : 8 <= S) (hS25 : S <= 25)
    (h4 : 4 * A + 1 <= S) {m c C : ℝ} (hc : |c| <= C)
    (hthr : C / 256 <= (3 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m|)
    (hm : m ≠ 0) (hm' : (3 : ℝ) ^ A * m + c ≠ 0) :
    Real.logb 2 (|(3 : ℝ) ^ A * m + c| / (2 : ℝ) ^ S)
      <= Real.logb 2 |m| - (S : ℝ) / (162 / 100) := by
  have hbound := block_abs_le_rpow hS8 hS25 h4 hc hthr
  have hpos : (0 : ℝ) < |(3 : ℝ) ^ A * m + c| / (2 : ℝ) ^ S := by
    apply div_pos (abs_pos.mpr hm') (by positivity)
  have hposR : (0 : ℝ) < (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m| :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (abs_pos.mpr hm)
  have hle := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos hposR).mpr hbound
  have hlog : Real.logb 2 ((2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m|)
      = Real.logb 2 |m| - (S : ℝ) / (162 / 100) := by
    rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
        (abs_ne_zero.mpr hm),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  linarith [hle, hlog.le]

/-- Explicit sufficient size for the threshold: since S <= 25 gives
S / 1.62 < 16, the threshold hypothesis of block_abs_le_rpow /
block_logb_drop holds whenever |m| >= 9000 * C (for C >= 0). This is
the crude explicit scale at which the additive block error is
absorbed; sharper constants need the extracted max |c|. -/
theorem threshold_of_large {S : ℕ} (hS25 : S <= 25) {m C : ℝ}
    (hC0 : 0 <= C) (hm : 9000 * C <= |m|) :
    C / 256 <= (3 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m| := by
  have hS : (S : ℝ) <= 25 := by exact_mod_cast hS25
  have hrpow : (2 : ℝ) ^ (-16 : ℝ)
      <= (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hSnn : (0 : ℝ) <= S := by positivity
    linarith [hS, hSnn]
  have h16 : (2 : ℝ) ^ (-16 : ℝ) = 1 / 65536 := by
    rw [show (-16 : ℝ) = (-16 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  have hm0 : (0 : ℝ) <= |m| := abs_nonneg m
  have h := mul_le_mul_of_nonneg_right hrpow hm0
  rw [h16] at h
  have hscale : (3 / 100 : ℝ) * (1 / 65536 * |m|)
      <= (3 / 100) * ((2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m|) := by
    exact mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) <= 3 / 100)
  have hnum : C / 256 <= (3 / 100) * (1 / 65536 * |m|) := by
    linarith [hm, hC0]
  calc C / 256 <= (3 / 100) * (1 / 65536 * |m|) := hnum
    _ <= (3 / 100) * ((2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m|) := hscale
    _ = (3 / 100) * (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * |m| := by ring

/-- Assembled length bound: a chain of blocks each dropping the
log-potential by S_i / 1.62 (block_logb_drop) and ending at
nonnegative potential has total length at most 1.62 * log2 |m|.
The per-block drop and the base case are hypotheses; this is the
consumer packaging of VarlenGamma.total_block_length_le. -/
theorem total_length_le_of_drops {n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℝ} {m : ℝ}
    (hdrop : ∀ i < n, x (i + 1) <= x i - S i / (162 / 100))
    (hx0 : x 0 = Real.logb 2 |m|) (hxn : 0 <= x n) :
    ∑ i ∈ Finset.range n, S i <= 162 / 100 * Real.logb 2 |m| := by
  have h := VarlenGamma.total_block_length_le hdrop
  rw [hx0] at h
  linarith [h, hxn]

end VarlenLogDrop
