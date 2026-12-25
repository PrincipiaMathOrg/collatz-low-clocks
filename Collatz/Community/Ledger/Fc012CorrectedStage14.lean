import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage13
open Fc012CorrectedStage13

/-! Fc012CorrectedStage14 for lean-b5a0e173fb47 / lean-0f0d6887cae1:
general-t upper bound. Branch U >= 3V/2: stage13 Fr_le.
Branch U < 3V/2: Fs <= 1/8 <= 5/8 - 1/V under V >= 5,
U >= 9/4, 0 < w <= 1/256, V*w <= 1/32 (so U*w < 3/64);
denominator V*(5UVw-2UV-Vw+V-4w+1) < 0 and
N - D/8 >= 0 by the grouped terms UV^2(1/4-3Uw) etc.
Hence s >= 4, delta >= 2, any t: Epeak s delta t <= 5/8 - 1/V.
Equality hid FALSE, not claimed; Gamma NOT established. -/
namespace Fc012CorrectedStage14

open Fc012CorrectedStage1 Fc012CorrectedStage3 Fc012CorrectedStage6
  Fc012CorrectedStage13

theorem Fs_le {U V w : ℝ} (hV : 5 ≤ V) (hU : 9 / 4 ≤ U)
    (hU2 : U < 3 * V / 2) (hw : 0 < w) (hw2 : w ≤ 1 / 256)
    (hVw : V * w ≤ 1 / 32) :
    Fs U V w ≤ 5 / 8 - 1 / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hU0 : (0 : ℝ) < U := by linarith
  have hUw : U * w < 3 / 64 := by
    have h1 : U * w < 3 * V / 2 * w := mul_lt_mul_of_pos_right hU2 hw
    nlinarith [h1, hVw]
  have hden : V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) < 0 := by
    have h1 : (9 / 4 : ℝ) * V ≤ U * V :=
      mul_le_mul_of_nonneg_right hU hV0.le
    have h2 : U * V * w ≤ U * V / 256 := by
      have hmul : U * V * w ≤ U * V * (1 / 256) :=
        mul_le_mul_of_nonneg_left hw2 (mul_pos hU0 hV0).le
      nlinarith [hmul]
    nlinarith [h1, h2, hV, hVw, hw, hw2, mul_pos hU0 hV0]
  have hFs : Fs U V w ≤ 1 / 8 := by
    unfold Fs
    rw [div_le_iff_of_neg hden]
    have g1 : (0 : ℝ) ≤ (1 - 12 * (U * w)) * (U * V ^ 2) :=
      mul_nonneg (by nlinarith [hUw]) (by positivity)
    have g2 : (0 : ℝ) ≤ (1 - 256 * w) * (U * V * w) :=
      mul_nonneg (by nlinarith [hw2]) (by positivity)
    have g3 : (0 : ℝ) ≤ U * V := by positivity
    nlinarith [g1, g2, g3, hV, hU, hw, hw2, hVw, hUw,
      mul_pos hU0 hV0, sq_nonneg V, mul_nonneg hV0.le hw.le]
  have h1V : 1 / V ≤ 1 / 5 := by
    apply one_div_le_one_div_of_le (by norm_num) hV
  linarith [hFs, h1V]

theorem Epeak_le {s delta t : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    Epeak s delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s := by
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set U : ℝ := (3 / 2 : ℝ) ^ (t + 2) with hUdef
  have hV5 : (5 : ℝ) ≤ V := by
    calc (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ V := pow_le_pow_right₀ (by norm_num) hs
  by_cases hbranch : 3 * V / 2 ≤ U
  · exact le_trans (Epeak_le_Fr hs hd) (Fr_le hV5 hbranch)
  · refine le_trans (Epeak_le_Fs hs hd) ?_
    apply Fs_le hV5 _ (lt_of_not_ge hbranch)
    · positivity
    · calc (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ (1 / 2 : ℝ) ^ 8 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 256 := by norm_num
    · have heq : V * (1 / 2 : ℝ) ^ (s + 2 + delta)
          = (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 + delta) := by
        rw [hVdef, show s + 2 + delta = s + (2 + delta) from by ring,
          pow_add, ← mul_assoc, ← mul_pow,
          show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 from by norm_num]
      rw [heq]
      calc (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 + delta)
          ≤ (3 / 4 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 4 := by
            apply mul_le_mul
            · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
            · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by omega)
            · positivity
            · positivity
        _ ≤ 1 / 32 := by norm_num
    · calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ U := pow_le_pow_right₀ (by norm_num) (by omega)

end Fc012CorrectedStage14
