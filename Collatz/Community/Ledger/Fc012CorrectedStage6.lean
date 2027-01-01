import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage5
open Fc012CorrectedStage4 Fc012CorrectedStage5

/-! Fc012CorrectedStage6 for lean-b5a0e173fb47: corrected hid_le
assembly (consumer lean-0f0d6887cae1). For s >= 4, delta >= 2:
Epeak <= Fr U V (pair i = s+2) and Epeak <= Fs U V w (pair i = s),
U = (3/2)^(t+2), V = (3/2)^s, w = (1/2)^(s+2+delta). Both bounds
hold unconditionally in t; stage10 pair_upper_cases then selects
the branch giving Epeak <= 5/8 - 1/V. Equality is FALSE, not claimed.
Witness lower bound is the remaining stage. -/
namespace Fc012CorrectedStage6

open Fc012CorrectedStage1 Fc012CorrectedStage2 Fc012CorrectedStage3
  Fc012CorrectedStage4 Fc012CorrectedStage5

theorem Epeak_le_Fr {s delta t : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    Epeak s delta t
      ≤ Fr ((3 / 2 : ℝ) ^ (t + 2)) ((3 / 2 : ℝ) ^ s) := by
  have hsign := slope_signs_r (t := t) hs hd
  have hle := Epeak_le_pairAvg (i := s + 2)
    (by simp) hsign.1 hsign.2
  refine le_trans hle ?_
  unfold pairAvg
  rw [gapAlpha_r_acde, gapAlpha_r_deac, gapBeta_r_acde, gapBeta_r_deac]
  refine le_of_eq (pairAvg_r_eq_Fr ?_ ?_ ?_)
  · positivity
  · have h1 : gapAlpha s delta t (s + 2) 1
        - gapAlpha s delta t (s + 2) 0 ≠ 0 := by
      have := sub_pos.mpr (lt_trans hsign.1 hsign.2)
      exact ne_of_gt this
    rwa [gapAlpha_r_acde, gapAlpha_r_deac] at h1
  · have hU : (9 : ℝ) / 4 ≤ (3 / 2 : ℝ) ^ (t + 2) := by
      calc (9 : ℝ) / 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ (t + 2) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
    have hV : (81 : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ s := by
      calc (81 : ℝ) / 16 = (3 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ s :=
            pow_le_pow_right₀ (by norm_num) hs
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ s
        * (8 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          - 9 * (3 / 2 : ℝ) ^ s - 4) := by
      apply mul_pos (by positivity)
      nlinarith [hU, hV, pow_pos (by norm_num : (0 : ℝ) < 3 / 2) s]
    exact ne_of_gt hpos

theorem Epeak_le_Fs {s delta t : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    Epeak s delta t
      ≤ Fs ((3 / 2 : ℝ) ^ (t + 2)) ((3 / 2 : ℝ) ^ s)
          ((1 / 2 : ℝ) ^ (s + 2 + delta)) := by
  have hsign := slope_signs_s (t := t) hs hd
  have hle := Epeak_le_pairAvg (i := s)
    (by simp) hsign.1 hsign.2
  refine le_trans hle ?_
  unfold pairAvg
  rw [gapAlpha_s_acde, gapAlpha_s_deac, gapBeta_s_acde, gapBeta_s_deac]
  refine le_of_eq (pairAvg_s_eq_Fs ?_ ?_ ?_)
  · positivity
  · have h1 : gapAlpha s delta t s 1
        - gapAlpha s delta t s 0 ≠ 0 := by
      have := sub_pos.mpr (lt_trans hsign.1 hsign.2)
      exact ne_of_gt this
    rwa [gapAlpha_s_acde, gapAlpha_s_deac] at h1
  · have hU : (9 : ℝ) / 4 ≤ (3 / 2 : ℝ) ^ (t + 2) := by
      calc (9 : ℝ) / 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ (t + 2) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
    have hV : (81 : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ s := by
      calc (81 : ℝ) / 16 = (3 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ s :=
            pow_le_pow_right₀ (by norm_num) hs
    have hw : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2 + delta)
        ∧ (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ 1 / 256 := by
      constructor
      · positivity
      · calc (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ (1 / 2 : ℝ) ^ 8 := by
              apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
              omega
          _ = 1 / 256 := by norm_num
    have hneg : (3 / 2 : ℝ) ^ s
        * (5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            * (1 / 2 : ℝ) ^ (s + 2 + delta)
          - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
          + (3 / 2 : ℝ) ^ s
          - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1) < 0 := by
      have hUw : (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            * (1 / 2 : ℝ) ^ (s + 2 + delta)
          ≤ (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s / 256 := by
        have h : ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s)
              * (1 / 2 : ℝ) ^ (s + 2 + delta)
            ≤ ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s) * (1 / 256) :=
          mul_le_mul_of_nonneg_left hw.2
            (mul_nonneg
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (t + 2))
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) s))
        linarith [h]
      have hinner : 5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            * (1 / 2 : ℝ) ^ (s + 2 + delta)
          - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
          + (3 / 2 : ℝ) ^ s
          - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1 < 0 := by
        nlinarith [hU, hV, hw.1, hw.2, hUw,
          mul_pos (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) (t + 2))
            (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) s)]
      exact mul_neg_of_pos_of_neg (by positivity) hinner
    exact ne_of_lt hneg

end Fc012CorrectedStage6
