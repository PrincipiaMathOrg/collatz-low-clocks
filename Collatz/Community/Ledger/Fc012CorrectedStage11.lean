import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage10

/-! Fc012CorrectedStage11 for lean-b5a0e173fb47: ACDE witness bound
gap >= 5/8 - 4/V at delta=2, t=2s, c0=1/V^2, s>=16, i<=s+1
(i=s+2 is stage7 exact). Identity gap = -31/8 + 2p + 2(1-Xi)YiU
- 1/(4V^2) - W/V^2 + (9/4)Yi + p/V^2 - 3/V, p=(3/2)^i/V.
Main 2p+2(1-Xi)YiU >= 9/2: i=s+1 gives 3+(9/32)(9/8)^s,
i<=s gives term>=(27/32)(9/8)^s, (9/8)^s>=6. Small negatives
<=4/V. Assembly stage12. E sandwich/Gamma NOT established. -/
namespace Fc012CorrectedStage11

open Fc012CorrectedStage1

theorem gap_acde_at_c0_ge {s i : ℕ} (hs : 16 ≤ s) (hi : i ≤ s + 1) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
      ≤ gap s 2 (2 * s) i 0 (1 / ((3 / 2 : ℝ) ^ s) ^ 2) := by
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set U : ℝ := (3 / 2 : ℝ) ^ (2 * s + 2) with hUdef
  have hV : (0 : ℝ) < V := by positivity
  have hVne : V ≠ 0 := ne_of_gt hV
  have hV1 : (1 : ℝ) ≤ V := by
    rw [hVdef]; exact one_le_pow₀ (by norm_num)
  have hU : U = 9 / 4 * V ^ 2 := by
    rw [hUdef, hVdef, pow_add, show 2 * s = s * 2 from by ring, pow_mul]
    norm_num; ring
  have h98 : (6 : ℝ) ≤ (9 / 8 : ℝ) ^ s := by
    calc (6 : ℝ) ≤ (9 / 8 : ℝ) ^ 16 := by norm_num
      _ ≤ (9 / 8 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hgap : gap s 2 (2 * s) i 0 (1 / V ^ 2)
      = -31 / 8 + 2 * ((3 / 2 : ℝ) ^ i / V)
        + 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2)) * U
        - 1 / (4 * V ^ 2) - (U / 2 ^ (s + 4)) / V ^ 2
        + 9 / 4 * (1 / 2 ^ (i + 2))
        + ((3 / 2 : ℝ) ^ i / V) / V ^ 2 - 3 / V := by
    have hAlpha : gapAlpha s 2 (2 * s) i 0
        = -(6 * U + 1) / 4 - U / 2 ^ (s + 4)
          + (1 / 2 ^ (i + 2)) * U + (3 / 2 : ℝ) ^ i / V := rfl
    have hBeta : gapBeta s 2 (2 * s) i 0
        = 2 * ((3 / 2 : ℝ) ^ i / V) - 1 / 2
          + 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2)) * U
          - 3 / V := rfl
    have hVne : V ≠ 0 := ne_of_gt hV
    unfold gap
    rw [hAlpha, hBeta, hU]
    field_simp [hVne]
    ring
  rw [hgap]
  have hsmall : 1 / (4 * V ^ 2) + (U / 2 ^ (s + 4)) / V ^ 2 ≤ 1 / V := by
    have hW : (U / 2 ^ (s + 4)) / V ^ 2 = 9 / (4 * 2 ^ (s + 4)) := by
      rw [hU]; field_simp [hVne]
    have h1 : (1 : ℝ) / (4 * V ^ 2) ≤ 1 / (2 * V) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hV, hV1]
    have h2 : (U / 2 ^ (s + 4)) / V ^ 2 ≤ 1 / (2 * V) := by
      rw [hW, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : V ≤ 2 ^ s := by
        rw [hVdef]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
      have h4 : (2 : ℝ) ^ (s + 4) = 16 * 2 ^ s := by
        rw [pow_add]; norm_num; ring
      rw [h4]
      nlinarith [h3, pow_pos (by norm_num : (0 : ℝ) < 2) s]
    have heq : (1 : ℝ) / (2 * V) + 1 / (2 * V) = 1 / V := by
      field_simp [hVne]; ring
    linarith
  have hpos1 : (0 : ℝ) ≤ 9 / 4 * (1 / 2 ^ (i + 2)) := by positivity
  have hpos2 : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ i / V) / V ^ 2 := by positivity
  have hmain : (9 : ℝ) / 2 ≤ 2 * ((3 / 2 : ℝ) ^ i / V)
      + 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2)) * U := by
    by_cases hi1 : i = s + 1
    · subst hi1
      have hp : (3 / 2 : ℝ) ^ (s + 1) / V = 3 / 2 := by
        rw [hVdef, pow_succ]
        field_simp [pow_ne_zero s (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
      have hXi : (1 : ℝ) / 2 ^ (s + 2 - (s + 1)) = 1 / 2 := by norm_num
      rw [hp, hXi]
      have hterm : 2 * (1 - 1 / 2 : ℝ) * (1 / 2 ^ (s + 1 + 2)) * U
          = 9 / 32 * (9 / 8 : ℝ) ^ s := by
        rw [hU, hVdef]
        have hVs : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
          rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
        rw [hVs, show (9 / 4 : ℝ) ^ s = 2 ^ s * (9 / 8 : ℝ) ^ s from by
          rw [← mul_pow]; norm_num]
        rw [show (2 : ℝ) ^ (s + 1 + 2) = 8 * 2 ^ s from by
          rw [pow_add]; norm_num; ring]
        field_simp [pow_ne_zero s (show (2 : ℝ) ≠ 0 by norm_num)]
        ring
      rw [hterm]
      nlinarith [h98]
    · have hi0 : i ≤ s := by omega
      have hp : (0 : ℝ) ≤ 2 * ((3 / 2 : ℝ) ^ i / V) := by positivity
      have hterm : 27 / 32 * (9 / 8 : ℝ) ^ s
          ≤ 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2)) * U := by
        have hXi : (1 : ℝ) / 2 ^ (s + 2 - i) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ^ 2 ≤ 2 ^ (s + 2 - i) := by
            apply pow_le_pow_right₀ (by norm_num); omega
          nlinarith [this]
        have hYi : (1 : ℝ) / 2 ^ (s + 2) ≤ 1 / 2 ^ (i + 2) := by
          apply one_div_le_one_div_of_le (by positivity)
          apply pow_le_pow_right₀ (by norm_num); omega
        rw [hU, hVdef]
        have hVs : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
          rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
        rw [hVs, show (9 / 4 : ℝ) ^ s = 2 ^ s * (9 / 8 : ℝ) ^ s from by
          rw [← mul_pow]; norm_num]
        have h2s : (0 : ℝ) < 2 ^ s := by positivity
        have hYi' : (1 : ℝ) / 2 ^ (s + 2) = 1 / (4 * 2 ^ s) := by
          rw [pow_add]; norm_num; ring
        rw [hYi'] at hYi
        have h98pos : (0 : ℝ) < (9 / 8 : ℝ) ^ s := by positivity
        have hprod : (3 / 4 : ℝ) * (1 / (4 * 2 ^ s))
            ≤ (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2)) :=
          mul_le_mul (by linarith only [hXi]) hYi (by positivity)
            (by linarith only [hXi])
        have hmul := mul_le_mul_of_nonneg_right hprod
          (show (0 : ℝ) ≤ 9 / 2 * (2 ^ s * (9 / 8 : ℝ) ^ s) by positivity)
        have heqL : 27 / 32 * (9 / 8 : ℝ) ^ s
            = (3 / 4) * (1 / (4 * 2 ^ s))
              * (9 / 2 * (2 ^ s * (9 / 8 : ℝ) ^ s)) := by
          field_simp [pow_ne_zero s (show (2 : ℝ) ≠ 0 by norm_num)]
          ring
        have heqR : 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2))
              * (9 / 4 * (2 ^ s * (9 / 8 : ℝ) ^ s))
            = (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2))
              * (9 / 2 * (2 ^ s * (9 / 8 : ℝ) ^ s)) := by ring
        rw [heqL, heqR]
        exact hmul
      nlinarith [hp, hterm, h98]
  have hsum := add_le_add
    (add_le_add (add_le_add (add_le_add hmain (neg_le_neg hsmall)) hpos1)
      hpos2)
    (le_refl (-31 / 8 - 3 / V : ℝ))
  convert hsum using 1 <;> ring

end Fc012CorrectedStage11
