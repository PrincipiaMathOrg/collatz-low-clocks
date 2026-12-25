import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage7

/-! Fc012CorrectedStage8 for lean-b5a0e173fb47: witness lower bound,
DEAC order (o = 1). At delta = 2, t = 2s, c0 = 1/V^2, V = (3/2)^s,
U = (3/2)^(2s+2) = (9/4)V^2: gap = 5/8 - 1/V - c0/4 - 2Wc0
- (1-Yi)c0/V - 4XiYi/V + (positive terms), each negative term
>= -1/V in magnitude, so gap >= 5/8 - 4/V for i <= s+2.
Exact decomposition verified in audit (deficit*V <= 1.003 at s=16).
EACD and ACDE i <= s+1 remain. E sandwich/Gamma NOT established. -/
namespace Fc012CorrectedStage8

open Fc012CorrectedStage1

theorem gap_deac_at_c0_ge {s i : ℕ} (hi : i ≤ s + 2) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
      ≤ gap s 2 (2 * s) i 1 (1 / ((3 / 2 : ℝ) ^ s) ^ 2) := by
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set U : ℝ := (3 / 2 : ℝ) ^ (2 * s + 2) with hUdef
  set W : ℝ := U / 2 ^ (s + 4) with hWdef
  set Xi : ℝ := 1 / 2 ^ (s + 2 - i) with hXidef
  set Yi : ℝ := 1 / 2 ^ (i + 2) with hYidef
  set p : ℝ := (3 / 2 : ℝ) ^ i / V with hpdef
  have hV : (0 : ℝ) < V := by positivity
  have hV1 : (1 : ℝ) ≤ V := by
    rw [hVdef]
    exact one_le_pow₀ (by norm_num)
  have hU : U = 9 / 4 * V ^ 2 := by
    rw [hUdef, hVdef, pow_add, show 2 * s = s * 2 from by ring, pow_mul]
    norm_num
    ring
  have hXi : 0 < Xi ∧ Xi ≤ 1 :=
    ⟨by rw [hXidef]; positivity,
     by rw [hXidef, div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)⟩
  have hYi : 0 < Yi ∧ Yi ≤ 1 :=
    ⟨by rw [hYidef]; positivity,
     by rw [hYidef, div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)⟩
  have hp : 0 < p := by positivity
  have hXiYi : Xi * Yi = 1 / 2 ^ (s + 4) := by
    rw [hXidef, hYidef, div_mul_div_comm, one_mul, ← pow_add,
      show s + 2 - i + (i + 2) = s + 4 from by omega]
  have hgap : gap s 2 (2 * s) i 1 (1 / V ^ 2)
      = 5 / 8 - 1 / V - 1 / (4 * V ^ 2) - 2 * W / V ^ 2
        - (1 - Yi) / V ^ 3 - 4 * (Xi * Yi) / V
        + Xi * Yi * p / V ^ 2 + 2 * Xi * Yi * p + 2 * Yi / V := by
    have hAlpha : gapAlpha s 2 (2 * s) i 1
        = (2 * U - 1) / 4 - 2 * W + Xi * Yi * p - (1 - Yi) / V := rfl
    have hBeta : gapBeta s 2 (2 * s) i 1
        = -1 / 2 - 1 / V + 2 * Xi * Yi * p + (2 * Yi - 4 * Xi * Yi) / V := rfl
    have hVne : V ≠ 0 := ne_of_gt hV
    unfold gap
    rw [hAlpha, hBeta, hU]
    field_simp
    ring
  rw [hgap]
  have hWc : 2 * W / V ^ 2 ≤ 1 / V := by
    have heq : 2 * W / V ^ 2 = 9 / 2 ^ (s + 5) := by
      rw [hWdef, hU]
      field_simp
      rw [pow_add]
      ring
    rw [heq, div_le_div_iff₀ (by positivity) hV]
    have h1 : V ≤ 2 ^ s := by
      rw [hVdef]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have h2 : (2 : ℝ) ^ (s + 5) = 32 * 2 ^ s := by
      rw [pow_add]; norm_num; ring
    rw [h2]
    nlinarith [h1, pow_pos (by norm_num : (0 : ℝ) < 2) s]
  have hc1 : 1 / (4 * V ^ 2) ≤ 1 / (4 * V) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hV, hV1]
  have hc2 : (1 - Yi) / V ^ 3 ≤ 1 / V := by
    rw [div_le_div_iff₀ (by positivity) hV]
    nlinarith [hV, hV1, hYi.1, hYi.2]
  have hc3 : 4 * (Xi * Yi) / V ≤ 1 / (4 * V) := by
    rw [hXiYi]
    have h16 : (16 : ℝ) ≤ 2 ^ (s + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (s + 4) := by
            apply pow_le_pow_right₀ (by norm_num); omega
    have h1 : (4 : ℝ) / 2 ^ (s + 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [h16]
    have heq : 4 * (1 / 2 ^ (s + 4) : ℝ) / V
        = (4 / 2 ^ (s + 4)) / V := by ring
    rw [heq, div_le_div_iff₀ hV (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 4 * V), hV]
  have hpos1 : (0 : ℝ) ≤ Xi * Yi * p / V ^ 2 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2 * Xi * Yi * p := by positivity
  have hpos3 : (0 : ℝ) ≤ 2 * Yi / V := by positivity
  have hq : (1 : ℝ) / (4 * V) = 1 / 4 * (1 / V) := by
    rw [one_div, one_div, mul_inv]
    ring
  have hVinv : (0 : ℝ) < 1 / V := by positivity
  calc 5 / 8 - 4 / V
      ≤ 5 / 8 - 1 / V
          - (1 / (4 * V) + 1 / V + 1 / V + 1 / (4 * V)) := by
        rw [hq]
        have h4V : (4 : ℝ) / V = 4 * (1 / V) := by ring
        rw [h4V]
        linarith only [hVinv]
    _ ≤ 5 / 8 - 1 / V - 1 / (4 * V ^ 2) - 2 * W / V ^ 2
          - (1 - Yi) / V ^ 3 - 4 * (Xi * Yi) / V
          + Xi * Yi * p / V ^ 2 + 2 * Xi * Yi * p
          + 2 * Yi / V := by
        linarith only [hc1, hc2, hc3, hWc, hpos1, hpos2, hpos3]

end Fc012CorrectedStage8
