import Mathlib

/-! Fc012FsBound stage3.
Abstract F_s upper bound for lean-0f0d6887cae1 item (2), case U < 3V/2.
Hypotheses abstract the s>=4, delta>=2 relations V=(3/2)^s,
U=(3/2)^(t+2), w=2^(-s-2-delta): V>=81/16, U>=1, w<=1/256,
V*w=(3/4)^s/16<=81/4096. E_peak identification NOT established. -/

namespace Fc012FsBound

theorem pairF_s_upper {U V w : ℝ} (hV : 81 / 16 ≤ V) (hU : 1 ≤ U)
    (hUV : U < 3 * V / 2) (hw0 : 0 < w) (hw : w ≤ 1 / 256)
    (hVw : V * w ≤ 81 / 4096) :
    3 * (4 * w - 1) * (U * V - 1) * (U * V * w - 1)
        / (V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))
      ≤ 5 / 8 - 1 / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hUV1 : (1 : ℝ) ≤ U * V := by nlinarith [mul_le_mul_of_nonneg_right hU (le_of_lt hV0)]
  -- D is negative: -D >= (250/256) * U * V
  have hD : 3 / 4 * (U * V)
      ≤ -(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) := by
    have h1 : U * V * w ≤ U * V / 256 := by
      have hUV0 : (0 : ℝ) ≤ U * V := mul_nonneg (by linarith) (le_of_lt hV0)
      have := mul_le_mul_of_nonneg_right hw hUV0
      linarith
    have h2 : V ≤ U * V := by
      have := mul_le_mul_of_nonneg_right hU (le_of_lt hV0)
      linarith
    nlinarith [mul_pos hV0 hw0]
  have hD0 : (0 : ℝ) < -(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) := by
    nlinarith
  have hUw : U * w ≤ 243 / 8192 := by
    have h := mul_lt_mul_of_pos_right hUV hw0
    nlinarith
  have hrhs : (277 : ℝ) / 648 ≤ 5 / 8 - 1 / V := by
    have h : (1 : ℝ) / V ≤ 16 / 81 := by
      rw [div_le_iff₀ hV0]
      linarith
    linarith
  -- rewrite in positive form
  have hform : 3 * (4 * w - 1) * (U * V - 1) * (U * V * w - 1)
        / (V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))
      = 3 * (1 - 4 * w) * (U * V - 1) * (U * V * w - 1)
        / (V * (-(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))) := by
    rw [div_eq_div_iff (ne_of_lt (mul_neg_of_pos_of_neg hV0 (by linarith))) (ne_of_gt (mul_pos hV0 hD0))]
    ring
  rw [hform, div_le_iff₀ (mul_pos hV0 hD0)]
  by_cases hcase : U * V * w ≤ 1
  · have hnum : 3 * (1 - 4 * w) * (U * V - 1) * (U * V * w - 1) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos _ (by linarith)
      apply mul_nonneg _ (by linarith)
      linarith
    have hpos : (0 : ℝ) ≤ (5 / 8 - 1 / V)
        * (V * (-(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))) := by
      apply mul_nonneg (by linarith) (mul_nonneg (le_of_lt hV0) (le_of_lt hD0))
    linarith
  · push_neg at hcase
    have hnum : 3 * (1 - 4 * w) * (U * V - 1) * (U * V * w - 1)
        ≤ 3 * (U * V) * (U * V * w) := by
      have ha : (0 : ℝ) ≤ 3 * (1 - 4 * w) := by linarith
      have hb : 3 * (1 - 4 * w) ≤ 3 := by linarith
      have hc : (0 : ℝ) ≤ U * V - 1 := by linarith
      have hd : U * V - 1 ≤ U * V := by linarith
      have he : (0 : ℝ) ≤ U * V * w - 1 := by linarith
      have hf : U * V * w - 1 ≤ U * V * w := by linarith
      calc 3 * (1 - 4 * w) * (U * V - 1) * (U * V * w - 1)
          ≤ 3 * (U * V) * (U * V * w - 1) := by
            apply mul_le_mul_of_nonneg_right _ he
            exact mul_le_mul hb hd hc (by linarith)
        _ ≤ 3 * (U * V) * (U * V * w) := by
            apply mul_le_mul_of_nonneg_left hf
            exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (le_of_lt hV0))
    have hmid : 3 * (U * V) * (U * V * w)
        ≤ 729 / 8192 * ((U * V) * V) := by
      have h : U * V * w = V * (U * w) := by ring
      rw [h]
      have h2 : 3 * (U * V) * (V * (U * w)) = 3 * (U * w) * ((U * V) * V) := by ring
      rw [h2]
      have hpos : (0 : ℝ) ≤ (U * V) * V := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hV0)) (le_of_lt hV0)
      nlinarith [mul_le_mul_of_nonneg_right hUw hpos]
    have hlow : 729 / 8192 * ((U * V) * V)
        ≤ (5 / 8 - 1 / V)
          * (V * (-(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))) := by
      have hpos : (0 : ℝ) ≤ (U * V) * V := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hV0)) (le_of_lt hV0)
      have h1 : (277 : ℝ) / 648 * (V * (3 / 4 * (U * V)))
          ≤ (5 / 8 - 1 / V)
            * (V * (-(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))) := by
        apply mul_le_mul hrhs _ (mul_nonneg (le_of_lt hV0) (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (le_of_lt hV0)))) (by linarith)
        exact mul_le_mul_of_nonneg_left hD (le_of_lt hV0)
      nlinarith [h1, hpos]
    linarith

end Fc012FsBound
