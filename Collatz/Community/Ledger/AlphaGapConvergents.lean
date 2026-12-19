import Mathlib

/-! Alpha gap convergents (lean-c, lean-8f6e6325bcc2).
Exact integer cross-multiplication only. DP dominance / word /
Below NOT claimed; alpha_f identification NOT established. -/

namespace AlphaGapConvergents

theorem gap_65_41 : 3 ^ 41 < 2 ^ 65 ∧
    (1 : ℚ) < (2 ^ 65 : ℚ) / 3 ^ 41 ∧
    (2 ^ 65 : ℚ) / 3 ^ 41 < 10116 / 10000 ∧
    ¬ (2 ^ 65 : ℚ) / 3 ^ 41 < 10115 / 10000 ∧
    65 - 41 = 24 := by
  have hlt : 3 ^ 41 < 2 ^ 65 := by decide
  have hup : 10000 * 2 ^ 65 < 10116 * 3 ^ 41 := by decide
  have hlo : 10115 * 3 ^ 41 ≤ 10000 * 2 ^ 65 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 41), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 41)]
    have e : (10116 : ℚ) / 10000 * 3 ^ 41 = (10116 * 3 ^ 41) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 65 * 10000 < 10116 * 3 ^ 41 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 41)]
    push Not
    have e : (10115 : ℚ) / 10000 * 3 ^ 41 = (10115 * 3 ^ 41) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10115 * 3 ^ 41 ≤ 2 ^ 65 * 10000 := by
      rw [mul_comm (2 ^ 65) 10000]; exact hlo
    exact_mod_cast h

theorem gap_149_94 : 3 ^ 94 < 2 ^ 149 ∧
    (1 : ℚ) < (2 ^ 149 : ℚ) / 3 ^ 94 ∧
    (2 ^ 149 : ℚ) / 3 ^ 94 < 10095 / 10000 ∧
    ¬ (2 ^ 149 : ℚ) / 3 ^ 94 < 10094 / 10000 ∧
    149 - 94 = 55 := by
  have hlt : 3 ^ 94 < 2 ^ 149 := by decide
  have hup : 10000 * 2 ^ 149 < 10095 * 3 ^ 94 := by decide
  have hlo : 10094 * 3 ^ 94 ≤ 10000 * 2 ^ 149 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 94), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 94)]
    have e : (10095 : ℚ) / 10000 * 3 ^ 94 = (10095 * 3 ^ 94) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 149 * 10000 < 10095 * 3 ^ 94 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 94)]
    push Not
    have e : (10094 : ℚ) / 10000 * 3 ^ 94 = (10094 * 3 ^ 94) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10094 * 3 ^ 94 ≤ 2 ^ 149 * 10000 := by
      rw [mul_comm (2 ^ 149) 10000]; exact hlo
    exact_mod_cast h

theorem gap_233_147 : 3 ^ 147 < 2 ^ 233 ∧
    (1 : ℚ) < (2 ^ 233 : ℚ) / 3 ^ 147 ∧
    (2 ^ 233 : ℚ) / 3 ^ 147 < 10074 / 10000 ∧
    ¬ (2 ^ 233 : ℚ) / 3 ^ 147 < 10073 / 10000 ∧
    233 - 147 = 86 := by
  have hlt : 3 ^ 147 < 2 ^ 233 := by decide
  have hup : 10000 * 2 ^ 233 < 10074 * 3 ^ 147 := by decide
  have hlo : 10073 * 3 ^ 147 ≤ 10000 * 2 ^ 233 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 147), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 147)]
    have e : (10074 : ℚ) / 10000 * 3 ^ 147 = (10074 * 3 ^ 147) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 233 * 10000 < 10074 * 3 ^ 147 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 147)]
    push Not
    have e : (10073 : ℚ) / 10000 * 3 ^ 147 = (10073 * 3 ^ 147) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10073 * 3 ^ 147 ≤ 2 ^ 233 * 10000 := by
      rw [mul_comm (2 ^ 233) 10000]; exact hlo
    exact_mod_cast h

theorem gap_317_200 : 3 ^ 200 < 2 ^ 317 ∧
    (1 : ℚ) < (2 ^ 317 : ℚ) / 3 ^ 200 ∧
    (2 ^ 317 : ℚ) / 3 ^ 200 < 10053 / 10000 ∧
    ¬ (2 ^ 317 : ℚ) / 3 ^ 200 < 10052 / 10000 ∧
    317 - 200 = 117 := by
  have hlt : 3 ^ 200 < 2 ^ 317 := by decide
  have hup : 10000 * 2 ^ 317 < 10053 * 3 ^ 200 := by decide
  have hlo : 10052 * 3 ^ 200 ≤ 10000 * 2 ^ 317 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 200), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 200)]
    have e : (10053 : ℚ) / 10000 * 3 ^ 200 = (10053 * 3 ^ 200) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 317 * 10000 < 10053 * 3 ^ 200 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 200)]
    push Not
    have e : (10052 : ℚ) / 10000 * 3 ^ 200 = (10052 * 3 ^ 200) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10052 * 3 ^ 200 ≤ 2 ^ 317 * 10000 := by
      rw [mul_comm (2 ^ 317) 10000]; exact hlo
    exact_mod_cast h

theorem gap_401_253 : 3 ^ 253 < 2 ^ 401 ∧
    (1 : ℚ) < (2 ^ 401 : ℚ) / 3 ^ 253 ∧
    (2 ^ 401 : ℚ) / 3 ^ 253 < 10032 / 10000 ∧
    ¬ (2 ^ 401 : ℚ) / 3 ^ 253 < 10031 / 10000 ∧
    401 - 253 = 148 := by
  have hlt : 3 ^ 253 < 2 ^ 401 := by decide
  have hup : 10000 * 2 ^ 401 < 10032 * 3 ^ 253 := by decide
  have hlo : 10031 * 3 ^ 253 ≤ 10000 * 2 ^ 401 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 253), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 253)]
    have e : (10032 : ℚ) / 10000 * 3 ^ 253 = (10032 * 3 ^ 253) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 401 * 10000 < 10032 * 3 ^ 253 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 253)]
    push Not
    have e : (10031 : ℚ) / 10000 * 3 ^ 253 = (10031 * 3 ^ 253) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10031 * 3 ^ 253 ≤ 2 ^ 401 * 10000 := by
      rw [mul_comm (2 ^ 401) 10000]; exact hlo
    exact_mod_cast h

theorem gap_485_306 : 3 ^ 306 < 2 ^ 485 ∧
    (1 : ℚ) < (2 ^ 485 : ℚ) / 3 ^ 306 ∧
    (2 ^ 485 : ℚ) / 3 ^ 306 < 10011 / 10000 ∧
    ¬ (2 ^ 485 : ℚ) / 3 ^ 306 < 10010 / 10000 ∧
    485 - 306 = 179 := by
  have hlt : 3 ^ 306 < 2 ^ 485 := by decide
  have hup : 10000 * 2 ^ 485 < 10011 * 3 ^ 306 := by decide
  have hlo : 10010 * 3 ^ 306 ≤ 10000 * 2 ^ 485 := by decide
  refine ⟨hlt, ?_, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ 306), one_mul]
    exact_mod_cast hlt
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 306)]
    have e : (10011 : ℚ) / 10000 * 3 ^ 306 = (10011 * 3 ^ 306) / 10000 := by ring
    rw [e, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 2 ^ 485 * 10000 < 10011 * 3 ^ 306 := by
      rw [mul_comm]; exact hup
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ 306)]
    push Not
    have e : (10010 : ℚ) / 10000 * 3 ^ 306 = (10010 * 3 ^ 306) / 10000 := by ring
    rw [e, div_le_iff₀ (by norm_num : (0 : ℚ) < 10000)]
    have h : 10010 * 3 ^ 306 ≤ 2 ^ 485 * 10000 := by
      rw [mul_comm (2 ^ 485) 10000]; exact hlo
    exact_mod_cast h

end AlphaGapConvergents
