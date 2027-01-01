import Mathlib

namespace CollatzConjecture.PartnerDiff7adc

/-- Abstract rational form of the exact partner differences of
n-607115daa0. The three differences decompose as a constant (in `sp`)
minus `(c+2)` times the DEAC/ACDE bracket, resp. a constant plus the
EACD arm factor. -/
theorem deac_diff_decomp (c P Q X V Vp Yp : ℚ) :
    c * (2 * P * Q - 2 * Q * X + V * X + 1) + (2 * V * X - 4 * X + 4 * P + 2)
        - (c + 2) * (P * Vp + Yp)
      = (c * (2 * P * Q - 2 * Q * X + V * X + 1)
          + (2 * V * X - 4 * X + 4 * P + 2)) - (c + 2) * (P * Vp + Yp) := by
  ring

theorem acde_diff_decomp (c P Q X V Vp Yp : ℚ) :
    c * (P * Q - 2 * Q * X + V * X + 2 * Q) + (2 * P * Q + 2 * V * X - 4 * X + 4)
        - (c + 2) * (Q * Yp + Vp)
      = (c * (P * Q - 2 * Q * X + V * X + 2 * Q)
          + (2 * P * Q + 2 * V * X - 4 * X + 4)) - (c + 2) * (Q * Yp + Vp) := by
  ring

theorem eacd_diff_decomp (c P Q X V Up Yp : ℚ) :
    c * (P * Q - 2 * Q * X + V * X - 1) + (2 * V * X - 4 * X + 2 - 2 * P * Q)
        - (c + 2) * Up * Yp + 2 * (c + 2 * P) * Up
      = (c * (P * Q - 2 * Q * X + V * X - 1)
          + (2 * V * X - 4 * X + 2 - 2 * P * Q))
        + Up * (2 * (c + 2 * P) - (c + 2) * Yp) := by
  ring

/-- DEAC bracket `B_D(sp) = P*(3/2)^sp + 2^-(sp+δ)` with
`P = 2^-(a+s+δ)`: exact step identity. The step sign is the sign of
`3^sp / 2^(a+s) - 1`. -/
theorem bracketD_step (a s δ sp : ℕ) :
    (2 : ℚ) ^ (sp + δ + 1)
        * ((1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ (sp + 1)
            + 1 / (2 : ℚ) ^ (sp + 1 + δ)
          - ((1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ sp
            + 1 / (2 : ℚ) ^ (sp + δ)))
      = (3 : ℚ) ^ sp / (2 : ℚ) ^ (a + s) - 1 := by
  rw [div_pow, div_pow, pow_succ, pow_add, pow_add, pow_add, pow_add]
  field_simp
  all_goals ring

theorem bracketD_step_nonpos_iff (a s δ sp : ℕ) :
    (1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ (sp + 1)
        + 1 / (2 : ℚ) ^ (sp + 1 + δ)
      ≤ (1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ sp
        + 1 / (2 : ℚ) ^ (sp + δ)
    ↔ (3 : ℚ) ^ sp ≤ (2 : ℚ) ^ (a + s) := by
  have h := bracketD_step a s δ sp
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (sp + δ + 1) := by positivity
  constructor
  · intro hle
    have h1 : (3 : ℚ) ^ sp / (2 : ℚ) ^ (a + s) - 1 ≤ 0 := by
      rw [← h]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)
    have h2 : (0 : ℚ) < (2 : ℚ) ^ (a + s) := by positivity
    have h3 : (3 : ℚ) ^ sp / (2 : ℚ) ^ (a + s) ≤ 1 := by linarith
    rwa [div_le_one h2] at h3
  · intro hle
    have h2 : (0 : ℚ) < (2 : ℚ) ^ (a + s) := by positivity
    have h1 : (3 : ℚ) ^ sp / (2 : ℚ) ^ (a + s) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one h2]
      exact hle
    rw [← h] at h1
    have h2 : (1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ (sp + 1)
          + 1 / (2 : ℚ) ^ (sp + 1 + δ)
          - ((1 / (2 : ℚ) ^ (a + s + δ)) * (3 / 2) ^ sp
            + 1 / (2 : ℚ) ^ (sp + δ)) ≤ 0 := by
      rcases mul_nonpos_iff.mp h1 with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact hb
      · linarith
    linarith

/-- ACDE bracket `B_A(sp) = Q*2^-(sp+δ) + (3/2)^sp`: exact step
identity for abstract rational `Q`. -/
theorem bracketA_step (Q : ℚ) (δ sp : ℕ) :
    2 * ((Q / (2 : ℚ) ^ (sp + 1 + δ) + (3 / 2) ^ (sp + 1))
          - (Q / (2 : ℚ) ^ (sp + δ) + (3 / 2) ^ sp))
      = (3 / 2) ^ sp - Q / (2 : ℚ) ^ (sp + δ) := by
  rw [div_pow, div_pow, pow_succ, pow_add, pow_add]
  field_simp
  all_goals ring

theorem bracketA_step_nonpos_iff (Q : ℚ) (δ sp : ℕ) :
    Q / (2 : ℚ) ^ (sp + 1 + δ) + (3 / 2) ^ (sp + 1)
      ≤ Q / (2 : ℚ) ^ (sp + δ) + (3 / 2) ^ sp
    ↔ (3 : ℚ) ^ sp ≤ Q / (2 : ℚ) ^ δ := by
  have h := bracketA_step Q δ sp
  have hsp : (0 : ℚ) < (2 : ℚ) ^ sp := by positivity
  have hδ : (0 : ℚ) < (2 : ℚ) ^ δ := by positivity
  have key : (3 / 2 : ℚ) ^ sp - Q / (2 : ℚ) ^ (sp + δ)
      = ((3 : ℚ) ^ sp - Q / (2 : ℚ) ^ δ) / (2 : ℚ) ^ sp := by
    rw [div_pow, pow_add]
    field_simp
    all_goals ring
  constructor
  · intro hle
    have h1 : (3 / 2 : ℚ) ^ sp - Q / (2 : ℚ) ^ (sp + δ) ≤ 0 := by
      rw [← h]; linarith
    rw [key] at h1
    have := (div_nonpos_iff).mp h1
    rcases this with ⟨-, h3⟩ | ⟨h3, -⟩
    · linarith [hsp]
    · linarith
  · intro hle
    have h1 : (3 / 2 : ℚ) ^ sp - Q / (2 : ℚ) ^ (sp + δ) ≤ 0 := by
      rw [key]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hsp.le
    rw [← h] at h1
    linarith

/-- EACD arm step: with `U' = 2U/3` and `Y' = Y/2`, the step of
`U * (2*(c+2P) - (c+2)*Y)` has sign `(c+2)*Y - (c+2P)` (for `U > 0`). -/
theorem eacd_arm_step (c P U Y : ℚ) :
    (2 * U / 3) * (2 * (c + 2 * P) - (c + 2) * (Y / 2))
        - U * (2 * (c + 2 * P) - (c + 2) * Y)
      = (2 * U / 3) * ((c + 2) * Y - (c + 2 * P)) := by
  ring

theorem eacd_arm_step_nonpos_iff {c P U Y : ℚ} (hU : 0 < U) :
    (2 * U / 3) * (2 * (c + 2 * P) - (c + 2) * (Y / 2))
      ≤ U * (2 * (c + 2 * P) - (c + 2) * Y)
    ↔ (c + 2) * Y ≤ c + 2 * P := by
  have h := eacd_arm_step c P U Y
  have hpos : (0 : ℚ) < 2 * U / 3 := by linarith
  constructor
  · intro hle
    have h1 : (2 * U / 3) * ((c + 2) * Y - (c + 2 * P)) ≤ 0 := by
      rw [← h]; linarith
    have h2 : (c + 2) * Y - (c + 2 * P) ≤ 0 := by
      rcases mul_nonpos_iff.mp h1 with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact hb
      · linarith
    linarith
  · intro hle
    have h1 : (2 * U / 3) * ((c + 2) * Y - (c + 2 * P)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    rw [← h] at h1
    linarith

end CollatzConjecture.PartnerDiff7adc
