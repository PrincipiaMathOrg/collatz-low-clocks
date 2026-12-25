import Mathlib

/-! [lean-c] Stage 31 draft for lean-18a4a177c455: normalized
identification of the extremal threshold.  With W = z*2^(D+2),
thr_D * 2^D is exactly the normalized min form of stages
18/27/28 with e1 = (z+9/4)/2^D and e2 = (9/4)/2^D:
c_A*2^D = (2z+1/2)/(8z-e1), c_M*2^D = (5/2)/(4z-e2).
Existence/uniqueness of z* in (2,3] and the case analysis are
later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDNormalizedIdent

theorem thrD_mul_pow_eq_normalized (z W : ℝ) (D : ℕ)
    (hW : W = z * 2 ^ (D + 2)) :
    min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4)) ((5 / 2) / (W - 9 / 4))
        * 2 ^ D
      = min ((2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D))
          ((5 / 2) / (4 * z - (9 / 4) / 2 ^ D)) := by
  have h2 : (2 : ℝ) ^ D ≠ 0 := ne_of_gt (pow_pos (by norm_num) D)
  have hp : (2 : ℝ) ^ (D + 2) = 4 * 2 ^ D := by
    rw [pow_add]; norm_num; ring
  have eA : (2 * z + 1 / 2) / (2 * W - z - 9 / 4) * 2 ^ D
      = (2 * z + 1 / 2) / (8 * z - (z + 9 / 4) / 2 ^ D) := by
    have hden : 2 * W - z - 9 / 4
        = 2 ^ D * (8 * z - (z + 9 / 4) / 2 ^ D) := by
      rw [hW, hp]; field_simp; ring
    rw [hden]; field_simp
  have eM : (5 / 2 : ℝ) / (W - 9 / 4) * 2 ^ D
      = (5 / 2) / (4 * z - (9 / 4) / 2 ^ D) := by
    have hden : W - 9 / 4 = 2 ^ D * (4 * z - (9 / 4) / 2 ^ D) := by
      rw [hW, hp]; field_simp
    rw [hden]; field_simp
  rcases le_total ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
      ((5 / 2) / (W - 9 / 4)) with h | h
  · have h' := mul_le_mul_of_nonneg_right h
      (le_of_lt (pow_pos (show (0 : ℝ) < 2 by norm_num) D))
    rw [eA, eM] at h'
    rw [min_eq_left h, min_eq_left h']; exact eA
  · have h' := mul_le_mul_of_nonneg_right h
      (le_of_lt (pow_pos (show (0 : ℝ) < 2 by norm_num) D))
    rw [eA, eM] at h'
    rw [min_eq_right h, min_eq_right h']; exact eM

theorem e1_e2_bounds {z : ℝ} {D : ℕ} (hz : 2 < z) (hD : 3 ≤ D) :
    0 < (z + 9 / 4) / 2 ^ D ∧ (z + 9 / 4) / 2 ^ D < 8 * z
      ∧ 0 < (9 / 4 : ℝ) / 2 ^ D ∧ (9 / 4 : ℝ) / 2 ^ D < 4 * z := by
  have h2 : (8 : ℝ) ≤ 2 ^ D := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ D := by
        apply pow_le_pow_right₀ (by norm_num) hD
  have hpos : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) D
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_iff₀ hpos]
    nlinarith [hz, h2, hpos]
  · rw [div_lt_iff₀ hpos]
    nlinarith [hz, h2, hpos]

end CollatzConjecture.ThrDNormalizedIdent
