import Mathlib
import Collatz.Community.Ledger.ThrDStage23

/-! [lean-c] Stage 8 draft for lean-18a4a177c455: case (iii)
(s=3,a=1) normalized A_inf bounds against R(z), both branches, and
case (iv) (s=2,a=1) normalized roots antitone in z.  Identification
of z3/z with the paper phases and the exact-correction bound are
caller / later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase34

open CollatzConjecture.ThrDNormalizedBounds

/-- Case (iii), z > 8/3 branch: A_inf(z3) + 1/144 ≤ R z. -/
theorem case_iii_gt {z z3 : ℝ} (hz1 : 8 / 3 < z) (hz2 : z ≤ 3)
    (hz3 : 3 * z / 4 ≤ z3) :
    1 / 8 + 11 / (64 * z3) + 1 / 144 ≤ R z := by
  have hz : (0:ℝ) < z := by linarith
  have hz3pos : (0:ℝ) < z3 := by linarith
  have hb : 11 / (64 * z3) ≤ 11 / (48 * z) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 64 * z3),
      div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < 48 * z)]
    linarith
  have hR : R z = 5 / (8 * z) := by
    unfold R
    apply min_eq_right
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 8 * z)]
    have heq : (1 / 4 + 1 / (16 * z)) * (8 * z) = 2 * z + 1 / 2 := by
      field_simp [hz.ne']
      ring
    linarith [heq]
  have heq2 : 5 / (8 * z) = 19 / (48 * z) + 11 / (48 * z) := by
    field_simp [hz.ne']
    ring
  rw [hR]
  have hgap := case_s3_gap_const hz1 hz2
  linarith [hb, hgap, heq2]

/-- Case (iii), z ≤ 8/3 branch: A_inf(z3) + 5/96 ≤ R z. -/
theorem case_iii_le {z z3 : ℝ} (hz1 : 2 < z) (hz2 : z ≤ 8 / 3)
    (hz3 : 9 * z / 8 ≤ z3) :
    1 / 8 + 11 / (64 * z3) + 5 / 96 ≤ R z := by
  have hz : (0:ℝ) < z := by linarith
  have hz3pos : (0:ℝ) < z3 := by linarith
  have hb : 11 / (64 * z3) ≤ 11 / (72 * z) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 64 * z3),
      div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < 72 * z)]
    linarith
  rcases le_total z (9 / 4) with hz94 | hz94
  · have hR : R z = 1 / 4 + 1 / (16 * z) := by
      unfold R
      apply min_eq_left
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 8 * z)]
      have heq : (1 / 4 + 1 / (16 * z)) * (8 * z) = 2 * z + 1 / 2 := by
        field_simp [hz.ne']
        ring
      linarith [heq]
    have h13 : 13 / (144 * z) ≤ 13 / 288 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 144 * z)]
      linarith
    have heq2 : 1 / 4 + 1 / (16 * z)
        = 1 / 8 + 11 / (72 * z) + 5 / 96 + 7 / 96 - 13 / (144 * z) := by
      field_simp [hz.ne']
      ring
    rw [hR]
    linarith [hb, h13, heq2]
  · have hR : R z = 5 / (8 * z) := by
      unfold R
      apply min_eq_right
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 8 * z)]
      have heq : (1 / 4 + 1 / (16 * z)) * (8 * z) = 2 * z + 1 / 2 := by
        field_simp [hz.ne']
        ring
      linarith [heq]
    have h17 : 17 / 96 ≤ 17 / (36 * z) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 36 * z)]
      linarith
    have heq2 : 5 / (8 * z)
        = 1 / 8 + 11 / (72 * z) + 5 / 96 + 17 / (36 * z) - 17 / 96 := by
      field_simp [hz.ne']
      ring
    rw [hR]
    linarith [hb, h17, heq2]

/-- Case (iv): normalized c_M antitone in z. -/
theorem cM_norm_antitone {z1 z2 d : ℝ} (hz : z1 ≤ z2)
    (hden1 : 0 < 4 * z1 - 9 / 4 * d) (hden2 : 0 < 4 * z2 - 9 / 4 * d) :
    (5 / 2) / (4 * z2 - 9 / 4 * d) ≤ (5 / 2) / (4 * z1 - 9 / 4 * d) := by
  rw [div_le_iff₀ hden2, div_mul_eq_mul_div, le_div_iff₀ hden1]
  linarith

/-- Case (iv): normalized c_A antitone in z (d = 2^-D ≥ 0). -/
theorem cA_norm_antitone {z1 z2 d : ℝ} (hz : z1 ≤ z2) (hd : 0 ≤ d)
    (hden1 : 0 < (8 - d) * z1 - 9 / 4 * d)
    (hden2 : 0 < (8 - d) * z2 - 9 / 4 * d) :
    (2 * z2 + 1 / 2) / ((8 - d) * z2 - 9 / 4 * d)
      ≤ (2 * z1 + 1 / 2) / ((8 - d) * z1 - 9 / 4 * d) := by
  rw [div_le_iff₀ hden2, div_mul_eq_mul_div, le_div_iff₀ hden1]
  have hprod : (0:ℝ) ≤ d * (z2 - z1) :=
    mul_nonneg hd (sub_nonneg.mpr hz)
  nlinarith [hz, hprod]

end CollatzConjecture.ThrDCase34
