import Mathlib
import Collatz.Community.Ledger.ThrDFactorizations
import Collatz.Community.Ledger.ThrDStage23

/-! [lean-c] Stage 7 draft for lean-18a4a177c455: normalized
extremal threshold exceeds R(z), A0/(1-eps) monotonicity for
cases (i)/(ii), and extremal sharpness L < min cA cM from stage 1.
Parameter identification (z*, W, delta cases, beta) is caller /
later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDThrBounds

open CollatzConjecture.ThrDFactorizations
open CollatzConjecture.ThrDNormalizedBounds

/-- Normalized extremal c_A exceeds `1/4 + 1/(16z)` when the exact
denominator is `8z - e` with `0 < e < 8z` (paper: e = (z+9/4)2^-D). -/
theorem cA_norm_gt {z e : ℝ} (hz : 0 < z) (he : 0 < e) (hde : e < 8 * z) :
    1 / 4 + 1 / (16 * z) < (2 * z + 1 / 2) / (8 * z - e) := by
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < 8 * z - e)]
  have heq : (1 / 4 + 1 / (16 * z)) * (8 * z - e)
      = (2 * z + 1 / 2) - e * (1 / 4 + 1 / (16 * z)) := by
    field_simp [hz.ne']
    ring
  have hpos : (0:ℝ) < e * (1 / 4 + 1 / (16 * z)) := by positivity
  linarith [heq, hpos]

/-- Normalized extremal c_M exceeds `5/(8z)` when the exact
denominator is `4z - e` with `0 < e < 4z` (paper: e = (9/4)2^-D). -/
theorem cM_norm_gt {z e : ℝ} (hz : 0 < z) (he : 0 < e) (hde : e < 4 * z) :
    5 / (8 * z) < (5 / 2) / (4 * z - e) := by
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < 4 * z - e)]
  have heq : (5 / (8 * z)) * (4 * z - e) = 5 / 2 - 5 * e / (8 * z) := by
    field_simp [hz.ne']
    ring
  have hpos : (0:ℝ) < 5 * e / (8 * z) := by positivity
  linarith [heq, hpos]

/-- Hence `R z` is below both normalized extremal roots. -/
theorem R_lt_min_norm {z e1 e2 : ℝ} (hz : 0 < z)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    R z < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) := by
  unfold R
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) (cA_norm_gt hz he1 hd1)
  · exact lt_of_le_of_lt (min_le_right _ _) (cM_norm_gt hz he2 hd2)

/-- `A0/(1-eps)` is monotone in both arguments (cases (i)/(ii)). -/
theorem div_one_sub_mono {A0 Amax eps emax : ℝ}
    (hA0 : 0 ≤ A0) (hA : A0 ≤ Amax) (hem : eps ≤ emax) (hm : emax < 1) :
    A0 / (1 - eps) ≤ Amax / (1 - emax) := by
  have h1 : (0:ℝ) < 1 - emax := by linarith
  have h2 : (0:ℝ) < 1 - eps := by linarith
  rw [div_le_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ h1]
  calc A0 * (1 - emax) ≤ Amax * (1 - emax) :=
        mul_le_mul_of_nonneg_right hA (le_of_lt h1)
    _ ≤ Amax * (1 - eps) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_trans hA0 hA)

/-- Case (i) normalized conclusion from the stage-2 constant. -/
theorem case_i_norm_lt {x : ℝ}
    (hx : x ≤ (1 / 2) * (9 / 32) / (1 - 17 / 1024)) : x < 5 / 24 := by
  have h : (1 / 2 : ℝ) * (9 / 32) / (1 - 17 / 1024) < 5 / 24 := by norm_num
  linarith

/-- Case (ii) normalized conclusion from the stage-2 constant. -/
theorem case_ii_norm_lt {x : ℝ}
    (hx : x ≤ (43 / 256) / (1 - 17 / 512)) : x < 5 / 24 := by
  have h : (43 / 256 : ℝ) / (1 - 17 / 512) < 5 / 24 := by norm_num
  linarith

/-- Extremal sharpness at s=2, a=1 (V=9/4, X=1/2, P=3/2): if z>2 and
denominators are positive then L < min cA cM, in the unsimplified
stage-1 forms. -/
theorem L_lt_min_extremal {z U : ℝ} (hz : 2 < z)
    (hVU : 1 < 9 / 4 * U)
    (hdenA : 0 < 2 * (9 / 4 * U) - z - 9 / 4)
    (hdenM : 0 < 2 * (9 / 4 * U) * (1 - 1 / 2) - 9 / 4 * (3 / 2 - 1 / 2))
    (hdenL : 0 < 2 * (1 / 2) * (9 / 4 * U) - 9 / 4 * (1 / 2) - 1) :
    (2 - 4 * (1 / 2) + 2 * (9 / 4) * (1 / 2))
        / (2 * (9 / 4) * (1 / 2) * U - 9 / 4 * (1 / 2) - 1)
      < min ((2 * z + 2 * (9 / 4) - 4) / (2 * (9 / 4 * U) - z - 9 / 4))
          ((2 * (9 / 4) * (3 / 2 - 1 / 2) - 4 * (1 - 1 / 2))
            / (2 * (9 / 4 * U) * (1 - 1 / 2) - 9 / 4 * (3 / 2 - 1 / 2))) := by
  apply lt_min
  · exact cA_sub_L_pos (V := 9 / 4) (X := 1 / 2) (U := U) (z := z)
      hdenA hdenL hVU (by linarith)
  · exact cM_sub_L_pos (V := 9 / 4) (X := 1 / 2) (P := 3 / 2) (U := U)
      hdenM hdenL hVU (by norm_num)

end CollatzConjecture.ThrDThrBounds
