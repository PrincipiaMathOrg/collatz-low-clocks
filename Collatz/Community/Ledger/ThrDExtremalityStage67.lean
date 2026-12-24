import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage66

/-! Stage 67 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the exceptional case (s,a) = (2,1), normalized.
With zp = ((3/2)^2 (3/2)^d) (1/2)^(2+delta) > 2, delta = D >= 3 and
e = 2^(-D), the normalized thresholds are
AN = 2^D c_A = (2 zp + 1/2) / (8 zp - e (zp + 9/4)) and
MN = 2^D c_M = (5/2) / (4 zp - 9 e / 4).
We prove AN <= 1/4 + 1/(16 zp) + 17/1760 (the correction is tight
in the limit zp -> 2+, e = 1/8), that both AN and MN are decreasing
in zp, and hence that min(AN, MN) at zp is at most min(AN, MN) at
any extremal zstar with 2 < zstar <= zp: this is the monotonicity
input of paper case (iv), where zp = (3/2)^k zstar, k >= 0.
Note the stage 58-65 hcase branches (iii)/(iv) have the s = 3 form
1/8 + 11/(64 z3) + corr and do NOT apply to s = 2 (AN -> 1/4);
wiring this case into the sandwich conclusion, the z/zstar lattice
relation zp = (3/2)^k zstar, and weakening the c hypothesis inside
the core stages remain open.  Extremality in part-goal parameters
is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage67

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage66

theorem an_s2_le (z e : ℝ) (hz : 2 < z) (he0 : 0 < e)
    (he : e ≤ 1 / 8) :
    (2 * z + 1 / 2) / (8 * z - e * (z + 9 / 4))
      ≤ 1 / 4 + 1 / (16 * z) + 17 / 1760 := by
  have hzpos : (0 : ℝ) < z := by linarith
  have hden : (0 : ℝ) < 8 * z - e * (z + 9 / 4) := by
    have h1 : e * (z + 9 / 4) ≤ (1 / 8) * (z + 9 / 4) :=
      mul_le_mul_of_nonneg_right he (by linarith : (0:ℝ) ≤ z + 9 / 4)
    linarith
  rw [div_le_iff₀ hden]
  have h2 : (1 / 4 + 1 / (16 * z) + 17 / 1760)
      * (8 * z - e * (z + 9 / 4))
      = (457 / 1760) * (8 * z - e * (z + 9 / 4))
        + 1 / 2 - e * (z + 9 / 4) / (16 * z) := by
    field_simp
    ring
  rw [h2]
  have h3 : e * (z + 9 / 4) / (16 * z) ≤ 17 / 1024 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z)]
    have h4 : e * (z + 9 / 4) ≤ (1 / 8) * (z + 9 / 4) :=
      mul_le_mul_of_nonneg_right he (by linarith : (0:ℝ) ≤ z + 9 / 4)
    nlinarith [hz, h4, mul_pos hzpos he0]
  nlinarith [hz, he, he0, h3,
    mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
      (by linarith : (0:ℝ) ≤ 1 / 8 - e)]

theorem an_s2_mono (z1 z2 e : ℝ) (hz1 : 2 < z1) (hz12 : z1 ≤ z2)
    (he0 : 0 < e) (he : e ≤ 1 / 8) :
    (2 * z2 + 1 / 2) / (8 * z2 - e * (z2 + 9 / 4))
      ≤ (2 * z1 + 1 / 2) / (8 * z1 - e * (z1 + 9 / 4)) := by
  have hden : ∀ z : ℝ, 2 < z → (0 : ℝ) < 8 * z - e * (z + 9 / 4) := by
    intro z hz
    have h1 : e * (z + 9 / 4) ≤ (1 / 8) * (z + 9 / 4) :=
      mul_le_mul_of_nonneg_right he (by linarith : (0:ℝ) ≤ z + 9 / 4)
    linarith
  rw [div_le_div_iff₀ (hden z2 (by linarith)) (hden z1 hz1)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ z2 - z1)
    (by linarith : (0:ℝ) ≤ e + 1)]

theorem mn_s2_mono (z1 z2 e : ℝ) (hz1 : 2 < z1) (hz12 : z1 ≤ z2)
    (he0 : 0 < e) (he : e ≤ 1 / 8) :
    (5 / 2 : ℝ) / (4 * z2 - 9 * e / 4)
      ≤ (5 / 2) / (4 * z1 - 9 * e / 4) := by
  have hden : ∀ z : ℝ, 2 < z → (0 : ℝ) < 4 * z - 9 * e / 4 := by
    intro z hz
    linarith
  rw [div_le_div_iff₀ (hden z2 (by linarith)) (hden z1 hz1)]
  nlinarith [hz12]

theorem min_s2_mono (z1 z2 e : ℝ) (hz1 : 2 < z1) (hz12 : z1 ≤ z2)
    (he0 : 0 < e) (he : e ≤ 1 / 8) :
    min ((2 * z2 + 1 / 2) / (8 * z2 - e * (z2 + 9 / 4)))
        ((5 / 2 : ℝ) / (4 * z2 - 9 * e / 4))
      ≤ min ((2 * z1 + 1 / 2) / (8 * z1 - e * (z1 + 9 / 4)))
          ((5 / 2) / (4 * z1 - 9 * e / 4)) :=
  min_le_min (an_s2_mono z1 z2 e hz1 hz12 he0 he)
    (mn_s2_mono z1 z2 e hz1 hz12 he0 he)

theorem an_s2_eq (delta d D : ℕ) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) :
    (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
      = (2 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) + 1 / 2)
        / (8 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
          - (1 / 2) ^ delta
            * ((((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) + 9 / 4)) := by
  subst hdelta
  set W : ℝ := (3 / 2) ^ 2 * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (2 + delta) with hzpdef
  have hz : (2 : ℝ) < zp := hzp
  have hWzp : W = zp * (4 * (2 : ℝ) ^ delta) := by
    have h : (1 / 2 : ℝ) ^ (2 + delta) * (4 * (2 : ℝ) ^ delta) = 1 := by
      have hpow : (1 / 2 : ℝ) ^ delta * (2 : ℝ) ^ delta = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (2 + delta) * (4 * (2 : ℝ) ^ delta)
          = ((1 / 2) ^ 2 * 4) * ((1 / 2) ^ delta * (2 : ℝ) ^ delta) := by
            rw [pow_add]; ring
        _ = 1 := by rw [hpow]; norm_num
    calc W = W * ((1 / 2) ^ (2 + delta) * (4 * (2 : ℝ) ^ delta)) := by
          rw [h]; ring
      _ = zp * (4 * (2 : ℝ) ^ delta) := by rw [hzpdef]; ring
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ delta := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ delta := pow_le_pow_right₀ (by norm_num) hD
  have hdenorig : (0 : ℝ) < 2 * W - zp - (3 / 2) ^ 2 := by
    rw [hWzp]
    have hprod : (16 : ℝ) ≤ zp * (2 : ℝ) ^ delta := by
      have h := mul_le_mul hz.le h8 (by norm_num : (0:ℝ) ≤ 8)
        (by linarith : (0:ℝ) ≤ zp)
      norm_num at h
      exact h
    nlinarith [hz, h8, hprod]
  have h94 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
  have he2 : (1 / 2 : ℝ) ^ delta = 1 / (2 : ℝ) ^ delta := by
    rw [div_pow, one_pow]
  have hpow : (2 : ℝ) ^ delta ≠ 0 := by positivity
  have hnum : 2 * zp + 2 * (3 / 2 : ℝ) ^ 2 - 4 = 2 * zp + 1 / 2 := by
    rw [h94]; ring
  have hDR : 8 * zp - (1 / 2) ^ delta * (zp + 9 / 4)
      = (2 * W - zp - (3 / 2) ^ 2) / (2 : ℝ) ^ delta := by
    rw [hWzp, h94, he2]
    field_simp [hpow]
    ring
  have hflip : (2 * zp + 1 / 2) / ((2 * W - zp - (3 / 2) ^ 2) / (2 : ℝ) ^ delta)
      = (2 : ℝ) ^ delta * ((2 * zp + 1 / 2) / (2 * W - zp - (3 / 2) ^ 2)) := by
    field_simp [ne_of_gt hdenorig, hpow]
  rw [hnum, hDR]
  exact hflip.symm

theorem an_s2_bound (delta d D : ℕ) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) :
    (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
      ≤ 1 / 4 + 1 / (16 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d)
          * (1 / 2) ^ (2 + delta))) + 17 / 1760 := by
  rw [an_s2_eq delta d D hD hdelta hzp]
  have he : (1 / 2 : ℝ) ^ delta ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ delta ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  exact an_s2_le _ _ hzp (by positivity) he

#print axioms an_s2_le
#print axioms an_s2_mono
#print axioms mn_s2_mono
#print axioms min_s2_mono
#print axioms an_s2_eq
#print axioms an_s2_bound
end CollatzConjecture.ThrDExtremalityStage67
