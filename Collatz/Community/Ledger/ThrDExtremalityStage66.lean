import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage65

/-! Stage 66 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the exceptional case (s,a) = (3,1).
With z3 = z_paper = ((3/2)^3 (3/2)^d) (1/2)^(3+delta) > 2 and
delta = D >= 3, the normalized threshold AN = 2^D c_A satisfies
AN <= 1/8 + 11/(64 z3) + 1/144, i.e. the AN inequality in both
z-correlation branches (iii)/(iv) of stages 58-65 with corr = 1/144
(1/144 <= 5/96 covers branch (iv)).  Hence for (3,1) the hcase
hypothesis reduces to the z-range and the lower bound on z3 alone;
the remaining input is the correlation z3 >= 3z/4 resp. 9z/8
relating z3 to the extremal z.  The s = 2 exceptional case, the
z/zstar correlation itself, and weakening the c hypothesis inside
the core stages remain open.  Extremality in part-goal parameters
is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage66

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage61
open CollatzConjecture.ThrDExtremalityStage62
open CollatzConjecture.ThrDExtremalityStage63
open CollatzConjecture.ThrDExtremalityStage64
open CollatzConjecture.ThrDExtremalityStage65

theorem an_s3_le (z3 e : ℝ) (hz : 2 < z3) (he0 : 0 < e)
    (he : e ≤ 1 / 8) :
    (2 * z3 + 11 / 4) / (16 * z3 - (z3 + 27 / 8) * e)
      ≤ 1 / 8 + 11 / (64 * z3) + 1 / 144 := by
  have hzpos : (0 : ℝ) < z3 := by linarith
  have hden : (0 : ℝ) < 16 * z3 - (z3 + 27 / 8) * e := by
    have h1 : (z3 + 27 / 8) * e ≤ (z3 + 27 / 8) * (1 / 8) :=
      mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ z3 + 27 / 8)
    linarith
  rw [div_le_iff₀ hden]
  have h2 : (1 / 8 + 11 / (64 * z3) + 1 / 144)
      * (16 * z3 - (z3 + 27 / 8) * e)
      = (19 / 144) * (16 * z3 - (z3 + 27 / 8) * e)
        + 11 / 4 - 11 * (z3 + 27 / 8) * e / (64 * z3) := by
    field_simp
    ring
  rw [h2]
  have h3 : 11 * (z3 + 27 / 8) * e / (64 * z3) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * z3)]
    have h4 : (z3 + 27 / 8) * e ≤ (z3 + 27 / 8) * (1 / 8) :=
      mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ z3 + 27 / 8)
    nlinarith [hz, h4, mul_pos hzpos he0]
  nlinarith [hz, he, he0, h3,
    mul_nonneg (by linarith : (0:ℝ) ≤ z3 - 2)
      (by linarith : (0:ℝ) ≤ 1 / 8 - e)]

theorem an_s3_bound (delta d D : ℕ) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)) :
    (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3))
      ≤ 1 / 8 + 11 / (64 * (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) + 1 / 144 := by
  subst hdelta
  set W : ℝ := (3 / 2) ^ 3 * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (3 + delta) with hzpdef
  have hz : (2 : ℝ) < zp := hzp
  have hWzp : W = zp * (8 * (2 : ℝ) ^ delta) := by
    have h : (1 / 2 : ℝ) ^ (3 + delta) * (8 * (2 : ℝ) ^ delta) = 1 := by
      have hpow : (1 / 2 : ℝ) ^ delta * (2 : ℝ) ^ delta = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (3 + delta) * (8 * (2 : ℝ) ^ delta)
          = ((1 / 2) ^ 3 * 8) * ((1 / 2) ^ delta * (2 : ℝ) ^ delta) := by
            rw [pow_add]; ring
        _ = 1 := by rw [hpow]; norm_num
    calc W = W * ((1 / 2) ^ (3 + delta) * (8 * (2 : ℝ) ^ delta)) := by
          rw [h]; ring
      _ = zp * (8 * (2 : ℝ) ^ delta) := by rw [hzpdef]; ring
  have he : (1 / 2 : ℝ) ^ delta ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ delta ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      _ = 1 / 8 := by norm_num
  have hepos : (0 : ℝ) < (1 / 2) ^ delta := by positivity
  have hden : (0 : ℝ) < 16 * zp - (zp + 27 / 8) * (1 / 2) ^ delta := by
    have h1 : (zp + 27 / 8) * (1 / 2) ^ delta ≤ (zp + 27 / 8) * (1 / 8) :=
      mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ zp + 27 / 8)
    linarith
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ delta := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ delta := pow_le_pow_right₀ (by norm_num) hD
  have hdenorig : (0 : ℝ) < 2 * W - zp - (3 / 2) ^ 3 := by
    rw [hWzp]
    have hprod : (16 : ℝ) ≤ zp * (2 : ℝ) ^ delta := by
      have h := mul_le_mul hz.le h8 (by norm_num : (0:ℝ) ≤ 8) (by linarith : (0:ℝ) ≤ zp)
      norm_num at h
      exact h
    nlinarith [hz, h8, hprod]
  have heq : (2 : ℝ) ^ delta * ((2 * zp + 2 * (3 / 2) ^ 3 - 4)
        / (2 * W - zp - (3 / 2) ^ 3))
      = (2 * zp + 11 / 4)
        / (16 * zp - (zp + 27 / 8) * (1 / 2) ^ delta) := by
    have h27 : (3 / 2 : ℝ) ^ 3 = 27 / 8 := by norm_num
    have he2 : (1 / 2 : ℝ) ^ delta = 1 / (2 : ℝ) ^ delta := by
      rw [div_pow, one_pow]
    have hpow : (2 : ℝ) ^ delta ≠ 0 := by positivity
    have hnum : 2 * zp + 2 * (3 / 2 : ℝ) ^ 3 - 4 = 2 * zp + 11 / 4 := by
      rw [h27]; ring
    have hDR : 16 * zp - (zp + 27 / 8) * (1 / 2) ^ delta
        = (2 * W - zp - (3 / 2) ^ 3) / (2 : ℝ) ^ delta := by
      rw [hWzp, h27, he2]
      field_simp [hpow]
      ring
    have hdscaled : (-27 + W * 16 - zp * 8) ≠ 0 := by
      have hfact : (-27 + W * 16 - zp * 8)
          = 8 * (2 * W - zp - (3 / 2) ^ 3) := by rw [h27]; ring
      rw [hfact]
      exact mul_ne_zero (by norm_num) (ne_of_gt hdenorig)
    rw [hnum, hDR, eq_div_iff (div_ne_zero (ne_of_gt hdenorig) hpow)]
    field_simp [ne_of_gt hdenorig, hpow, hdscaled]
    have hX : ((2 : ℝ) ^ 3 * (2 * W - zp) - 3 ^ 3) ≠ 0 := by
      have hXeq : (2 : ℝ) ^ 3 * (2 * W - zp) - 3 ^ 3
          = -27 + W * 16 - zp * 8 := by ring
      rw [hXeq]
      exact hdscaled
    exact div_self hX
  rw [heq]
  exact an_s3_le zp ((1 / 2) ^ delta) hz hepos he

theorem hcase_s3 (delta d D : ℕ) (z : ℝ) (hD : 3 ≤ D)
    (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (hzcase : (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) :
    (2 < z ∧ z ≤ 3 ∧ ¬ ((3 : ℕ) = 2 ∨ (3 = 3 ∧ 1 = 1)))
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3))
          ≤ 1 / 8 + 11 / (64 * (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) + 1 / 144
        ∧ (1 / 144 : ℝ) ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3))
          ≤ 1 / 8 + 11 / (64 * (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) + 1 / 144
        ∧ (1 / 144 : ℝ) ≤ 5 / 96) := by
  have hbound := an_s3_bound delta d D hD hdelta hzp
  rcases hzcase with h | h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, hbound, le_refl _⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2, hbound, by norm_num⟩)

theorem cdea_le_max_sandwich_counts_stage66_s3 (delta d : ℕ) (c : ℝ)
    {z zstar W Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ 1
      < ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hzcase : (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) :
    betaA 1 (betaE 3 (betaD d c (betaC (3 + delta) c 0)))
      ≤ max (betaE 3 (betaD d c (betaC (3 + delta) c (betaA 1 0))))
          (max (betaC (3 + delta) c (betaA 1 (betaE 3 (betaD d c 0))))
            (betaE (3 + 1) (betaD (d - 1) c
              (betaC (3 + delta + 1) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) ((2 * (3 / 2 : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D := by
  have hzp2 : (2 : ℝ) < ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta) := by
    have h : (2 : ℝ) ^ 1 = 2 := by norm_num
    rwa [h] at hzp
  exact @cdea_le_max_sandwich_counts_stage65 3 delta d 1 c z
    (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)) zstar W Wstar (1 / 144) D had (by norm_num) (by norm_num)
    (by omega) hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
    (hcase_s3 delta d D z hD hdelta hzp2 hzcase)

#print axioms an_s3_le
#print axioms an_s3_bound
#print axioms hcase_s3
#print axioms cdea_le_max_sandwich_counts_stage66_s3
end CollatzConjecture.ThrDExtremalityStage66
