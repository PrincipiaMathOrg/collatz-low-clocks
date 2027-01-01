import Mathlib

/- ECDA elimination for delta >= 2 (lean-fafe15e0e595 stage 2),
from n-f5a30c28f6 case (3), subcase t=d. Abstract exact arithmetic
only: affine steps A/C/D/E iterated from 0 in written order.
Partner s+d (counts a', g+d, 0, s+d) versus ECDA(a'+d, g, d, s):
DEAC and EACD gaps both equal
  (c+2)(1-X)+2Xc-(c+2)Y/2^d+4XY-X(3/2)^d(c(2-Y)+2Y),
X=(1/2)^(a'+d), Y=(1/2)^g. Positivity under the explicit bounds
X<=1/4, Y<=1/4, 0<=c<2/7, X(3/2)^d<=9/16, Y/2^d<=1/8, plus the
exact a=d=1 value 1+Y(c/4-1/2).
NOT established: supplying those bounds from a>=2/d<=a/g>=2 in the
assembly, case (3) t=a<d (s=0,1), full max-over-sprime statement,
ChartAsk/flip realisation, Q(B) consumer, persistence, Gamma. -/

namespace EcdaDeltaGe2Stage2

noncomputable def stepA (v : ℝ) : ℝ := (v - 2) / 2
noncomputable def stepC (c v : ℝ) : ℝ := (v + c) / 2
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

noncomputable def betaECDA (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepA^[a] ((stepD c)^[d] ((stepC c)^[g] (stepE^[e] 0)))
noncomputable def betaEACD (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepD c)^[d] ((stepC c)^[g] (stepA^[a] (stepE^[e] 0)))
noncomputable def betaDEAC (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepC c)^[g] (stepA^[a] (stepE^[e] ((stepD c)^[d] 0)))

theorem iterA (a : ℕ) (v : ℝ) :
    stepA^[a] v = (1 / 2 : ℝ) ^ a * v - 2 + 2 * (1 / 2 : ℝ) ^ a := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepA, pow_succ]
      ring

theorem iterC (g : ℕ) (c v : ℝ) :
    (stepC c)^[g] v = (1 / 2 : ℝ) ^ g * v + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing v with
  | zero => simp
  | succ g ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepC, pow_succ]
      ring

theorem iterD (d : ℕ) (c v : ℝ) :
    (stepD c)^[d] v = (3 / 2 : ℝ) ^ d * v + c * ((3 / 2 : ℝ) ^ d - 1) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepD, pow_succ]
      ring

theorem iterE (e : ℕ) (v : ℝ) :
    stepE^[e] v = (3 / 2 : ℝ) ^ e * v - 2 * (3 / 2 : ℝ) ^ e + 2 := by
  induction e generalizing v with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepE, pow_succ]
      ring


theorem deac_partner_sub_ecda (a' g d s : ℕ) (c : ℝ) :
    betaDEAC a' (g + d) 0 (s + d) c - betaECDA (a' + d) g d s c
      = (c + 2) * (1 - (1 / 2 : ℝ) ^ (a' + d))
        + 2 * (1 / 2 : ℝ) ^ (a' + d) * c
        - (c + 2) * ((1 / 2 : ℝ) ^ g / 2 ^ d)
        + 4 * (1 / 2 : ℝ) ^ (a' + d) * (1 / 2 : ℝ) ^ g
        - (1 / 2 : ℝ) ^ (a' + d) * (3 / 2 : ℝ) ^ d
          * (c * (2 - (1 / 2 : ℝ) ^ g) + 2 * (1 / 2 : ℝ) ^ g) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE]
  simp only [pow_add, pow_zero]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hK : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by
    rw [← mul_pow]; norm_num
  field_simp [h2d]
  linear_combination -(c + 2) * (1 / 2 : ℝ) ^ g * hK

theorem eacd_partner_sub_ecda (a' g d s : ℕ) (c : ℝ) :
    betaEACD a' (g + d) 0 (s + d) c - betaECDA (a' + d) g d s c
      = (c + 2) * (1 - (1 / 2 : ℝ) ^ (a' + d))
        + 2 * (1 / 2 : ℝ) ^ (a' + d) * c
        - (c + 2) * ((1 / 2 : ℝ) ^ g / 2 ^ d)
        + 4 * (1 / 2 : ℝ) ^ (a' + d) * (1 / 2 : ℝ) ^ g
        - (1 / 2 : ℝ) ^ (a' + d) * (3 / 2 : ℝ) ^ d
          * (c * (2 - (1 / 2 : ℝ) ^ g) + 2 * (1 / 2 : ℝ) ^ g) := by
  unfold betaEACD betaECDA
  simp only [iterA, iterC, iterD, iterE]
  simp only [pow_add, pow_zero]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hK : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by
    rw [← mul_pow]; norm_num
  field_simp [h2d]
  linear_combination -(c + 2) * (1 / 2 : ℝ) ^ g * hK

theorem partner_gap_pos (X Y W T c : ℝ)
    (hX0 : 0 ≤ X) (hX : X ≤ 1 / 4)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc : c < 2 / 7)
    (hXW0 : 0 ≤ X * W) (hXW : X * W ≤ 9 / 16)
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 8) :
    0 < (c + 2) * (1 - X) + 2 * X * c - (c + 2) * T + 4 * X * Y
      - X * W * (c * (2 - Y) + 2 * Y) := by
  have h1 : (3 / 2 : ℝ) ≤ (c + 2) * (1 - X) := by
    have h := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ c + 2 by linarith)
      (show (0 : ℝ) ≤ 1 - X by linarith)
    nlinarith
  have h2 : (c + 2) * T ≤ 2 / 7 := by
    have h := mul_le_mul (show c + 2 ≤ 16 / 7 by linarith) hT hT0
      (by linarith)
    nlinarith
  have hbrack0 : (0 : ℝ) ≤ c * (2 - Y) + 2 * Y := by
    have h := mul_nonneg hc0 (show (0 : ℝ) ≤ 2 - Y by linarith)
    linarith
  have hbrack : c * (2 - Y) + 2 * Y ≤ 15 / 14 := by
    have h := mul_le_mul_of_nonneg_right hc.le
      (show (0 : ℝ) ≤ 2 - Y by linarith)
    nlinarith
  have h3 : X * W * (c * (2 - Y) + 2 * Y) ≤ 135 / 224 := by
    have h := mul_le_mul hXW hbrack hbrack0 (by norm_num)
    nlinarith
  have h4 : (0 : ℝ) ≤ 2 * X * c + 4 * X * Y := by positivity
  linarith

theorem ecda_lt_deac_partner (a' g d s : ℕ) (c : ℝ)
    (hX : (1 / 2 : ℝ) ^ (a' + d) ≤ 1 / 4)
    (hY : (1 / 2 : ℝ) ^ g ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc : c < 2 / 7)
    (hXW : (1 / 2 : ℝ) ^ (a' + d) * (3 / 2 : ℝ) ^ d ≤ 9 / 16)
    (hT : (1 / 2 : ℝ) ^ g / 2 ^ d ≤ 1 / 8) :
    betaECDA (a' + d) g d s c < betaDEAC a' (g + d) 0 (s + d) c := by
  have hpos := partner_gap_pos ((1 / 2 : ℝ) ^ (a' + d)) ((1 / 2 : ℝ) ^ g)
    ((3 / 2 : ℝ) ^ d) ((1 / 2 : ℝ) ^ g / 2 ^ d) c
    (by positivity) hX (by positivity) hY hc0 hc
    (by positivity) hXW
    (by positivity) hT
  have hid := deac_partner_sub_ecda a' g d s c
  linarith

theorem partner_gap_a_eq_d_eq_one (g s : ℕ) (c : ℝ) :
    betaDEAC 0 (g + 1) 0 (s + 1) c - betaECDA (0 + 1) g 1 s c
      = 1 + (1 / 2 : ℝ) ^ g * (c / 4 - 1 / 2) := by
  rw [deac_partner_sub_ecda]
  simp only [zero_add, pow_one]
  ring

end EcdaDeltaGe2Stage2
