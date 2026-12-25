import Mathlib

/- [lean-e] Stage 1 of lean-8416eebc1ba8: Q(B) CDEA per-delta
thresholds D=3..8 (abstract). Abstract diffs, weighted identity,
prod<=1 case, diffM tail case, exact threshold table and tail
inequalities. Finite box and beta identification NOT in this stage;
identifications are caller hypotheses. Paper/script:
audit/verify_thinking_e_qb_cdea_per_delta.py ALL PASS. -/

namespace CollatzConjecture.QBCdeaPerDelta

/-- D_A = ACDE(s) - CDEA(s) right-hand side, W = U*V. -/
def diffA (c A X Y U V : ℝ) : ℝ :=
  (1 - X) * (U * V * (2 * c - Y * A) - V * A + 4)

/-- D_D = DEAC(s) - CDEA(s) right-hand side. -/
def diffD (c A X Y U V : ℝ) : ℝ :=
  (1 - Y) * (A - 4 * X + V * X * (A - 2 * c * U))

/-- D_M = EACD(s') - CDEA(s) right-hand side in abstract variables:
X=2^-a, U=(3/2)^d, V=(3/2)^s, A=c+2 at caller. -/
noncomputable def diffM (c A X V U : ℝ) (a : ℕ) : ℝ :=
  (1 - X) * (2 * c * (V * U) + 4) - A * V * ((3 / 2) ^ a - X)

/-- Exact per-delta thresholds thr_D for D=3..8. -/
noncomputable def thr : ℕ → ℝ
  | 3 => 5120 / 172539
  | 4 => 1193954 / 66903183
  | 5 => 8192 / 949221
  | 6 => 32768 / 8579853
  | 7 => 131072 / 77366133
  | 8 => 2592958390 / 2377941263397
  | _ => 0

/-- Tail exponents T_D: d-a >= T_D is the tail case. -/
def tailT : ℕ → ℕ
  | 3 => 10
  | 4 => 11
  | 5 => 13
  | 6 => 15
  | 7 => 17
  | 8 => 18
  | _ => 0

theorem weighted_identity (c A X Y U V : ℝ) :
    X * (U * V * (2 * c - Y * A) - V * A + 4)
      + (A - 4 * X + V * X * (A - 2 * c * U))
      = A * (1 - X * U * V * Y) := by
  ring

theorem max_diff_nonneg_of_prod_le_one {c A X Y U V : ℝ}
    (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hX : X < 1) (hY : Y < 1)
    (hprod : X * U * V * Y ≤ 1) :
    0 ≤ max (diffA c A X Y U V) (diffD c A X Y U V) := by
  by_contra hcon
  push_neg at hcon
  have hconA : diffA c A X Y U V < 0 :=
    lt_of_le_of_lt (le_max_left _ _) hcon
  have hconD : diffD c A X Y U V < 0 :=
    lt_of_le_of_lt (le_max_right _ _) hcon
  have hbA : U * V * (2 * c - Y * A) - V * A + 4 < 0 := by
    by_contra hb
    push_neg at hb
    unfold diffA at hconA
    have hnn := mul_nonneg (show (0 : ℝ) ≤ 1 - X by linarith) hb
    linarith
  have hbD : A - 4 * X + V * X * (A - 2 * c * U) < 0 := by
    by_contra hb
    push_neg at hb
    unfold diffD at hconD
    have hnn := mul_nonneg (show (0 : ℝ) ≤ 1 - Y by linarith) hb
    linarith
  have hid := weighted_identity c A X Y U V
  have hXb : X * (U * V * (2 * c - Y * A) - V * A + 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hX0 (le_of_lt hbA)
  have hrhs : (0 : ℝ) ≤ A * (1 - X * U * V * Y) :=
    mul_nonneg hA (by linarith)
  linarith

/-- Consumer form, prod<=1 case: some same-s partner is at least
CDEA(s). Identification itself NOT established. -/
theorem exists_partner_ge_of_prod_le_one
    {c A X Y U V bCDEA bACDE bDEAC : ℝ}
    (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hX : X < 1) (hY : Y < 1)
    (hprod : X * U * V * Y ≤ 1)
    (hidA : bACDE = bCDEA + diffA c A X Y U V)
    (hidD : bDEAC = bCDEA + diffD c A X Y U V) :
    bCDEA ≤ max bACDE bDEAC := by
  have h : 0 ≤ max (diffA c A X Y U V) (diffD c A X Y U V) :=
    max_diff_nonneg_of_prod_le_one hA hX0 hX hY hprod
  rcases le_max_iff.mp h with hA' | hD'
  · exact le_trans (by linarith : bCDEA ≤ bACDE) (le_max_left _ _)
  · exact le_trans (by linarith : bCDEA ≤ bDEAC) (le_max_right _ _)

theorem diffM_eq_tail_add (c A V T : ℝ) (a : ℕ) :
    diffM c A ((1 / 2) ^ a) V ((3 / 2) ^ a * T) a
      = V * (3 / 2) ^ a
          * ((1 - (1 / 2) ^ a) * 2 * c * T - A * (1 - (1 / 3) ^ a))
        + 4 * (1 - (1 / 2) ^ a) := by
  have h : (3 / 2 : ℝ) ^ a * (1 / 3) ^ a = (1 / 2) ^ a := by
    rw [← mul_pow]; norm_num
  unfold diffM
  linear_combination -A * V * h

theorem diffM_nonneg_of_bracket (c A V T : ℝ) (a : ℕ)
    (hV : 0 ≤ V)
    (hbracket : A * (1 - (1 / 3) ^ a)
      ≤ (1 - (1 / 2) ^ a) * 2 * c * T) :
    0 ≤ diffM c A ((1 / 2) ^ a) V ((3 / 2) ^ a * T) a := by
  rw [diffM_eq_tail_add]
  have hpow : (0 : ℝ) ≤ (3 / 2) ^ a := by positivity
  have hX : (1 / 2 : ℝ) ^ a ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  have h1 : 0 ≤ V * (3 / 2) ^ a
      * ((1 - (1 / 2) ^ a) * 2 * c * T - A * (1 - (1 / 3) ^ a)) :=
    mul_nonneg (mul_nonneg hV hpow) (by linarith)
  linarith

/-- Factor bound for a >= 1: (1-3^-a)/(1-2^-a) <= 4/3, division-free. -/
theorem one_sub_third_pow_le {a : ℕ} (ha : 1 ≤ a) :
    1 - (1 / 3 : ℝ) ^ a ≤ 4 / 3 * (1 - (1 / 2 : ℝ) ^ a) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · norm_num
  · have ht : (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 := by
            apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
            omega
        _ = 1 / 4 := by norm_num
    have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ a := by positivity
    linarith

/-- Tail consumer: c >= thr, division-free tail inequality at thr,
P=(3/2)^t with t>=T, a>=1 gives diffM >= 0 (A=c+2). -/
theorem diffM_nonneg_of_tail {c th P : ℝ} {a : ℕ} {V : ℝ}
    (ha : 1 ≤ a) (hV : 0 ≤ V) (hth : 0 < th) (hc : th ≤ c)
    (hP : (2 / 3 : ℝ) ≤ P)
    (htail : (2 / 3) * (th + 2) ≤ th * P) :
    0 ≤ diffM c (c + 2) ((1 / 2) ^ a) V ((3 / 2) ^ a * P) a := by
  apply diffM_nonneg_of_bracket
  · exact hV
  · have hX : (0 : ℝ) ≤ 1 - (1 / 2) ^ a := by
      have hle : (1 / 2 : ℝ) ^ a ≤ 1 := by
        apply pow_le_one₀ <;> norm_num
      linarith
    have hA : (0 : ℝ) ≤ c + 2 := by linarith
    have hkey : (4 / 3) * (c + 2) ≤ 2 * c * P := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc)
        (show (0 : ℝ) ≤ P - 2 / 3 by linarith), htail]
    calc (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
        ≤ (c + 2) * (4 / 3 * (1 - (1 / 2) ^ a)) :=
          mul_le_mul_of_nonneg_left (one_sub_third_pow_le ha) hA
      _ = (1 - (1 / 2) ^ a) * ((4 / 3) * (c + 2)) := by ring
      _ ≤ (1 - (1 / 2) ^ a) * (2 * c * P) :=
          mul_le_mul_of_nonneg_left hkey hX
      _ = (1 - (1 / 2) ^ a) * 2 * c * P := by ring

theorem thr3_pos : 0 < thr 3 := by unfold thr; norm_num
theorem thr4_pos : 0 < thr 4 := by unfold thr; norm_num
theorem thr5_pos : 0 < thr 5 := by unfold thr; norm_num
theorem thr6_pos : 0 < thr 6 := by unfold thr; norm_num
theorem thr7_pos : 0 < thr 7 := by unfold thr; norm_num
theorem thr8_pos : 0 < thr 8 := by unfold thr; norm_num

theorem thr3_lt_two : thr 3 < 2 := by unfold thr; norm_num
theorem thr4_lt_two : thr 4 < 2 := by unfold thr; norm_num
theorem thr5_lt_two : thr 5 < 2 := by unfold thr; norm_num
theorem thr6_lt_two : thr 6 < 2 := by unfold thr; norm_num
theorem thr7_lt_two : thr 7 < 2 := by unfold thr; norm_num
theorem thr8_lt_two : thr 8 < 2 := by unfold thr; norm_num

theorem thr4_lt_thr3 : thr 4 < thr 3 := by unfold thr; norm_num
theorem thr5_lt_thr4 : thr 5 < thr 4 := by unfold thr; norm_num
theorem thr6_lt_thr5 : thr 6 < thr 5 := by unfold thr; norm_num
theorem thr7_lt_thr6 : thr 7 < thr 6 := by unfold thr; norm_num
theorem thr8_lt_thr7 : thr 8 < thr 7 := by unfold thr; norm_num

/-- Division-free tail inequalities:
(2/3)(thr_D+2) <= thr_D * (3/2)^(tailT D), D=3..8. -/
theorem tail3 : (2 / 3) * (thr 3 + 2) ≤ thr 3 * (3 / 2) ^ tailT 3 := by
  unfold thr tailT; norm_num
theorem tail4 : (2 / 3) * (thr 4 + 2) ≤ thr 4 * (3 / 2) ^ tailT 4 := by
  unfold thr tailT; norm_num
theorem tail5 : (2 / 3) * (thr 5 + 2) ≤ thr 5 * (3 / 2) ^ tailT 5 := by
  unfold thr tailT; norm_num
theorem tail6 : (2 / 3) * (thr 6 + 2) ≤ thr 6 * (3 / 2) ^ tailT 6 := by
  unfold thr tailT; norm_num
theorem tail7 : (2 / 3) * (thr 7 + 2) ≤ thr 7 * (3 / 2) ^ tailT 7 := by
  unfold thr tailT; norm_num
theorem tail8 : (2 / 3) * (thr 8 + 2) ≤ thr 8 * (3 / 2) ^ tailT 8 := by
  unfold thr tailT; norm_num

end CollatzConjecture.QBCdeaPerDelta
