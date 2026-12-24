import Mathlib

/-!
[lean-b] Stage 1+tail of lean-a00ef2e973bd
(Q(B) max-over-s CDEA elimination sharp c >= 32/117 / 4886/30501,
paper n-5b6024e616).  Weighted identity and the X*U*V*Y <= 1 case.
Identification of diffs with beta order values is a caller hypothesis.
Tail D_M decomposition and concrete delta0/1 brackets included; finite box and range case-split NOT in this stage.
-/

namespace CollatzConjecture.QBCdeaMaxOverS

/-- D_A = ACDE(s) - CDEA(s) right-hand side, W = U*V. -/
noncomputable def diffA (c A X Y U V : ℝ) : ℝ :=
  (1 - X) * (U * V * (2 * c - Y * A) - V * A + 4)

/-- D_D = DEAC(s) - CDEA(s) right-hand side. -/
noncomputable def diffD (c A X Y U V : ℝ) : ℝ :=
  (1 - Y) * (A - 4 * X + V * X * (A - 2 * c * U))

/-- Weighted identity: X * (D_A / (1-X)) + D_D / (1-Y) = A * (1 - X*U*V*Y),
stated without division. -/
theorem weighted_identity (c A X Y U V : ℝ) :
    X * (U * V * (2 * c - Y * A) - V * A + 4)
      + (A - 4 * X + V * X * (A - 2 * c * U))
      = A * (1 - X * U * V * Y) := by
  ring

/-- If X*U*V*Y <= 1 then max D_A D_D >= 0 (same-s partners suffice). -/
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
    have := mul_nonneg (show (0:ℝ) ≤ 1 - X by linarith) hb
    linarith [hconA]
  have hbD : A - 4 * X + V * X * (A - 2 * c * U) < 0 := by
    by_contra hb
    push_neg at hb
    unfold diffD at hconD
    have := mul_nonneg (show (0:ℝ) ≤ 1 - Y by linarith) hb
    linarith [hconD]
  have hid := weighted_identity c A X Y U V
  have hXb : X * (U * V * (2 * c - Y * A) - V * A + 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hX0 (le_of_lt hbA)
  have hrhs : (0:ℝ) ≤ A * (1 - X * U * V * Y) :=
    mul_nonneg hA (by linarith)
  linarith

/-- Consumer form: with partner identifications as caller hypotheses,
    some same-s partner (ACDE(s) or DEAC(s)) is at least CDEA(s)
    whenever X*U*V*Y <= 1.  Identification itself NOT established. -/
theorem exists_partner_ge_of_prod_le_one {c A X Y U V bCDEA bACDE bDEAC : ℝ}
    (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hX : X < 1) (hY : Y < 1)
    (hprod : X * U * V * Y ≤ 1)
    (hidA : bACDE = bCDEA + diffA c A X Y U V)
    (hidD : bDEAC = bCDEA + diffD c A X Y U V) :
    bCDEA ≤ max bACDE bDEAC := by
  have h := max_diff_nonneg_of_prod_le_one (c := c) hA hX0 hX hY hprod
  rcases le_max_iff.mp h with hA' | hD'
  · exact le_trans (by linarith : bCDEA ≤ bACDE) (le_max_left _ _)
  · exact le_trans (by linarith : bCDEA ≤ bDEAC) (le_max_right _ _)


/-- D_M right-hand side in abstract variables: X=2^-a, U=(3/2)^d,
    V=(3/2)^s, W=V*U, A=c+2 at caller. -/
noncomputable def diffM (c A X V U : ℝ) (a : ℕ) : ℝ :=
  (1 - X) * (2 * c * (V * U) + 4) - A * V * ((3 / 2) ^ a - X)

/-- Exact tail decomposition when U = (3/2)^a * T (T=(3/2)^(d-a))
    and X = (1/2)^a. -/
theorem diffM_eq_tail_add (c A V T : ℝ) (a : ℕ) :
    diffM c A ((1 / 2) ^ a) V ((3 / 2) ^ a * T) a
      = V * (3 / 2) ^ a
          * ((1 - (1 / 2) ^ a) * 2 * c * T - A * (1 - (1 / 3) ^ a))
        + 4 * (1 - (1 / 2) ^ a) := by
  have h : (3 / 2 : ℝ) ^ a * (1 / 3) ^ a = (1 / 2) ^ a := by
    rw [← mul_pow]; norm_num
  unfold diffM
  linear_combination -A * V * h

/-- Tail nonnegativity from the bracket bound (caller supplies
    (1-2^-a)*2c*T >= A*(1-3^-a), e.g. T >= 243/32 delta0). -/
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

/-- Concrete tail bracket, delta = 0: c >= 32/117, T >= 243/32. -/
theorem tail_bracket_delta0 {c T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 32 / 117 ≤ c) (hT : 243 / 32 ≤ T) :
    (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hX : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ a := by
    have h : (1 / 2 : ℝ) ^ a ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    linarith
  have hfac := one_sub_third_pow_le ha
  have h1 : (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a)) :=
    mul_le_mul_of_nonneg_left hfac (by linarith)
  have hkey : 4 ≤ c * (3 * T - 2) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ c - 32 / 117 by linarith)
      (show (0:ℝ) ≤ T - 243 / 32 by linarith)]
  have h2 : (c + 2) * (4 / 3) ≤ 2 * c * T := by linarith
  have h3 : (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
    calc (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
        = ((c + 2) * (4 / 3)) * (1 - (1 / 2 : ℝ) ^ a) := by ring
      _ ≤ (2 * c * T) * (1 - (1 / 2 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_right h2 hX
      _ = (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by ring
  linarith

/-- Concrete tail bracket, delta = 1: c >= 4886/30501, T >= 729/64. -/
theorem tail_bracket_delta1 {c T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 4886 / 30501 ≤ c) (hT : 729 / 64 ≤ T) :
    (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hX : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ a := by
    have h : (1 / 2 : ℝ) ^ a ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    linarith
  have hfac := one_sub_third_pow_le ha
  have h1 : (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a)) :=
    mul_le_mul_of_nonneg_left hfac (by linarith)
  have hkey : 4 ≤ c * (3 * T - 2) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ c - 4886 / 30501 by linarith)
      (show (0:ℝ) ≤ T - 729 / 64 by linarith)]
  have h2 : (c + 2) * (4 / 3) ≤ 2 * c * T := by linarith
  have h3 : (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
    calc (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
        = ((c + 2) * (4 / 3)) * (1 - (1 / 2 : ℝ) ^ a) := by ring
      _ ≤ (2 * c * T) * (1 - (1 / 2 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_right h2 hX
      _ = (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by ring
  linarith

/-- Tail D_M nonneg, delta = 0 regime (abstract; identification caller hyp). -/
theorem diffM_nonneg_tail_delta0 {c V T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 32 / 117 ≤ c) (hT : 243 / 32 ≤ T) (hV : 0 ≤ V) :
    0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a) V ((3 / 2 : ℝ) ^ a * T) a :=
  diffM_nonneg_of_bracket c (c + 2) V T a hV (tail_bracket_delta0 ha hc hT)

/-- Tail D_M nonneg, delta = 1 regime (abstract; identification caller hyp). -/
theorem diffM_nonneg_tail_delta1 {c V T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 4886 / 30501 ≤ c) (hT : 729 / 64 ≤ T) (hV : 0 ≤ V) :
    0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a) V ((3 / 2 : ℝ) ^ a * T) a :=
  diffM_nonneg_of_bracket c (c + 2) V T a hV (tail_bracket_delta1 ha hc hT)

end CollatzConjecture.QBCdeaMaxOverS
