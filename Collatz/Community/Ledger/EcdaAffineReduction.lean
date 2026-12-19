import Mathlib

/-!
[lean-b] EcdaAffineReduction: stage 1 of lean-26fc1fdc4cdf
(Q(B) ECDA elimination, paper n-fc8c8e6903 / n-9d6ae5719f).
Abstract affine-in-U reduction for a <= d, c in [0, 2/3]:
partner diffs E1 = EACD-ECDA, D = DEAC-ECDA, M = ACDE(s+a)-ECDA
are affine in U with the coefficients below (identification of
these expressions with the order values is a caller hypothesis,
NOT proved here; d<a and c>=2/3 cases and the (s,delta)
classification are the remainder of lean-26fc1fdc4cdf).

HYGIENE: case (1,1) mU in n-9d6ae5719f and in
audit/verify_thinking_e_qb_ecda_elimination.py is written
3c - X(7c-1)/4, which is inconsistent with the general definition
mU = -2cX + 2cV + XY(2-c)(V-1) at Y=1/4, V=3/2.  The correct value
is 3c + X(2-17c)/8 (theorem case11_mU_eq), and N > 0 still holds,
with margin 549/23716 (theorem case11_N_pos).
-/

namespace CollatzConjecture.EcdaAffineReduction

/-- Common U=1 value of E1 and D. -/
def D1 (A X Y : ℝ) : ℝ := A * (1 - X) * (1 - Y)

/-- U-coefficient of E1. -/
def eU (c A X Y : ℝ) : ℝ := (1 - X) * (2 * c - Y * A)

/-- U-coefficient of D. -/
def dU (c A X Y V : ℝ) : ℝ := X * (-2 * c + Y * (A * V - 2 + c))

/-- U=1 value of M. -/
def M1 (c A X Y V P : ℝ) : ℝ :=
  4 - X * (2 - c) - 2 * c * X - A * P * V + 2 * c * V
    + X * Y * (2 - c) * (V - 1)

/-- U-coefficient of M. -/
def mU (c X Y V : ℝ) : ℝ := -2 * c * X + 2 * c * V + X * Y * (2 - c) * (V - 1)

theorem d1_nonneg {A X Y : ℝ} (hA : 0 ≤ A) (hX : X ≤ 1) (hY : Y ≤ 1) :
    0 ≤ D1 A X Y := by
  unfold D1
  exact mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)

theorem e1_nonneg_of_eU_nonneg {c A X Y U : ℝ}
    (hA : 0 ≤ A) (hX : X ≤ 1) (hY : Y ≤ 1) (hU : 1 ≤ U)
    (he : 0 ≤ eU c A X Y) :
    0 ≤ D1 A X Y + (U - 1) * eU c A X Y := by
  have h1 := d1_nonneg hA hX hY
  have h2 : 0 ≤ (U - 1) * eU c A X Y := mul_nonneg (by linarith) he
  linarith

theorem d_nonneg_of_dU_nonneg {c A X Y V U : ℝ}
    (hA : 0 ≤ A) (hX : X ≤ 1) (hY : Y ≤ 1) (hU : 1 ≤ U)
    (hd : 0 ≤ dU c A X Y V) :
    0 ≤ D1 A X Y + (U - 1) * dU c A X Y V := by
  have h1 := d1_nonneg hA hX hY
  have h2 : 0 ≤ (U - 1) * dU c A X Y V := mul_nonneg (by linarith) hd
  linarith

theorem e1_eq_zero_of_X_eq_one {c A Y U : ℝ} :
    D1 A 1 Y + (U - 1) * eU c A 1 Y = 0 := by
  unfold D1 eU
  ring

theorem dU_nonneg_of_c_eq_zero {A X Y V : ℝ}
    (hA : A = 2) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hV : 1 ≤ V) :
    0 ≤ dU 0 A X Y V := by
  unfold dU
  rw [hA]
  have h : (0:ℝ) ≤ X * (Y * (2 * V - 2)) :=
    mul_nonneg hX (mul_nonneg hY (by linarith))
  have heq : X * (-2 * (0:ℝ) + Y * (2 * V - 2 + 0)) = X * (Y * (2 * V - 2)) := by
    ring
  rw [heq]
  exact h

theorem two_c_lt_of_eU_neg {c A X Y : ℝ} (hX : X < 1)
    (he : eU c A X Y < 0) : 2 * c < Y * A := by
  unfold eU at he
  have h : 2 * c - Y * A < 0 := by
    by_contra hcon
    push_neg at hcon
    have : 0 ≤ (1 - X) * (2 * c - Y * A) :=
      mul_nonneg (by linarith) hcon
    linarith
  linarith

theorem dU_neg_iff {c A X Y V : ℝ} (hX : 0 < X) :
    dU c A X Y V < 0 ↔ Y * (A * V - 2 + c) < 2 * c := by
  unfold dU
  constructor
  · intro h
    have h2 : -2 * c + Y * (A * V - 2 + c) < 0 := by
      by_contra hcon
      push_neg at hcon
      have : 0 ≤ X * (-2 * c + Y * (A * V - 2 + c)) :=
        mul_nonneg (le_of_lt hX) hcon
      linarith
    linarith
  · intro h
    have h2 : -2 * c + Y * (A * V - 2 + c) < 0 := by linarith
    have := mul_neg_of_pos_of_neg hX h2
    exact this

/-- Remaining-case reduction: eU < 0 and dU < 0 with V > 1 force V + Y < 2. -/
theorem v_add_y_lt_two {c A X Y V : ℝ}
    (hc : 0 < c) (hA : A = c + 2) (hV : 1 < V)
    (h1 : 2 * c < Y * A) (h2 : Y * (A * V - 2 + c) < 2 * c) :
    V + Y < 2 := by
  have hdecomp : Y * (A * V - 2 + c) = Y * A * (V - 1) + 2 * c * Y := by
    rw [hA]; ring
  rw [hdecomp] at h2
  have h3 : 2 * c * (V - 1) < Y * A * (V - 1) := by
    have := mul_lt_mul_of_pos_right h1 (by linarith : (0:ℝ) < V - 1)
    linarith [this]
  nlinarith [h2, h3, hc]

/-- Weighted combo: if dU < 0 < mU and N = mU*D1 - dU*M1 ≥ 0,
then max D M ≥ 0 for every U (the U-terms cancel exactly). -/
theorem weighted_max_nonneg {d m D1v M1v U : ℝ}
    (hd : d < 0) (hm : 0 < m) (hN : 0 ≤ m * D1v - d * M1v) :
    0 ≤ max (D1v + (U - 1) * d) (M1v + (U - 1) * m) := by
  by_contra hcon
  push_neg at hcon
  have hD : D1v + (U - 1) * d < 0 := lt_of_le_of_lt (le_max_left _ _) hcon
  have hM : M1v + (U - 1) * m < 0 := lt_of_le_of_lt (le_max_right _ _) hcon
  have h1 : m * (D1v + (U - 1) * d) < 0 := mul_neg_of_pos_of_neg hm hD
  have h2 : 0 < d * (M1v + (U - 1) * m) := mul_pos_of_neg_of_neg hd hM
  have heq : m * (D1v + (U - 1) * d) - d * (M1v + (U - 1) * m)
      = m * D1v - d * M1v := by ring
  linarith

theorem case00_d_eq_zero {c A X U : ℝ} (hA : A = c + 2) :
    D1 A X 1 + (U - 1) * dU c A X 1 1 = 0 := by
  unfold D1 dU
  rw [hA]
  ring

/-- Case (s,delta) = (0,1): Y = 1/2, V = 1.  N = c * bracket > 0.
The disjunction is a = 1 (X = 1/2, P = 3/2) or a ≥ 2
(X ≤ 1/4, X*P = (3/4)^a ≤ 9/16). -/
theorem case01_N_pos {c A X P : ℝ}
    (hc : 0 < c) (hc2 : c ≤ 2 / 3) (hA : A = c + 2)
    (hX : 0 < X) (hX2 : X ≤ 1 / 2)
    (hcase : (X = 1 / 2 ∧ P = 3 / 2) ∨ (X ≤ 1 / 4 ∧ X * P ≤ 9 / 16)) :
    0 < mU c X (1 / 2) 1 * D1 A X (1 / 2)
      - dU c A X (1 / 2) 1 * M1 c A X (1 / 2) 1 P := by
  have heq : mU c X (1 / 2) 1 * D1 A X (1 / 2)
        - dU c A X (1 / 2) 1 * M1 c A X (1 / 2) 1 P
      = c * (A * (1 - X) ^ 2 + X * (4 + 2 * c - X * (2 + c)) - A * X * P) := by
    unfold mU D1 dU M1
    rw [hA]
    ring
  rw [heq]
  apply mul_pos hc
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hX4, hXP⟩
  · rw [hA]; nlinarith [hc]
  · have hsq : (9:ℝ) / 16 ≤ (1 - X) ^ 2 := by nlinarith [hX, hX4]
    have hApos : (0:ℝ) < A := by rw [hA]; linarith
    have hterm : 0 < X * (4 + 2 * c - X * (2 + c)) := by
      apply mul_pos hX
      nlinarith [hc, hc2, hX, hX4, mul_le_mul_of_nonneg_left hc2 (by linarith : (0:ℝ) ≤ X)]
    have hdiff : 0 ≤ A * (1 - X) ^ 2 - A * X * P := by
      have h1 : A * (9 / 16) ≤ A * (1 - X) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt hApos)
      have h2 : A * X * P ≤ A * (9 / 16) := by
        have := mul_le_mul_of_nonneg_left hXP (le_of_lt hApos)
        linarith [this]
      linarith
    linarith

/-- Corrected case (1,1) mU value (see header hygiene note). -/
theorem case11_mU_eq {c X : ℝ} :
    mU c X (1 / 4) (3 / 2) = 3 * c + X * (2 - 17 * c) / 8 := by
  unfold mU
  ring

/-- Case (s,delta) = (1,1): Y = 1/4, V = 3/2, c in (2/11, 2/7),
X in (0, 1/2], X*P ≤ 3/4.  Corrected N > 549/23716 > 0. -/
theorem case11_N_pos {c A X P : ℝ}
    (hc1 : 2 / 11 < c) (hc2 : c < 2 / 7) (hA : A = c + 2)
    (hX : 0 < X) (hX2 : X ≤ 1 / 2) (hP : 0 ≤ P) (hXP : X * P ≤ 3 / 4) :
    0 < mU c X (1 / 4) (3 / 2) * D1 A X (1 / 4)
      - dU c A X (1 / 4) (3 / 2) * M1 c A X (1 / 4) (3 / 2) P := by
  have hmU_eq := case11_mU_eq (c := c) (X := X)
  have hD1_eq : D1 A X (1 / 4) = 3 * A * (1 - X) / 4 := by
    unfold D1; ring
  have hdU_eq : dU c A X (1 / 4) (3 / 2) = X * (1 / 4 - 11 * c / 8) := by
    unfold dU; rw [hA]; ring
  have hM1_eq : M1 c A X (1 / 4) (3 / 2) P
      = (4 + 3 * c - X * (14 + 9 * c) / 8) - 3 * A * P / 2 := by
    unfold M1; ring
  rw [hmU_eq, hD1_eq, hdU_eq, hM1_eq]
  -- mU > 21/44
  have hmU : (21:ℝ) / 44 < 3 * c + X * (2 - 17 * c) / 8 := by
    have hprod : (0:ℝ) ≤ (1 / 2 - X) * (17 * c - 2) := by
      apply mul_nonneg <;> linarith
    nlinarith [hprod, hc1]
  -- D1 > 9/11
  have hD1 : (9:ℝ) / 11 < 3 * A * (1 - X) / 4 := by
    rw [hA]
    have hprod : (0:ℝ) ≤ (c - 2 / 11) * (1 / 2 - X) := by
      apply mul_nonneg <;> linarith
    nlinarith [hprod, hc1, hX2]
  have hprod_pos : (189:ℝ) / 484
      < (3 * c + X * (2 - 17 * c) / 8) * (3 * A * (1 - X) / 4) := by
    have h := mul_lt_mul'' hmU hD1 (by norm_num) (by norm_num)
    nlinarith [h]
  -- negative part bound: -(dU) * M1 ≥ -18/49
  have hneg_dU : (0:ℝ) ≤ -(X * (1 / 4 - 11 * c / 8)) := by
    have : X * (1 / 4 - 11 * c / 8) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt hX)
      linarith
    linarith
  have hQ : (0:ℝ) < 4 + 3 * c - X * (14 + 9 * c) / 8 := by
    nlinarith [hc1, hc2, hX, hX2,
      mul_le_mul_of_nonneg_left (le_of_lt hc2) (by linarith : (0:ℝ) ≤ X)]
  have hApos : (0:ℝ) < A := by rw [hA]; linarith
  have hneg_bound : (-(X * (1 / 4 - 11 * c / 8))) * (3 * A * P / 2) ≤ 18 / 49 := by
    have hf1 : (11 * c / 8 - 1 / 4) ≤ 1 / 7 := by linarith
    have hf1' : (0:ℝ) ≤ 11 * c / 8 - 1 / 4 := by linarith
    have hA2 : A ≤ 16 / 7 := by rw [hA]; linarith
    have heq : (-(X * (1 / 4 - 11 * c / 8))) * (3 * A * P / 2)
        = (11 * c / 8 - 1 / 4) * (X * P) * (3 * A / 2) := by ring
    rw [heq]
    have step1 : (11 * c / 8 - 1 / 4) * (X * P) ≤ (1 / 7) * (3 / 4) := by
      apply mul_le_mul hf1 hXP (mul_nonneg (le_of_lt hX) hP) (by norm_num)
    have step2 : (11 * c / 8 - 1 / 4) * (X * P) * (3 * A / 2)
        ≤ ((1 / 7) * (3 / 4)) * (3 * (16 / 7) / 2) := by
      apply mul_le_mul step1 (by linarith [hA2]) (by linarith [hApos])
        (by norm_num)
    nlinarith [step2]
  have hexpand : (3 * c + X * (2 - 17 * c) / 8) * (3 * A * (1 - X) / 4)
        - X * (1 / 4 - 11 * c / 8)
          * ((4 + 3 * c - X * (14 + 9 * c) / 8) - 3 * A * P / 2)
      = (3 * c + X * (2 - 17 * c) / 8) * (3 * A * (1 - X) / 4)
        + (-(X * (1 / 4 - 11 * c / 8))) * (4 + 3 * c - X * (14 + 9 * c) / 8)
        - (-(X * (1 / 4 - 11 * c / 8))) * (3 * A * P / 2) := by ring
  rw [hexpand]
  have hmid : (0:ℝ) ≤ (-(X * (1 / 4 - 11 * c / 8)))
      * (4 + 3 * c - X * (14 + 9 * c) / 8) :=
    mul_nonneg hneg_dU (le_of_lt hQ)
  nlinarith [hprod_pos, hmid, hneg_bound]

end CollatzConjecture.EcdaAffineReduction
