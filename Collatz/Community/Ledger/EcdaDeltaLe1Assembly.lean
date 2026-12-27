import Mathlib
import Collatz.Community.Ledger.EcdaDeltaGe2Stage1
import Collatz.Community.Ledger.EcdaDeltaGe2Stage3
import Collatz.Community.Ledger.EcdaDeltaGe2Stage4

/-!
ECDA elimination for delta in {0,1}, all c in [0,2) (lean-9e47f97d88b8:
assembly in beta block-order notation).  Abstract exact arithmetic only:
block orders are the affine steps A v=(v-2)/2, C v=(v+c)/2, D v=(3v+c)/2,
E v=(3v-2)/2 iterated from 0 in written chronological order (the
definitions of EcdaDeltaGe2Stage1/3/4, bridged by `rfl`).

Main result `ecda_le_max_deltaLe1`: for naturals r k s delta with
delta <= 1, s <= r, s <= k, real c in [0,2), m = min r k, counts
a = r-s, g = s+delta, d = k-s, e = s:
  ECDA(s) <= max(EACD(s), DEAC(s), ACDE(m)),
ACDE(m) at counts r-m, m+delta, k-m, m.

Case split (independent of the earlier finite box): with
X=(1/2)^a, Y=(1/2)^g, U=(3/2)^d, V=(3/2)^s and
B = -2c + Y((c+2)V - 2 + c) the U-slope factor of DEAC(s)-ECDA(s):
* a = 0, d = 0, or c(2-Y) >= 2Y: EACD(s) (Stage 1 lemmas);
* B >= 0: DEAC(s) (`deac_of_slope`);
* otherwise B >= 0 is forced for delta = 0 (`slope_abs0`, via
  3^s + 1 >= 2^(s+1)) and for delta = 1, s >= 2 (`slope_abs1`, via
  2*3^s + 1 >= 2^(s+2)), so delta = 1 and s <= 1;
* d <= a: DEAC(s) by explicit bounds from X(3/2)^d <= 3/4
  (`dle_s0`, `dle_s1`);
* a < d: U-free crossing identities with ACDE(s+a) = ACDE(m):
  s = 0: 2(1-X)(DEAC-ECDA) + X(ACDE-ECDA) = (c+2)(1-XQ)  (`alt_s0`);
  s = 1: sa(DEAC-ECDA) - sd(ACDE-ECDA) = Q N/64, N > 0  (`alt_s1`),
  with Q=(3/2)^a, sa = Q(24c+2X-17Xc)/8, -sd = QX(11c-2)/8; the ACDE
  U-slope is Q(3c + X(2-17c)/8), the corrected (1,1) form.

NOT established: ChartAsk/flip realisation of these block values, the
Q(B) consumer, persistence, Gamma.
-/

namespace EcdaDeltaLe1Assembly

open EcdaDeltaGe2Stage3 (betaECDA betaDEAC betaACDE)
open EcdaDeltaGe2Stage4 (betaEACD ecda_s1 eacd_s1 deac_s1)

/-! ### Same-s DEAC when its U-slope is nonnegative -/

/-- If B = -2c + Y((c+2)V - 2 + c) >= 0 (the U-slope factor of DEAC - ECDA),
then ECDA <= DEAC at the same counts. -/
theorem deac_of_slope (a g d e : ℕ) (c : ℝ) (hc : -2 ≤ c)
    (hB : 0 ≤ -2 * c + (1 / 2 : ℝ) ^ g * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c)) :
    betaECDA a g d e c ≤ betaDEAC a g d e c := by
  have hid := EcdaDeltaGe2Stage1.deac_sub_ecda a g d e c
  rw [← ecda_s1, ← deac_s1] at hid
  have hX0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
  have hX1 : (1 / 2 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY1 : (1 / 2 : ℝ) ^ g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hU1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h1 : 0 ≤ (c + 2) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ g) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ ((3 / 2 : ℝ) ^ d - 1) * (1 / 2 : ℝ) ^ a
      * (-2 * c + (1 / 2 : ℝ) ^ g * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c)) :=
    mul_nonneg (mul_nonneg (by linarith) hX0) hB
  linarith

/-! ### Sign of the slope outside the threshold region -/

theorem nat_ineq0 (s : ℕ) : 2 * 2 ^ s ≤ 3 ^ s + 1 := by
  induction s with
  | zero => norm_num
  | succ n ih =>
      have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ, pow_succ]
      omega

theorem nat_ineq1 (s : ℕ) (hs : 2 ≤ s) : 4 * 2 ^ s ≤ 2 * 3 ^ s + 1 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ, pow_succ]
      omega

theorem pow_facts (s : ℕ) :
    (1 / 2 : ℝ) ^ s * 2 ^ s = 1 ∧ (3 / 2 : ℝ) ^ s = 3 ^ s * (1 / 2 : ℝ) ^ s ∧
      (3 : ℝ) ^ s * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_pow]; norm_num
  · rw [← mul_pow]; norm_num
  · have h : (3 : ℝ) ^ s * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [h]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- delta = 0 (Y = y = (1/2)^s, V = t y, t = 3^s, p = 2^s): outside the
threshold region the slope factor is nonnegative. -/
theorem slope_abs0 (c y t p : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hyp : y * p = 1)
    (htp : 2 * p ≤ t + 1) (hw : t * y * y ≤ 1) (hc0 : 0 ≤ c)
    (hthr : c * (2 - y) < 2 * y) :
    0 ≤ -2 * c + y * ((c + 2) * (t * y) - 2 + c) := by
  have hcoef : t * y * y + y - 2 ≤ 0 := by linarith
  have h0 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * y - c * (2 - y) by linarith) hcoef
  have h2 : (2 - y) * (-2 * c + y * ((c + 2) * (t * y) - 2 + c))
      = c * (2 - y) * (t * y * y + y - 2) + 2 * (t * y * y - y) * (2 - y) := by ring
  have h3 : 2 * y * (t * y * y + y - 2) + 2 * (t * y * y - y) * (2 - y)
      = 4 * (y * y) * (t - 2 * p + 1) := by
    linear_combination (8 * y) * hyp
  have h4 : 0 ≤ 4 * (y * y) * (t - 2 * p + 1) := by
    have : 0 ≤ t - 2 * p + 1 := by linarith
    positivity
  by_contra hneg
  push_neg at hneg
  have h5 : (2 - y) * (-2 * c + y * ((c + 2) * (t * y) - 2 + c)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hneg
  nlinarith [h0, h2, h3, h4, h5]

/-- delta = 1 (Y = y/2), s >= 2: outside the threshold region the slope
factor is nonnegative. -/
theorem slope_abs1 (c y t p : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hyp : y * p = 1)
    (htp : 4 * p ≤ 2 * t + 1) (hw : t * y * y ≤ 1) (hc0 : 0 ≤ c)
    (hthr : c * (2 - y / 2) < 2 * (y / 2)) :
    0 ≤ -2 * c + y / 2 * ((c + 2) * (t * y) - 2 + c) := by
  have hcoef : t * y * y / 2 + y / 2 - 2 ≤ 0 := by linarith
  have h0 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * y - c * (4 - y) by linarith) hcoef
  have h2 : (4 - y) * (-2 * c + y / 2 * ((c + 2) * (t * y) - 2 + c))
      = c * (4 - y) * (t * y * y / 2 + y / 2 - 2)
        + (t * y * y - y) * (4 - y) := by ring
  have h3 : 2 * y * (t * y * y / 2 + y / 2 - 2) + (t * y * y - y) * (4 - y)
      = 2 * (y * y) * (2 * t - 4 * p + 1) := by
    linear_combination (8 * y) * hyp
  have h4 : 0 ≤ 2 * (y * y) * (2 * t - 4 * p + 1) := by
    have : 0 ≤ 2 * t - 4 * p + 1 := by linarith
    positivity
  by_contra hneg
  push_neg at hneg
  have h5 : (4 - y) * (-2 * c + y / 2 * ((c + 2) * (t * y) - 2 + c)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hneg
  nlinarith [h0, h2, h3, h4, h5]

/-! ### The three delta = 1, s <= 1 cases -/

/-- d <= a: same-s DEAC, s = 0 (c < 2/3). -/
theorem dle_s0 (a d : ℕ) (c : ℝ) (ha0 : 0 < a) (hda : d ≤ a) (hc0 : 0 ≤ c)
    (hthr : c * (2 - (1 / 2 : ℝ) ^ (0 + 1)) < 2 * (1 / 2 : ℝ) ^ (0 + 1)) :
    betaECDA a (0 + 1) d 0 c ≤ betaDEAC a (0 + 1) d 0 c := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hXh : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := EcdaDeltaGe2Stage3.half_pow_le a ha0
  have hq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 :=
    EcdaDeltaGe2Stage3.prod_pow_le a ha0
  have hXU : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d ≤ 3 / 4 := by
    have h1 : (3 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hda
    nlinarith [mul_le_mul_of_nonneg_left h1 hX0.le]
  have hU1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hid := EcdaDeltaGe2Stage1.deac_sub_ecda a (0 + 1) d 0 c
  rw [← ecda_s1, ← deac_s1] at hid
  have hgap : 0 ≤ betaDEAC a (0 + 1) d 0 c - betaECDA a (0 + 1) d 0 c := by
    rw [hid]
    generalize (1 / 2 : ℝ) ^ a = X at hX0 hXh hXU ⊢
    generalize (3 / 2 : ℝ) ^ d = U at hXU hU1 ⊢
    have hP1 : (U - 1) * X ≤ 3 / 4 := by nlinarith
    have hPc := mul_le_mul_of_nonneg_right hP1 hc0
    have hc23 : c < 2 / 3 := by norm_num at hthr; linarith
    have hXc : X * c ≤ c / 2 := by nlinarith
    norm_num
    nlinarith
  linarith

/-- d <= a: same-s DEAC, s = 1 (c < 2/7). -/
theorem dle_s1 (a d : ℕ) (c : ℝ) (ha0 : 0 < a) (hda : d ≤ a) (hc0 : 0 ≤ c)
    (hthr : c * (2 - (1 / 2 : ℝ) ^ (1 + 1)) < 2 * (1 / 2 : ℝ) ^ (1 + 1)) :
    betaECDA a (1 + 1) d 1 c ≤ betaDEAC a (1 + 1) d 1 c := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hXh : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := EcdaDeltaGe2Stage3.half_pow_le a ha0
  have hq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 :=
    EcdaDeltaGe2Stage3.prod_pow_le a ha0
  have hXU : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d ≤ 3 / 4 := by
    have h1 : (3 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hda
    nlinarith [mul_le_mul_of_nonneg_left h1 hX0.le]
  have hU1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hid := EcdaDeltaGe2Stage1.deac_sub_ecda a (1 + 1) d 1 c
  rw [← ecda_s1, ← deac_s1] at hid
  have hgap : 0 ≤ betaDEAC a (1 + 1) d 1 c - betaECDA a (1 + 1) d 1 c := by
    rw [hid]
    generalize (1 / 2 : ℝ) ^ a = X at hX0 hXh hXU ⊢
    generalize (3 / 2 : ℝ) ^ d = U at hXU hU1 ⊢
    have hP0 : 0 ≤ (U - 1) * X := mul_nonneg (by linarith) hX0.le
    have hP1 : (U - 1) * X ≤ 3 / 4 := by nlinarith
    have hPc := mul_le_mul_of_nonneg_right hP1 hc0
    have hc27 : c < 2 / 7 := by norm_num at hthr; linarith
    have hXc : X * c ≤ c / 2 := by nlinarith
    norm_num
    nlinarith
  linarith

/-- a < d, s = 0: DEAC(0) and ACDE(a) cannot both lie below ECDA(0). -/
theorem alt_s0 (a m : ℕ) (c : ℝ) (ha0 : 0 < a) (hc0 : 0 ≤ c)
    (hDE : betaDEAC a (0 + 1) (a + m) 0 c < betaECDA a (0 + 1) (a + m) 0 c)
    (hGA : betaACDE 0 (1 + a) m a c < betaECDA a 1 (a + m) 0 c) : False := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hXh : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := EcdaDeltaGe2Stage3.half_pow_le a ha0
  have hq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 :=
    EcdaDeltaGe2Stage3.prod_pow_le a ha0
  have hid := EcdaDeltaGe2Stage1.deac_sub_ecda a (0 + 1) (a + m) 0 c
  rw [← ecda_s1, ← deac_s1] at hid
  have hg := EcdaDeltaGe2Stage3.acde_gap_s0 a 1 m c
  have hk : 2 * (1 - (1 / 2 : ℝ) ^ a)
        * (betaDEAC a (0 + 1) (a + m) 0 c - betaECDA a (0 + 1) (a + m) 0 c)
      + (1 / 2 : ℝ) ^ a
        * (betaACDE 0 (1 + a) m a c - betaECDA a 1 (a + m) 0 c)
      = (c + 2) * (1 - (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) := by
    rw [hid, hg]
    simp only [pow_add, pow_one, pow_zero, zero_add]
    ring
  have hw1 : (0 : ℝ) < 2 * (1 - (1 / 2 : ℝ) ^ a) := by linarith
  have hl1 := mul_neg_of_pos_of_neg hw1 (sub_neg.mpr hDE)
  have hl2 := mul_neg_of_pos_of_neg hX0 (sub_neg.mpr hGA)
  have hr : (0 : ℝ) < (c + 2) * (1 - (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) := by
    have : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a := by linarith
    positivity
  linarith

/-- Positivity of the s = 1 crossing numerator. -/
theorem alt_s1_num (X Q c : ℝ) (hX0 : 0 < X) (hXh : X ≤ 1 / 2) (hQ : 3 / 2 ≤ Q)
    (hq : X * Q ≤ 3 / 4) (hc0 : 0 ≤ c) :
    0 < 144 * c ^ 2 + 288 * c + 48 * (X * Q) - 132 * (X * Q) * c ^ 2
      - 240 * (X * Q) * c + 3 * X ^ 2 * c ^ 2 + 56 * X ^ 2 * c + 4 * X ^ 2
      + 18 * X * c ^ 2 - 176 * X * c - 40 * X := by
  have hq32 : 3 * X / 2 ≤ X * Q := by nlinarith
  have t1 : 0 < 48 * (X * Q) - 40 * X := by linarith
  have t2 : 0 ≤ c * (288 - 240 * (X * Q) - 176 * X) := by
    apply mul_nonneg hc0; linarith
  have t3 : 0 ≤ c ^ 2 * (144 - 132 * (X * Q) + 3 * X ^ 2 + 18 * X) := by
    have : 0 ≤ 144 - 132 * (X * Q) + 3 * X ^ 2 + 18 * X := by nlinarith
    positivity
  have t4 : 0 ≤ 56 * X ^ 2 * c + 4 * X ^ 2 := by positivity
  have hsum : 144 * c ^ 2 + 288 * c + 48 * (X * Q) - 132 * (X * Q) * c ^ 2
      - 240 * (X * Q) * c + 3 * X ^ 2 * c ^ 2 + 56 * X ^ 2 * c + 4 * X ^ 2
      + 18 * X * c ^ 2 - 176 * X * c - 40 * X
      = (48 * (X * Q) - 40 * X) + c * (288 - 240 * (X * Q) - 176 * X)
        + c ^ 2 * (144 - 132 * (X * Q) + 3 * X ^ 2 + 18 * X)
        + (56 * X ^ 2 * c + 4 * X ^ 2) := by ring
  rw [hsum]
  linarith

/-- a < d, s = 1, 11c > 2: DEAC(1) and ACDE(a+1) cannot both lie below ECDA(1). -/
theorem alt_s1 (a m : ℕ) (c : ℝ) (ha0 : 0 < a) (hc0 : 0 ≤ c) (hB' : 2 < 11 * c)
    (hDE : betaDEAC a 2 (a + m) 1 c < betaECDA a 2 (a + m) 1 c)
    (hGA : betaACDE 0 (2 + a) m (a + 1) c < betaECDA a 2 (a + m) 1 c) : False := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hXh : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := EcdaDeltaGe2Stage3.half_pow_le a ha0
  have hq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 3 / 4 :=
    EcdaDeltaGe2Stage3.prod_pow_le a ha0
  have hQ : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ a := EcdaDeltaGe2Stage3.three_half_pow_ge a ha0
  have hid := EcdaDeltaGe2Stage1.deac_sub_ecda a 2 (a + m) 1 c
  rw [← ecda_s1, ← deac_s1] at hid
  have hg := EcdaDeltaGe2Stage3.acde_gap_s1 a 2 m c
  have hN := alt_s1_num ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ a) c hX0 hXh hQ hq hc0
  generalize hDEv : betaDEAC a 2 (a + m) 1 c - betaECDA a 2 (a + m) 1 c = DEv at hid
  generalize hGAv : betaACDE 0 (2 + a) m (a + 1) c - betaECDA a 2 (a + m) 1 c = GAv at hg
  have hDEn : DEv < 0 := by rw [← hDEv]; exact sub_neg.mpr hDE
  have hGAn : GAv < 0 := by rw [← hGAv]; exact sub_neg.mpr hGA
  rw [pow_add] at hid
  generalize (1 / 2 : ℝ) ^ a = X at hX0 hXh hq hid hg hN
  generalize (3 / 2 : ℝ) ^ a = Q at hQ hq hid hg hN
  generalize (3 / 2 : ℝ) ^ m = Um at hid hg
  have hk : Q * (24 * c + 2 * X - 17 * X * c) / 8 * DEv
        + Q * X * (11 * c - 2) / 8 * GAv
      = Q * (144 * c ^ 2 + 288 * c + 48 * (X * Q) - 132 * (X * Q) * c ^ 2
          - 240 * (X * Q) * c + 3 * X ^ 2 * c ^ 2 + 56 * X ^ 2 * c + 4 * X ^ 2
          + 18 * X * c ^ 2 - 176 * X * c - 40 * X) / 64 := by
    rw [hid, hg]
    norm_num
    ring
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hXc : X * c ≤ c / 2 := by nlinarith
  have hsa : (0 : ℝ) < Q * (24 * c + 2 * X - 17 * X * c) / 8 := by
    have : (0 : ℝ) < 24 * c + 2 * X - 17 * X * c := by linarith
    positivity
  have hsd : (0 : ℝ) < Q * X * (11 * c - 2) / 8 := by
    have : (0 : ℝ) < 11 * c - 2 := by linarith
    positivity
  have hl1 := mul_neg_of_pos_of_neg hsa hDEn
  have hl2 := mul_neg_of_pos_of_neg hsd hGAn
  have hr : (0 : ℝ) < Q * (144 * c ^ 2 + 288 * c + 48 * (X * Q) - 132 * (X * Q) * c ^ 2
      - 240 * (X * Q) * c + 3 * X ^ 2 * c ^ 2 + 56 * X ^ 2 * c + 4 * X ^ 2
      + 18 * X * c ^ 2 - 176 * X * c - 40 * X) / 64 := by positivity
  linarith

/-! ### Core assembly -/

/-- Core form, r = s + a, k = s + d, min r k = s + min a d. -/
theorem ecda_core_le1 (s a d δ : ℕ) (hδ : δ ≤ 1) (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    betaECDA a (s + δ) d s c
      ≤ max (betaEACD a (s + δ) d s c)
          (max (betaDEAC a (s + δ) d s c)
            (betaACDE (a - min a d) (s + min a d + δ) (d - min a d) (s + min a d) c)) := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    apply le_max_of_le_left
    rw [ecda_s1, eacd_s1, EcdaDeltaGe2Stage1.ecda_eq_eacd_of_a_zero]
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    apply le_max_of_le_left
    rw [ecda_s1, eacd_s1]
    exact EcdaDeltaGe2Stage1.ecda_le_eacd_of_d_zero a (s + δ) s c (by linarith)
  by_cases hthr : 2 * (1 / 2 : ℝ) ^ (s + δ) ≤ c * (2 - (1 / 2 : ℝ) ^ (s + δ))
  · apply le_max_of_le_left
    rw [ecda_s1, eacd_s1]
    exact EcdaDeltaGe2Stage1.ecda_le_eacd_of_threshold a (s + δ) d s c hc2 hthr
  push_neg at hthr
  by_cases hB : 0 ≤ -2 * c + (1 / 2 : ℝ) ^ (s + δ) * ((c + 2) * (3 / 2 : ℝ) ^ s - 2 + c)
  · apply le_max_of_le_right
    apply le_max_of_le_left
    exact deac_of_slope a (s + δ) d s c (by linarith) hB
  push_neg at hB
  obtain ⟨hyp, hV, hw⟩ := pow_facts s
  have hy0 : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
  have hy1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- delta = 0 is impossible here
  have hδ1 : δ = 1 := by
    by_contra h
    have h0 : δ = 0 := by omega
    subst h0
    simp only [Nat.add_zero] at hthr hB
    have := slope_abs0 c ((1 / 2 : ℝ) ^ s) ((3 : ℝ) ^ s) ((2 : ℝ) ^ s) hy0 hy1 hyp
      (by exact_mod_cast nat_ineq0 s) hw hc0 hthr
    rw [← hV] at this
    linarith
  subst hδ1
  -- s >= 2 is impossible here
  have hs1 : s ≤ 1 := by
    by_contra h
    push_neg at h
    have hY : (1 / 2 : ℝ) ^ (s + 1) = (1 / 2 : ℝ) ^ s / 2 := by rw [pow_succ]; ring
    rw [hY] at hthr hB
    have := slope_abs1 c ((1 / 2 : ℝ) ^ s) ((3 : ℝ) ^ s) ((2 : ℝ) ^ s) hy0 hy1 hyp
      (by exact_mod_cast nat_ineq1 s (by omega)) hw hc0 hthr
    rw [← hV] at this
    linarith
  by_cases hda : d ≤ a
  · apply le_max_of_le_right
    apply le_max_of_le_left
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact dle_s0 a d c ha0 hda hc0 hthr
    · exact dle_s1 a d c ha0 hda hc0 hthr
  · push_neg at hda
    have hmin : min a d = a := min_eq_left hda.le
    obtain ⟨m, rfl⟩ : ∃ m, d = a + m := ⟨d - a, by omega⟩
    rw [hmin]
    have e1 : a - a = 0 := by omega
    have e2 : a + m - a = m := by omega
    rw [e1, e2]
    by_contra hcon
    push_neg at hcon
    have hDE : betaDEAC a (s + 1) (a + m) s c < betaECDA a (s + 1) (a + m) s c :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hcon
    have hGA : betaACDE 0 (s + a + 1) m (s + a) c < betaECDA a (s + 1) (a + m) s c :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hcon
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · have e3 : 0 + a + 1 = 1 + a := by omega
      have e4 : 0 + a = a := by omega
      rw [e3, e4] at hGA
      exact alt_s0 a m c ha0 hc0 hDE hGA
    · have e3 : 1 + a + 1 = 2 + a := by omega
      have e4 : 1 + a = a + 1 := by omega
      rw [e3, e4] at hGA
      have hB' : 2 < 11 * c := by norm_num at hB; linarith
      exact alt_s1 a m c ha0 hc0 hB' hDE hGA

/-- ECDA elimination for delta in {0,1}, all c in [0,2): with
m = min r k and counts a = r-s, g = s+delta, d = k-s, e = s,
ECDA(s) <= max(EACD(s), DEAC(s), ACDE(m)), where ACDE(m) uses counts
r-m, m+delta, k-m, m. -/
theorem ecda_le_max_deltaLe1 (r k s δ : ℕ) (hδ : δ ≤ 1) (hsr : s ≤ r) (hsk : s ≤ k)
    (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    betaECDA (r - s) (s + δ) (k - s) s c
      ≤ max (betaEACD (r - s) (s + δ) (k - s) s c)
          (max (betaDEAC (r - s) (s + δ) (k - s) s c)
            (betaACDE (r - min r k) (min r k + δ) (k - min r k) (min r k) c)) := by
  have h := ecda_core_le1 s (r - s) (k - s) δ hδ c hc0 hc2
  have hm : min r k = s + min (r - s) (k - s) := by omega
  have e1 : r - (s + min (r - s) (k - s)) = r - s - min (r - s) (k - s) := by omega
  have e2 : k - (s + min (r - s) (k - s)) = k - s - min (r - s) (k - s) := by omega
  rw [hm, e1, e2]
  exact h

end EcdaDeltaLe1Assembly
