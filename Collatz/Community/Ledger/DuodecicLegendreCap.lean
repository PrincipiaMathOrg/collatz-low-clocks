import Mathlib

/-!
Duodecic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace DuodecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u ^ 12 - 66 * u ^ 10 / 23 + 495 * u ^ 8 / 161 - 660 * u ^ 6 / 437
    + 2475 * u ^ 4 / 7429 - 198 * u ^ 2 / 7429 + 33 / 96577

def F (t : ℝ) : ℝ :=
  33 * t / 193154 - 33 * t ^ 3 / 7429 + 495 * t ^ 5 / 14858
    - 330 * t ^ 7 / 3059 + 55 * t ^ 9 / 322 - 3 * t ^ 11 / 23 + t ^ 13 / 26

def R (t : ℝ) : ℝ :=
  -3 / 2704156 + 33 * t ^ 2 / 386308 - 33 * t ^ 4 / 29716
    + 165 * t ^ 6 / 29716 - 165 * t ^ 8 / 12236 + 11 * t ^ 10 / 644
    - t ^ 12 / 92 + t ^ 14 / 364

def D (y : ℝ) : ℝ :=
  7429 * y ^ 5 - 14535 * y ^ 4 + 9690 * y ^ 3 - 2550 * y ^ 2 + 225 * y - 3

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = -3 / 2704156 := by unfold R; norm_num
theorem R_even (t : ℝ) : R (-t) = R t := by unfold R; ring
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem basis_one : basis 1 = 1024 / 676039 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 1024 / 676039 := by unfold basis; norm_num
theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := ((((((((((hasDerivAt_id x).pow 1).const_mul (33)).div_const (193154)).add ((((hasDerivAt_id x).pow 3).const_mul (-33)).div_const (7429))).add ((((hasDerivAt_id x).pow 5).const_mul (495)).div_const (14858))).add ((((hasDerivAt_id x).pow 7).const_mul (-330)).div_const (3059))).add ((((hasDerivAt_id x).pow 9).const_mul (55)).div_const (322))).add ((((hasDerivAt_id x).pow 11).const_mul (-3)).div_const (23))).add (((hasDerivAt_id x).pow 13).div_const (26)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := ((((((((hasDerivAt_const x (-3/2704156)).add ((((hasDerivAt_id x).pow 2).const_mul (33)).div_const (386308))).add ((((hasDerivAt_id x).pow 4).const_mul (-33)).div_const (29716))).add ((((hasDerivAt_id x).pow 6).const_mul (165)).div_const (29716))).add ((((hasDerivAt_id x).pow 8).const_mul (-165)).div_const (12236))).add ((((hasDerivAt_id x).pow 10).const_mul (11)).div_const (644))).add ((((hasDerivAt_id x).pow 12).const_mul (-1)).div_const (92))).add (((hasDerivAt_id x).pow 14).div_const (364)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1)..t, basis u / 2 = F t := by
  rw [integral_eq_of_deriv hasDerivAt_F (by unfold basis; fun_prop)]
  unfold F; norm_num

theorem integral_F (t : ℝ) : ∫ u in (-1)..t, F u = R t := by
  rw [integral_eq_of_deriv hasDerivAt_R (by unfold F; fun_prop), R_neg_one, sub_zero]

theorem R_factor (t : ℝ) :
    R t = (t ^ 2 - 1) ^ 2 *
      ((t ^ 2) ^ 5 / 364 - 45 * (t ^ 2) ^ 4 / 8372 + 15 * (t ^ 2) ^ 3 / 4186
        - 75 * (t ^ 2) ^ 2 / 79534 + 225 * (t ^ 2) / 2704156 - 3 / 2704156) := by
  unfold R; ring

theorem R_eq_D (t : ℝ) : R t = (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 2704156 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D at t-brackets
|t| in (.1268,.1269), (.3726,.3727), (.5949,.5950), (.7799,.7800),
(.9161,.9162). -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    D ((1268/10000 : ℝ) ^ 2) < 0 ∧ 0 < D ((1269/10000 : ℝ) ^ 2) ∧
    0 < D ((3726/10000 : ℝ) ^ 2) ∧ D ((3727/10000 : ℝ) ^ 2) < 0 ∧
    D ((5949/10000 : ℝ) ^ 2) < 0 ∧ 0 < D ((5950/10000 : ℝ) ^ 2) ∧
    0 < D ((7799/10000 : ℝ) ^ 2) ∧ D ((7800/10000 : ℝ) ^ 2) < 0 ∧
    D ((9161/10000 : ℝ) ^ 2) < 0 ∧ 0 < D ((9162/10000 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


theorem D_neg_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (2/125 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2/125 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3)) := by
    have ha := ha'
    have hb := hb'
    have hid : (91552734375 * (y - (0))^0 * ((2/125) - y)^5 + 347900390625 * (y - (0))^1 * ((2/125) - y)^4 + 495996093750 * (y - (0))^2 * ((2/125) - y)^3 + 314902031250 * (y - (0))^3 * ((2/125) - y)^2 + 75682741875 * (y - (0))^4 * ((2/125) - y)^1 + 428910397 * (y - (0))^5 * ((2/125) - y)^0) / 32 = -(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval2 {y : ℝ} (ha : (81/5000 : ℝ) < y) (hb : y < (1387/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (81/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1387/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by
    have ha := ha'
    have hb := hb'
    have hid : (1598250083924480928 * (y - (81/5000))^0 * ((1387/10000) - y)^5 + 1842606440525952686640 * (y - (81/5000))^1 * ((1387/10000) - y)^4 + 4200673418220755387280 * (y - (81/5000))^2 * ((1387/10000) - y)^3 + 3174087151587157976280 * (y - (81/5000))^3 * ((1387/10000) - y)^2 + 794829109813226413890 * (y - (81/5000))^4 * ((1387/10000) - y)^1 + 900434294063197303 * (y - (81/5000))^5 * ((1387/10000) - y)^0) / 2758547353515625 = 7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_neg_interval3 {y : ℝ} (ha : (139/1000 : ℝ) < y) (hb : y < (3537/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (139/1000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (3537/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3)) := by
    have ha := ha'
    have hb := hb'
    have hid : (1035029366612900000 * (y - (139/1000))^0 * ((3537/10000) - y)^5 + 1390293979367485350000 * (y - (139/1000))^1 * ((3537/10000) - y)^4 + 5526578040950886810000 * (y - (139/1000))^2 * ((3537/10000) - y)^3 + 5235827177395589523000 * (y - (139/1000))^3 * ((3537/10000) - y)^2 + 1439297031261546870450 * (y - (139/1000))^4 * ((3537/10000) - y)^1 + 1874108791326385947 * (y - (139/1000))^5 * ((3537/10000) - y)^0) / 45620519050295507 = -(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval4 {y : ℝ} (ha : (3541/10000 : ℝ) < y) (hb : y < (76/125 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (3541/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (76/125 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by
    have ha := ha'
    have hb := hb'
    have hid : (791671312160074729 * (y - (3541/10000))^0 * ((76/125) - y)^5 + 1697156815944562507600 * (y - (3541/10000))^1 * ((76/125) - y)^4 + 7471390057553325376000 * (y - (3541/10000))^2 * ((76/125) - y)^3 + 9649138310000890880000 * (y - (3541/10000))^3 * ((76/125) - y)^2 + 3094467359598387200000 * (y - (3541/10000))^4 * ((76/125) - y)^1 + 4223636042547200000 * (y - (3541/10000))^5 * ((76/125) - y)^0) / 105514830195736699 = 7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_neg_interval5 {y : ℝ} (ha : (1521/2500 : ℝ) < y) (hb : y < (839/1000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (1521/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (839/1000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3)) := by
    have ha := ha'
    have hb := hb'
    have hid : (19526448877877472 * (y - (1521/2500))^0 * ((839/1000) - y)^5 + 87565780200478875600 * (y - (1521/2500))^1 * ((839/1000) - y)^4 + 418958495613639102000 * (y - (1521/2500))^2 * ((839/1000) - y)^3 + 662082379903660545000 * (y - (1521/2500))^3 * ((839/1000) - y)^2 + 346195925840573943750 * (y - (1521/2500))^4 * ((839/1000) - y)^1 + 387495213139465625 * (y - (1521/2500))^5 * ((839/1000) - y)^0) / 2037729517540993 = -(7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval6 {y : ℝ} (ha : (4197/5000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (4197/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3) := by
    have ha := ha'
    have hb := hb'
    have hid : (211822832217048753 * (y - (4197/5000))^0 * ((1) - y)^5 + 242555813900677050000 * (y - (4197/5000))^1 * ((1) - y)^4 + 1318038968958000000000 * (y - (4197/5000))^2 * ((1) - y)^3 + 2672175300000000000000 * (y - (4197/5000))^3 * ((1) - y)^2 + 2394000000000000000000 * (y - (4197/5000))^4 * ((1) - y)^1 + 800000000000000000000 * (y - (4197/5000))^5 * ((1) - y)^0) / 333870253124243 = 7429*y^5 - 14535*y^4 + 9690*y^3 - 2550*y^2 + 225*y - 3 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 1), mul_pos (pow_pos ha 5) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_neg_sq_interval1 {t : ℝ}
    (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2/125 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_sq_interval2 {t : ℝ}
    (h1 : (81/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1387/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_sq_interval3 {t : ℝ}
    (h1 : (139/1000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (3537/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_sq_interval4 {t : ℝ}
    (h1 : (3541/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (76/125 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_sq_interval5 {t : ℝ}
    (h1 : (1521/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (839/1000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_sq_interval6 {t : ℝ}
    (h1 : (4197/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


set_option maxHeartbeats 1600000 in
theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 1024 / 676039 := by
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hy1 : u ^ 2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg u) hu
    simpa [sq_abs, pow_two] using h
  have hS : (0:ℝ) ≤ 52003 * (u^2)^5 - 97223 * (u^2)^4 + 62662 * (u^2)^3 - 15878 * (u^2)^2 + 1447 * (u^2) + 61 := by
    have hid : (61 * (u^2)^0 * (1 - (u^2))^16 + 2423 * (u^2)^1 * (1 - (u^2))^15 + 13147 * (u^2)^2 * (1 - (u^2))^14 + 26465 * (u^2)^3 * (1 - (u^2))^13 + 41890 * (u^2)^4 * (1 - (u^2))^12 + 234974 * (u^2)^5 * (1 - (u^2))^11 + 1016598 * (u^2)^6 * (1 - (u^2))^10 + 2426754 * (u^2)^7 * (1 - (u^2))^9 + 3515985 * (u^2)^8 * (1 - (u^2))^8 + 3204355 * (u^2)^9 * (1 - (u^2))^7 + 1768415 * (u^2)^10 * (1 - (u^2))^6 + 494797 * (u^2)^11 * (1 - (u^2))^5 + 31232 * (u^2)^12 * (1 - (u^2))^4 + 25720 * (u^2)^13 * (1 - (u^2))^3 + 45440 * (u^2)^14 * (1 - (u^2))^2 + 20352 * (u^2)^15 * (1 - (u^2))^1 + 3072 * (u^2)^16 * (1 - (u^2))^0) = (52003 * (u^2)^5 - 97223 * (u^2)^4 + 62662 * (u^2)^3 - 15878 * (u^2)^2 + 1447 * (u^2) + 61) := by ring
    rw [← hid]
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hy0 _)) (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - u^2) _)
  have hgoal : (0:ℝ) ≤ 1024 / 676039 - basis u := by
    have hid : (1 - u^2) * (52003 * (u^2)^5 - 97223 * (u^2)^4 + 62662 * (u^2)^3 - 15878 * (u^2)^2 + 1447 * (u^2) + 61) / 52003 = 1024 / 676039 - basis u := by
      unfold basis; ring
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith) hS
  linarith

set_option maxHeartbeats 1600000 in
theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -1024 / 676039 ≤ basis u := by
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hy1 : u ^ 2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg u) hu
    simpa [sq_abs, pow_two] using h
  have hT : (0:ℝ) ≤ 676039 * (u^2)^6 - 1939938 * (u^2)^5 + 2078505 * (u^2)^4 - 1021020 * (u^2)^3 + 225225 * (u^2)^2 - 18018 * (u^2) + 1255 := by
    have hid : (1255 * (u^2)^0 * (1 - (u^2))^20 + 7082 * (u^2)^1 * (1 - (u^2))^19 + 121333 * (u^2)^2 * (1 - (u^2))^18 + 1382652 * (u^2)^3 * (1 - (u^2))^17 + 7801623 * (u^2)^4 * (1 - (u^2))^16 + 25860774 * (u^2)^5 * (1 - (u^2))^15 + 55022965 * (u^2)^6 * (1 - (u^2))^14 + 77857280 * (u^2)^7 * (1 - (u^2))^13 + 74933365 * (u^2)^8 * (1 - (u^2))^12 + 57342870 * (u^2)^9 * (1 - (u^2))^11 + 61749831 * (u^2)^10 * (1 - (u^2))^10 + 97903884 * (u^2)^11 * (1 - (u^2))^9 + 127658661 * (u^2)^12 * (1 - (u^2))^8 + 114922074 * (u^2)^13 * (1 - (u^2))^7 + 70136271 * (u^2)^14 * (1 - (u^2))^6 + 28306360 * (u^2)^15 * (1 - (u^2))^5 + 6982376 * (u^2)^16 * (1 - (u^2))^4 + 830464 * (u^2)^17 * (1 - (u^2))^3 + 4736 * (u^2)^18 * (1 - (u^2))^2 + 1024 * (u^2)^19 * (1 - (u^2))^1 + 2048 * (u^2)^20 * (1 - (u^2))^0) = (676039 * (u^2)^6 - 1939938 * (u^2)^5 + 2078505 * (u^2)^4 - 1021020 * (u^2)^3 + 225225 * (u^2)^2 - 18018 * (u^2) + 1255) := by ring
    rw [← hid]
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hy0 _)) (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - u^2) _)
  have hgoal : (0:ℝ) ≤ basis u + 1024 / 676039 := by
    have hid : (676039 * (u^2)^6 - 1939938 * (u^2)^5 + 2078505 * (u^2)^4 - 1021020 * (u^2)^3 + 225225 * (u^2)^2 - 18018 * (u^2) + 1255) / 676039 = basis u + 1024 / 676039 := by
      unfold basis; ring
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    exact hT
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 1024 / 676039 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩

/-- Lower-side threshold: for a ≤ 0, 1 + a * basis ≥ 0 on [-1,1]
iff a ≥ -676039/1024. -/
theorem lower_side_iff {a : ℝ} (ha : a ≤ 0) :
    (∀ u : ℝ, |u| ≤ 1 → 0 ≤ 1 + a * basis u) ↔ -676039 / 1024 ≤ a := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    rw [basis_one] at h1
    linarith [h1]
  · intro ha' u hu
    have hb := basis_le hu
    have hmul : a * (1024 / 676039) ≤ a * basis u :=
      mul_le_mul_of_nonpos_left hb ha
    linarith [hmul, ha']



theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/26*y^13 -  3/23*y^11 + 55/322*y^9 -  330/3059*y^7 + 495/14858*y^5 -  33/7429*y^3 + 33/193154*y^1)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 13).div_const (26)).add ((((hasDerivAt_id x).pow 11).const_mul (-3)).div_const (23))).add ((((hasDerivAt_id x).pow 9).const_mul (55)).div_const (322))).add ((((hasDerivAt_id x).pow 7).const_mul (-330)).div_const (3059))).add ((((hasDerivAt_id x).pow 5).const_mul (495)).div_const (14858))).add ((((hasDerivAt_id x).pow 3).const_mul (-33)).div_const (7429))).add ((((hasDerivAt_id x).pow 1).const_mul (33)).div_const (193154)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment1 :
    ∫ u in (-1)..(1 : ℝ), u ^ 1 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/28*y^14 -  11/92*y^12 + 99/644*y^10 -  165/1748*y^8 + 825/29716*y^6 -  99/29716*y^4 + 33/386308*y^2)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 14).div_const (28)).add ((((hasDerivAt_id x).pow 12).const_mul (-11)).div_const (92))).add ((((hasDerivAt_id x).pow 10).const_mul (99)).div_const (644))).add ((((hasDerivAt_id x).pow 8).const_mul (-165)).div_const (1748))).add ((((hasDerivAt_id x).pow 6).const_mul (825)).div_const (29716))).add ((((hasDerivAt_id x).pow 4).const_mul (-99)).div_const (29716))).add ((((hasDerivAt_id x).pow 2).const_mul (33)).div_const (386308)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment2 :
    ∫ u in (-1)..(1 : ℝ), u ^ 2 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/30*y^15 -  33/299*y^13 + 45/322*y^11 -  110/1311*y^9 + 2475/104006*y^7 -  99/37145*y^5 + 11/193154*y^3)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 15).div_const (30)).add ((((hasDerivAt_id x).pow 13).const_mul (-33)).div_const (299))).add ((((hasDerivAt_id x).pow 11).const_mul (45)).div_const (322))).add ((((hasDerivAt_id x).pow 9).const_mul (-110)).div_const (1311))).add ((((hasDerivAt_id x).pow 7).const_mul (2475)).div_const (104006))).add ((((hasDerivAt_id x).pow 5).const_mul (-99)).div_const (37145))).add ((((hasDerivAt_id x).pow 3).const_mul (11)).div_const (193154)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment3 :
    ∫ u in (-1)..(1 : ℝ), u ^ 3 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/32*y^16 -  33/322*y^14 + 165/1288*y^12 -  33/437*y^10 + 2475/118864*y^8 -  33/14858*y^6 + 33/772616*y^4)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-33)).div_const (322))).add ((((hasDerivAt_id x).pow 12).const_mul (165)).div_const (1288))).add ((((hasDerivAt_id x).pow 10).const_mul (-33)).div_const (437))).add ((((hasDerivAt_id x).pow 8).const_mul (2475)).div_const (118864))).add ((((hasDerivAt_id x).pow 6).const_mul (-33)).div_const (14858))).add ((((hasDerivAt_id x).pow 4).const_mul (33)).div_const (772616)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment4 :
    ∫ u in (-1)..(1 : ℝ), u ^ 4 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/34*y^17 -  11/115*y^15 + 495/4186*y^13 -  30/437*y^11 + 275/14858*y^9 -  99/52003*y^7 + 33/965770*y^5)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 17).div_const (34)).add ((((hasDerivAt_id x).pow 15).const_mul (-11)).div_const (115))).add ((((hasDerivAt_id x).pow 13).const_mul (495)).div_const (4186))).add ((((hasDerivAt_id x).pow 11).const_mul (-30)).div_const (437))).add ((((hasDerivAt_id x).pow 9).const_mul (275)).div_const (14858))).add ((((hasDerivAt_id x).pow 7).const_mul (-99)).div_const (52003))).add ((((hasDerivAt_id x).pow 5).const_mul (33)).div_const (965770)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment5 :
    ∫ u in (-1)..(1 : ℝ), u ^ 5 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/36*y^18 -  33/368*y^16 + 495/4508*y^14 -  55/874*y^12 + 495/29716*y^10 -  99/59432*y^8 + 11/386308*y^6)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-33)).div_const (368))).add ((((hasDerivAt_id x).pow 14).const_mul (495)).div_const (4508))).add ((((hasDerivAt_id x).pow 12).const_mul (-55)).div_const (874))).add ((((hasDerivAt_id x).pow 10).const_mul (495)).div_const (29716))).add ((((hasDerivAt_id x).pow 8).const_mul (-99)).div_const (59432))).add ((((hasDerivAt_id x).pow 6).const_mul (11)).div_const (386308)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment6 :
    ∫ u in (-1)..(1 : ℝ), u ^ 6 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/38*y^19 -  33/391*y^17 + 33/322*y^15 -  330/5681*y^13 + 225/14858*y^11 -  11/7429*y^9 + 33/1352078*y^7)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-33)).div_const (391))).add ((((hasDerivAt_id x).pow 15).const_mul (33)).div_const (322))).add ((((hasDerivAt_id x).pow 13).const_mul (-330)).div_const (5681))).add ((((hasDerivAt_id x).pow 11).const_mul (225)).div_const (14858))).add ((((hasDerivAt_id x).pow 9).const_mul (-11)).div_const (7429))).add ((((hasDerivAt_id x).pow 7).const_mul (33)).div_const (1352078)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem basis_moment7 :
    ∫ u in (-1)..(1 : ℝ), u ^ 7 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 -  11/138*y^18 + 495/5152*y^16 -  165/3059*y^14 + 825/59432*y^12 -  99/74290*y^10 + 33/1545232*y^8)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-11)).div_const (138))).add ((((hasDerivAt_id x).pow 16).const_mul (495)).div_const (5152))).add ((((hasDerivAt_id x).pow 14).const_mul (-165)).div_const (3059))).add ((((hasDerivAt_id x).pow 12).const_mul (825)).div_const (59432))).add ((((hasDerivAt_id x).pow 10).const_mul (-99)).div_const (74290))).add ((((hasDerivAt_id x).pow 8).const_mul (33)).div_const (1545232)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment8 :
    ∫ u in (-1)..(1 : ℝ), u ^ 8 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 -  33/437*y^19 + 495/5474*y^17 -  22/437*y^15 + 2475/193154*y^13 -  9/7429*y^11 + 11/579462*y^9)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-33)).div_const (437))).add ((((hasDerivAt_id x).pow 17).const_mul (495)).div_const (5474))).add ((((hasDerivAt_id x).pow 15).const_mul (-22)).div_const (437))).add ((((hasDerivAt_id x).pow 13).const_mul (2475)).div_const (193154))).add ((((hasDerivAt_id x).pow 11).const_mul (-9)).div_const (7429))).add ((((hasDerivAt_id x).pow 9).const_mul (11)).div_const (579462)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment9 :
    ∫ u in (-1)..(1 : ℝ), u ^ 9 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 -  33/460*y^20 + 55/644*y^18 -  165/3496*y^16 + 2475/208012*y^14 -  33/29716*y^12 + 33/1931540*y^10)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-33)).div_const (460))).add ((((hasDerivAt_id x).pow 18).const_mul (55)).div_const (644))).add ((((hasDerivAt_id x).pow 16).const_mul (-165)).div_const (3496))).add ((((hasDerivAt_id x).pow 14).const_mul (2475)).div_const (208012))).add ((((hasDerivAt_id x).pow 12).const_mul (-33)).div_const (29716))).add ((((hasDerivAt_id x).pow 10).const_mul (33)).div_const (1931540)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment10 :
    ∫ u in (-1)..(1 : ℝ), u ^ 10 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 -  11/161*y^21 + 495/6118*y^19 -  330/7429*y^17 + 165/14858*y^15 -  99/96577*y^13 + 3/193154*y^11)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-11)).div_const (161))).add ((((hasDerivAt_id x).pow 19).const_mul (495)).div_const (6118))).add ((((hasDerivAt_id x).pow 17).const_mul (-330)).div_const (7429))).add ((((hasDerivAt_id x).pow 15).const_mul (165)).div_const (14858))).add ((((hasDerivAt_id x).pow 13).const_mul (-99)).div_const (96577))).add ((((hasDerivAt_id x).pow 11).const_mul (3)).div_const (193154)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment11 :
    ∫ u in (-1)..(1 : ℝ), u ^ 11 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 -  3/46*y^22 + 99/1288*y^20 -  55/1311*y^18 + 2475/237728*y^16 -  99/104006*y^14 + 11/772616*y^12)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-3)).div_const (46))).add ((((hasDerivAt_id x).pow 20).const_mul (99)).div_const (1288))).add ((((hasDerivAt_id x).pow 18).const_mul (-55)).div_const (1311))).add ((((hasDerivAt_id x).pow 16).const_mul (2475)).div_const (237728))).add ((((hasDerivAt_id x).pow 14).const_mul (-99)).div_const (104006))).add ((((hasDerivAt_id x).pow 12).const_mul (11)).div_const (772616)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment12 :
    ∫ u in (-1)..(1 : ℝ), u ^ 12 * (basis u / 2) = 1048576/11425718238025 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 -  33/529*y^23 + 165/2254*y^21 -  330/8303*y^19 + 2475/252586*y^17 -  33/37145*y^15 + 33/2511002*y^13)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-33)).div_const (529))).add ((((hasDerivAt_id x).pow 21).const_mul (165)).div_const (2254))).add ((((hasDerivAt_id x).pow 19).const_mul (-330)).div_const (8303))).add ((((hasDerivAt_id x).pow 17).const_mul (2475)).div_const (252586))).add ((((hasDerivAt_id x).pow 15).const_mul (-33)).div_const (37145))).add ((((hasDerivAt_id x).pow 13).const_mul (33)).div_const (2511002)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment13 :
    ∫ u in (-1)..(1 : ℝ), u ^ 13 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 -  11/184*y^24 + 45/644*y^22 -  33/874*y^20 + 275/29716*y^18 -  99/118864*y^16 + 33/2704156*y^14)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-11)).div_const (184))).add ((((hasDerivAt_id x).pow 22).const_mul (45)).div_const (644))).add ((((hasDerivAt_id x).pow 20).const_mul (-33)).div_const (874))).add ((((hasDerivAt_id x).pow 18).const_mul (275)).div_const (29716))).add ((((hasDerivAt_id x).pow 16).const_mul (-99)).div_const (118864))).add ((((hasDerivAt_id x).pow 14).const_mul (33)).div_const (2704156)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



theorem moment0 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 0 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 0 * (basis u / 2))
      = fun u : ℝ => (1) * (u ^ 0 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  
  rw [intervalIntegral.integral_const_mul, basis_moment0]
  ring



theorem moment1 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 1 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 1 * (basis u / 2))
      = fun u : ℝ => (-1/3*k) * (u ^ 0 * (basis u / 2)) + (1) * (u ^ 1 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1]
  ring



theorem moment2 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 2 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 2 * (basis u / 2))
      = fun u : ℝ => (1/9*k^2) * (u ^ 0 * (basis u / 2)) + (-2/3*k) * (u ^ 1 * (basis u / 2)) + (1) * (u ^ 2 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2]
  ring



theorem moment3 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 3 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 3 * (basis u / 2))
      = fun u : ℝ => (-1/27*k^3) * (u ^ 0 * (basis u / 2)) + (1/3*k^2) * (u ^ 1 * (basis u / 2)) + (-1*k) * (u ^ 2 * (basis u / 2)) + (1) * (u ^ 3 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3]
  ring



theorem moment4 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 4 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 4 * (basis u / 2))
      = fun u : ℝ => (1/81*k^4) * (u ^ 0 * (basis u / 2)) + (-4/27*k^3) * (u ^ 1 * (basis u / 2)) + (2/3*k^2) * (u ^ 2 * (basis u / 2)) + (-4/3*k) * (u ^ 3 * (basis u / 2)) + (1) * (u ^ 4 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4]
  ring



theorem moment5 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 5 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 5 * (basis u / 2))
      = fun u : ℝ => (-1/243*k^5) * (u ^ 0 * (basis u / 2)) + (5/81*k^4) * (u ^ 1 * (basis u / 2)) + (-10/27*k^3) * (u ^ 2 * (basis u / 2)) + (10/9*k^2) * (u ^ 3 * (basis u / 2)) + (-5/3*k) * (u ^ 4 * (basis u / 2)) + (1) * (u ^ 5 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5]
  ring



theorem moment6 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 6 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 6 * (basis u / 2))
      = fun u : ℝ => (1/729*k^6) * (u ^ 0 * (basis u / 2)) + (-2/81*k^5) * (u ^ 1 * (basis u / 2)) + (5/27*k^4) * (u ^ 2 * (basis u / 2)) + (-20/27*k^3) * (u ^ 3 * (basis u / 2)) + (5/3*k^2) * (u ^ 4 * (basis u / 2)) + (-2*k) * (u ^ 5 * (basis u / 2)) + (1) * (u ^ 6 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6]
  ring



theorem moment7 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 7 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 7 * (basis u / 2))
      = fun u : ℝ => (-1/2187*k^7) * (u ^ 0 * (basis u / 2)) + (7/729*k^6) * (u ^ 1 * (basis u / 2)) + (-7/81*k^5) * (u ^ 2 * (basis u / 2)) + (35/81*k^4) * (u ^ 3 * (basis u / 2)) + (-35/27*k^3) * (u ^ 4 * (basis u / 2)) + (7/3*k^2) * (u ^ 5 * (basis u / 2)) + (-7/3*k) * (u ^ 6 * (basis u / 2)) + (1) * (u ^ 7 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7]
  ring


set_option maxHeartbeats 1600000 in
theorem moment8 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 8 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 8 * (basis u / 2))
      = fun u : ℝ => (1/6561*k^8) * (u ^ 0 * (basis u / 2)) + (-8/2187*k^7) * (u ^ 1 * (basis u / 2)) + (28/729*k^6) * (u ^ 2 * (basis u / 2)) + (-56/243*k^5) * (u ^ 3 * (basis u / 2)) + (70/81*k^4) * (u ^ 4 * (basis u / 2)) + (-56/27*k^3) * (u ^ 5 * (basis u / 2)) + (28/9*k^2) * (u ^ 6 * (basis u / 2)) + (-8/3*k) * (u ^ 7 * (basis u / 2)) + (1) * (u ^ 8 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8]
  ring


set_option maxHeartbeats 1600000 in
theorem moment9 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 9 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 9 * (basis u / 2))
      = fun u : ℝ => (-1/19683*k^9) * (u ^ 0 * (basis u / 2)) + (1/729*k^8) * (u ^ 1 * (basis u / 2)) + (-4/243*k^7) * (u ^ 2 * (basis u / 2)) + (28/243*k^6) * (u ^ 3 * (basis u / 2)) + (-14/27*k^5) * (u ^ 4 * (basis u / 2)) + (14/9*k^4) * (u ^ 5 * (basis u / 2)) + (-28/9*k^3) * (u ^ 6 * (basis u / 2)) + (4*k^2) * (u ^ 7 * (basis u / 2)) + (-3*k) * (u ^ 8 * (basis u / 2)) + (1) * (u ^ 9 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9]
  ring


set_option maxHeartbeats 1600000 in
theorem moment10 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 10 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 10 * (basis u / 2))
      = fun u : ℝ => (1/59049*k^10) * (u ^ 0 * (basis u / 2)) + (-10/19683*k^9) * (u ^ 1 * (basis u / 2)) + (5/729*k^8) * (u ^ 2 * (basis u / 2)) + (-40/729*k^7) * (u ^ 3 * (basis u / 2)) + (70/243*k^6) * (u ^ 4 * (basis u / 2)) + (-28/27*k^5) * (u ^ 5 * (basis u / 2)) + (70/27*k^4) * (u ^ 6 * (basis u / 2)) + (-40/9*k^3) * (u ^ 7 * (basis u / 2)) + (5*k^2) * (u ^ 8 * (basis u / 2)) + (-10/3*k) * (u ^ 9 * (basis u / 2)) + (1) * (u ^ 10 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10]
  ring


set_option maxHeartbeats 1600000 in
theorem moment11 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 11 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 11 * (basis u / 2))
      = fun u : ℝ => (-1/177147*k^11) * (u ^ 0 * (basis u / 2)) + (11/59049*k^10) * (u ^ 1 * (basis u / 2)) + (-55/19683*k^9) * (u ^ 2 * (basis u / 2)) + (55/2187*k^8) * (u ^ 3 * (basis u / 2)) + (-110/729*k^7) * (u ^ 4 * (basis u / 2)) + (154/243*k^6) * (u ^ 5 * (basis u / 2)) + (-154/81*k^5) * (u ^ 6 * (basis u / 2)) + (110/27*k^4) * (u ^ 7 * (basis u / 2)) + (-55/9*k^3) * (u ^ 8 * (basis u / 2)) + (55/9*k^2) * (u ^ 9 * (basis u / 2)) + (-11/3*k) * (u ^ 10 * (basis u / 2)) + (1) * (u ^ 11 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11]
  ring


set_option maxHeartbeats 1600000 in
theorem moment12 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 12 * (basis u / 2) = 1048576/11425718238025 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 12 * (basis u / 2))
      = fun u : ℝ => (1/531441*k^12) * (u ^ 0 * (basis u / 2)) + (-4/59049*k^11) * (u ^ 1 * (basis u / 2)) + (22/19683*k^10) * (u ^ 2 * (basis u / 2)) + (-220/19683*k^9) * (u ^ 3 * (basis u / 2)) + (55/729*k^8) * (u ^ 4 * (basis u / 2)) + (-88/243*k^7) * (u ^ 5 * (basis u / 2)) + (308/243*k^6) * (u ^ 6 * (basis u / 2)) + (-88/27*k^5) * (u ^ 7 * (basis u / 2)) + (55/9*k^4) * (u ^ 8 * (basis u / 2)) + (-220/27*k^3) * (u ^ 9 * (basis u / 2)) + (22/3*k^2) * (u ^ 10 * (basis u / 2)) + (-4*k) * (u ^ 11 * (basis u / 2)) + (1) * (u ^ 12 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12]
  ring


set_option maxHeartbeats 1600000 in
theorem moment13 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 13 * (basis u / 2) = -1048576*k/2636704208775 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 13 * (basis u / 2))
      = fun u : ℝ => (-1/1594323*k^13) * (u ^ 0 * (basis u / 2)) + (13/531441*k^12) * (u ^ 1 * (basis u / 2)) + (-26/59049*k^11) * (u ^ 2 * (basis u / 2)) + (286/59049*k^10) * (u ^ 3 * (basis u / 2)) + (-715/19683*k^9) * (u ^ 4 * (basis u / 2)) + (143/729*k^8) * (u ^ 5 * (basis u / 2)) + (-572/729*k^7) * (u ^ 6 * (basis u / 2)) + (572/243*k^6) * (u ^ 7 * (basis u / 2)) + (-143/27*k^5) * (u ^ 8 * (basis u / 2)) + (715/81*k^4) * (u ^ 9 * (basis u / 2)) + (-286/27*k^3) * (u ^ 10 * (basis u / 2)) + (26/3*k^2) * (u ^ 11 * (basis u / 2)) + (-13/3*k) * (u ^ 12 * (basis u / 2)) + (1) * (u ^ 13 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13]
  ring


end

end DuodecicLegendreCap

#print axioms DuodecicLegendreCap.integral_basis_half
#print axioms DuodecicLegendreCap.integral_F
#print axioms DuodecicLegendreCap.R_neg_sq_interval1
#print axioms DuodecicLegendreCap.R_pos_sq_interval2
#print axioms DuodecicLegendreCap.R_pos_sq_interval6
#print axioms DuodecicLegendreCap.basis_abs_le
#print axioms DuodecicLegendreCap.lower_side_iff
#print axioms DuodecicLegendreCap.moment11
#print axioms DuodecicLegendreCap.moment12
#print axioms DuodecicLegendreCap.moment13
