import Mathlib

/-!
Decic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace DecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u ^ 10 - 45 * u ^ 8 / 19 + 630 * u ^ 6 / 323 - 210 * u ^ 4 / 323
    + 315 * u ^ 2 / 4199 - 63 / 46189

def F (t : ℝ) : ℝ :=
  -63 * t / 92378 + 105 * t ^ 3 / 8398 - 21 * t ^ 5 / 323
    + 45 * t ^ 7 / 323 - 5 * t ^ 9 / 38 + t ^ 11 / 22

def R (t : ℝ) : ℝ :=
  7 / 1108536 - 63 * t ^ 2 / 184756 + 105 * t ^ 4 / 33592
    - 7 * t ^ 6 / 646 + 45 * t ^ 8 / 2584 - t ^ 10 / 76 + t ^ 12 / 264

def D (y : ℝ) : ℝ := 4199 * y ^ 4 - 6188 * y ^ 3 + 2730 * y ^ 2 - 364 * y + 7

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = 7 / 1108536 := by unfold R; norm_num
theorem R_even (t : ℝ) : R (-t) = R t := by unfold R; ring
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem basis_one : basis 1 = 256 / 46189 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 256 / 46189 := by unfold basis; norm_num
theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((((hasDerivAt_id x).pow 1).const_mul (-63)).div_const (92378)).add ((((hasDerivAt_id x).pow 3).const_mul (105)).div_const (8398))).add ((((hasDerivAt_id x).pow 5).const_mul (-21)).div_const (323))).add ((((hasDerivAt_id x).pow 7).const_mul (45)).div_const (323))).add ((((hasDerivAt_id x).pow 9).const_mul (-5)).div_const (38))).add (((hasDerivAt_id x).pow 11).div_const (22)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := (((((((hasDerivAt_const x (7/1108536)).add ((((hasDerivAt_id x).pow 2).const_mul (-63)).div_const (184756))).add ((((hasDerivAt_id x).pow 4).const_mul (105)).div_const (33592))).add ((((hasDerivAt_id x).pow 6).const_mul (-7)).div_const (646))).add ((((hasDerivAt_id x).pow 8).const_mul (45)).div_const (2584))).add ((((hasDerivAt_id x).pow 10).const_mul (-1)).div_const (76))).add (((hasDerivAt_id x).pow 12).div_const (264)))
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
      (t ^ 8 / 264 - 7 * t ^ 6 / 1254 + 35 * t ^ 4 / 14212
        - 7 * t ^ 2 / 21318 + 7 / 1108536) := by
  unfold R; ring

theorem R_eq_D (t : ℝ) : R t = (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 1108536 := by
  unfold R D; ring

set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    0 < D ((1516/10000 : ℝ) ^ 2) ∧ D ((1517/10000 : ℝ) ^ 2) < 0 ∧
    D ((4414/10000 : ℝ) ^ 2) < 0 ∧ 0 < D ((4415/10000 : ℝ) ^ 2) ∧
    0 < D ((6920/10000 : ℝ) ^ 2) ∧ D ((6921/10000 : ℝ) ^ 2) < 0 ∧
    D ((8814/10000 : ℝ) ^ 2) < 0 ∧ 0 < D ((8815/10000 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


theorem D_pos_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (229/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (229/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7) := by
    have ha := ha'
    have hb := hb'
    have hid : (70000000000000000 * (y - (0))^0 * ((229/10000) - y)^4 + 196644000000000000 * (y - (0))^1 * ((229/10000) - y)^3 + 184248393000000000 * (y - (0))^2 * ((229/10000) - y)^2 + 57821669760680000 * (y - (0))^3 * ((229/10000) - y)^1 + 228824256241719 * (y - (0))^4 * ((229/10000) - y)^0) / 2750058481 = 4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_neg_interval2 {y : ℝ} (ha : (23/1000 : ℝ) < y) (hb : y < (487/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (23/1000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (487/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7)) := by
    have ha := ha'
    have hb := hb'
    have hid : (1215214775625 * (y - (23/1000))^0 * ((487/2500) - y)^4 + 26637726259029000 * (y - (23/1000))^1 * ((487/2500) - y)^3 + 37176017346720600 * (y - (23/1000))^2 * ((487/2500) - y)^2 + 12830432650987040 * (y - (23/1000))^3 * ((487/2500) - y)^1 + 4703662213776 * (y - (23/1000))^4 * ((487/2500) - y)^0) / 544468370161 = -(4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval3 {y : ℝ} (ha : (1949/10000 : ℝ) < y) (hb : y < (4789/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (1949/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (4789/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7) := by
    have ha := ha'
    have hb := hb'
    have hid : (44064934566999 * (y - (1949/10000))^0 * ((4789/10000) - y)^4 + 339074734130911356 * (y - (1949/10000))^1 * ((4789/10000) - y)^3 + 1072528518877098474 * (y - (1949/10000))^2 * ((4789/10000) - y)^2 + 460414119166546876 * (y - (1949/10000))^3 * ((4789/10000) - y)^1 + 77609694432759 * (y - (1949/10000))^4 * ((4789/10000) - y)^0) / 65053903360000 = 4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_neg_interval4 {y : ℝ} (ha : (479/1000 : ℝ) < y) (hb : y < (971/1250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (479/1000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (971/1250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7)) := by
    have ha := ha'
    have hb := hb'
    have hid : (5277302675625 * (y - (479/1000))^0 * ((971/1250) - y)^4 + 30189127303038000 * (y - (479/1000))^1 * ((971/1250) - y)^3 + 111688130286434400 * (y - (479/1000))^2 * ((971/1250) - y)^2 + 102172792963992320 * (y - (479/1000))^3 * ((971/1250) - y)^1 + 27801083156736 * (y - (479/1000))^4 * ((971/1250) - y)^0) / 4915625528641 = -(4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval5 {y : ℝ} (ha : (7769/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (7769/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7) := by
    have ha := ha'
    have hb := hb'
    have hid : (103883642343879 * (y - (7769/10000))^0 * ((1) - y)^4 + 1225351239162720000 * (y - (7769/10000))^1 * ((1) - y)^3 + 5424505896000000000 * (y - (7769/10000))^2 * ((1) - y)^2 + 7935232000000000000 * (y - (7769/10000))^3 * ((1) - y)^1 + 3840000000000000000 * (y - (7769/10000))^4 * ((1) - y)^0) / 24774122524321 = 4199*y^4 - 6188*y^3 + 2730*y^2 - 364*y + 7 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 4), mul_pos (pow_pos ha 1) (pow_pos hb 3), mul_pos (pow_pos ha 2) (pow_pos hb 2), mul_pos (pow_pos ha 3) (pow_pos hb 1), mul_pos (pow_pos ha 4) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_pos_sq_interval1 {t : ℝ}
    (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (229/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_sq_interval2 {t : ℝ}
    (h1 : (23/1000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (487/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_sq_interval3 {t : ℝ}
    (h1 : (1949/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4789/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_sq_interval4 {t : ℝ}
    (h1 : (479/1000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (971/1250 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_sq_interval5 {t : ℝ}
    (h1 : (7769/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


set_option maxHeartbeats 1600000 in
theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 256 / 46189 := by
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hy1 : u ^ 2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg u) hu
    simpa [sq_abs, pow_two] using h
  have hS : (0:ℝ) ≤ 4199 * (u^2)^4 - 5746 * (u^2)^3 + 2444 * (u^2)^2 - 286 * (u^2) + 29 := by
    have hid : (29 * (u^2)^0 * (1 - (u^2))^11 + 33 * (u^2)^1 * (1 - (u^2))^10 + 1179 * (u^2)^2 * (1 - (u^2))^9 + 8165 * (u^2)^3 * (1 - (u^2))^8 + 21465 * (u^2)^4 * (1 - (u^2))^7 + 27139 * (u^2)^5 * (1 - (u^2))^6 + 15673 * (u^2)^6 * (1 - (u^2))^5 + 2199 * (u^2)^7 * (1 - (u^2))^4 + 950 * (u^2)^8 * (1 - (u^2))^3 + 4000 * (u^2)^9 * (1 - (u^2))^2 + 2880 * (u^2)^10 * (1 - (u^2))^1 + 640 * (u^2)^11 * (1 - (u^2))^0) = (4199 * (u^2)^4 - 5746 * (u^2)^3 + 2444 * (u^2)^2 - 286 * (u^2) + 29) := by ring
    rw [← hid]
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hy0 _)) (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - u^2) _)
  have hgoal : (0:ℝ) ≤ 256 / 46189 - basis u := by
    have hid : (1 - u^2) * (4199 * (u^2)^4 - 5746 * (u^2)^3 + 2444 * (u^2)^2 - 286 * (u^2) + 29) / 4199 = 256 / 46189 - basis u := by
      unfold basis; ring
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith) hS
  linarith

set_option maxHeartbeats 1600000 in
theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -256 / 46189 ≤ basis u := by
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hy1 : u ^ 2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg u) hu
    simpa [sq_abs, pow_two] using h
  have hT : (0:ℝ) ≤ 46189 * (u^2)^5 - 109395 * (u^2)^4 + 90090 * (u^2)^3 - 30030 * (u^2)^2 + 3465 * (u^2) + 193 := by
    have hid : (193 * (u^2)^0 * (1 - (u^2))^14 + 6167 * (u^2)^1 * (1 - (u^2))^13 + 32578 * (u^2)^2 * (1 - (u^2))^12 + 70252 * (u^2)^3 * (1 - (u^2))^11 + 83798 * (u^2)^4 * (1 - (u^2))^10 + 164450 * (u^2)^5 * (1 - (u^2))^9 + 531960 * (u^2)^6 * (1 - (u^2))^8 + 1089660 * (u^2)^7 * (1 - (u^2))^7 + 1306305 * (u^2)^8 * (1 - (u^2))^6 + 935935 * (u^2)^9 * (1 - (u^2))^5 + 382382 * (u^2)^10 * (1 - (u^2))^4 + 71968 * (u^2)^11 * (1 - (u^2))^3 + 832 * (u^2)^12 * (1 - (u^2))^2 + 128 * (u^2)^13 * (1 - (u^2))^1 + 512 * (u^2)^14 * (1 - (u^2))^0) = (46189 * (u^2)^5 - 109395 * (u^2)^4 + 90090 * (u^2)^3 - 30030 * (u^2)^2 + 3465 * (u^2) + 193) := by ring
    rw [← hid]
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hy0 _)) (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - u^2) _)
  have hgoal : (0:ℝ) ≤ basis u + 256 / 46189 := by
    have hid : (46189 * (u^2)^5 - 109395 * (u^2)^4 + 90090 * (u^2)^3 - 30030 * (u^2)^2 + 3465 * (u^2) + 193) / 46189 = basis u + 256 / 46189 := by
      unfold basis; ring
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    exact hT
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 256 / 46189 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩

/-- Lower-side threshold: for a ≤ 0, 1 + a * basis ≥ 0 on [-1,1]
iff a ≥ -46189/256. -/
theorem lower_side_iff {a : ℝ} (ha : a ≤ 0) :
    (∀ u : ℝ, |u| ≤ 1 → 0 ≤ 1 + a * basis u) ↔ -46189 / 256 ≤ a := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    rw [basis_one] at h1
    linarith [h1]
  · intro ha' u hu
    have hb := basis_le hu
    have hmul : a * (256 / 46189) ≤ a * basis u :=
      mul_le_mul_of_nonpos_left hb ha
    linarith [hmul, ha']


theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/22*y^11 -  5/38*y^9 + 45/323*y^7 -  21/323*y^5 + 105/8398*y^3 -  63/92378*y^1)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 11).div_const (22)).add ((((hasDerivAt_id x).pow 9).const_mul (-5)).div_const (38))).add ((((hasDerivAt_id x).pow 7).const_mul (45)).div_const (323))).add ((((hasDerivAt_id x).pow 5).const_mul (-21)).div_const (323))).add ((((hasDerivAt_id x).pow 3).const_mul (105)).div_const (8398))).add ((((hasDerivAt_id x).pow 1).const_mul (-63)).div_const (92378)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/24*y^12 -  9/76*y^10 + 315/2584*y^8 -  35/646*y^6 + 315/33592*y^4 -  63/184756*y^2)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 12).div_const (24)).add ((((hasDerivAt_id x).pow 10).const_mul (-9)).div_const (76))).add ((((hasDerivAt_id x).pow 8).const_mul (315)).div_const (2584))).add ((((hasDerivAt_id x).pow 6).const_mul (-35)).div_const (646))).add ((((hasDerivAt_id x).pow 4).const_mul (315)).div_const (33592))).add ((((hasDerivAt_id x).pow 2).const_mul (-63)).div_const (184756)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/26*y^13 -  45/418*y^11 + 35/323*y^9 -  15/323*y^7 + 63/8398*y^5 -  21/92378*y^3)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 13).div_const (26)).add ((((hasDerivAt_id x).pow 11).const_mul (-45)).div_const (418))).add ((((hasDerivAt_id x).pow 9).const_mul (35)).div_const (323))).add ((((hasDerivAt_id x).pow 7).const_mul (-15)).div_const (323))).add ((((hasDerivAt_id x).pow 5).const_mul (63)).div_const (8398))).add ((((hasDerivAt_id x).pow 3).const_mul (-21)).div_const (92378)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/28*y^14 -  15/152*y^12 + 63/646*y^10 -  105/2584*y^8 + 105/16796*y^6 -  63/369512*y^4)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 14).div_const (28)).add ((((hasDerivAt_id x).pow 12).const_mul (-15)).div_const (152))).add ((((hasDerivAt_id x).pow 10).const_mul (63)).div_const (646))).add ((((hasDerivAt_id x).pow 8).const_mul (-105)).div_const (2584))).add ((((hasDerivAt_id x).pow 6).const_mul (105)).div_const (16796))).add ((((hasDerivAt_id x).pow 4).const_mul (-63)).div_const (369512)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/30*y^15 -  45/494*y^13 + 315/3553*y^11 -  35/969*y^9 + 45/8398*y^7 -  63/461890*y^5)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 15).div_const (30)).add ((((hasDerivAt_id x).pow 13).const_mul (-45)).div_const (494))).add ((((hasDerivAt_id x).pow 11).const_mul (315)).div_const (3553))).add ((((hasDerivAt_id x).pow 9).const_mul (-35)).div_const (969))).add ((((hasDerivAt_id x).pow 7).const_mul (45)).div_const (8398))).add ((((hasDerivAt_id x).pow 5).const_mul (-63)).div_const (461890)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/32*y^16 -  45/532*y^14 + 105/1292*y^12 -  21/646*y^10 + 315/67184*y^8 -  21/184756*y^6)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-45)).div_const (532))).add ((((hasDerivAt_id x).pow 12).const_mul (105)).div_const (1292))).add ((((hasDerivAt_id x).pow 10).const_mul (-21)).div_const (646))).add ((((hasDerivAt_id x).pow 8).const_mul (315)).div_const (67184))).add ((((hasDerivAt_id x).pow 6).const_mul (-21)).div_const (184756)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/34*y^17 -  3/38*y^15 + 315/4199*y^13 -  105/3553*y^11 + 35/8398*y^9 -  9/92378*y^7)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 17).div_const (34)).add ((((hasDerivAt_id x).pow 15).const_mul (-3)).div_const (38))).add ((((hasDerivAt_id x).pow 13).const_mul (315)).div_const (4199))).add ((((hasDerivAt_id x).pow 11).const_mul (-105)).div_const (3553))).add ((((hasDerivAt_id x).pow 9).const_mul (35)).div_const (8398))).add ((((hasDerivAt_id x).pow 7).const_mul (-9)).div_const (92378)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/36*y^18 -  45/608*y^16 + 45/646*y^14 -  35/1292*y^12 + 63/16796*y^10 -  63/739024*y^8)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-45)).div_const (608))).add ((((hasDerivAt_id x).pow 14).const_mul (45)).div_const (646))).add ((((hasDerivAt_id x).pow 12).const_mul (-35)).div_const (1292))).add ((((hasDerivAt_id x).pow 10).const_mul (63)).div_const (16796))).add ((((hasDerivAt_id x).pow 8).const_mul (-63)).div_const (739024)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


theorem basis_moment8 :
    ∫ u in (-1)..(1 : ℝ), u ^ 8 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/38*y^19 -  45/646*y^17 + 21/323*y^15 -  105/4199*y^13 + 315/92378*y^11 -  7/92378*y^9)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-45)).div_const (646))).add ((((hasDerivAt_id x).pow 15).const_mul (21)).div_const (323))).add ((((hasDerivAt_id x).pow 13).const_mul (-105)).div_const (4199))).add ((((hasDerivAt_id x).pow 11).const_mul (315)).div_const (92378))).add ((((hasDerivAt_id x).pow 9).const_mul (-7)).div_const (92378)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


theorem basis_moment9 :
    ∫ u in (-1)..(1 : ℝ), u ^ 9 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 -  5/76*y^18 + 315/5168*y^16 -  15/646*y^14 + 105/33592*y^12 -  63/923780*y^10)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-5)).div_const (76))).add ((((hasDerivAt_id x).pow 16).const_mul (315)).div_const (5168))).add ((((hasDerivAt_id x).pow 14).const_mul (-15)).div_const (646))).add ((((hasDerivAt_id x).pow 12).const_mul (105)).div_const (33592))).add ((((hasDerivAt_id x).pow 10).const_mul (-63)).div_const (923780)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 10 * (basis u / 2) = 65536/44801898141 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 -  45/722*y^19 + 315/5491*y^17 -  7/323*y^15 + 315/109174*y^13 -  63/1016158*y^11)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-45)).div_const (722))).add ((((hasDerivAt_id x).pow 17).const_mul (315)).div_const (5491))).add ((((hasDerivAt_id x).pow 15).const_mul (-7)).div_const (323))).add ((((hasDerivAt_id x).pow 13).const_mul (315)).div_const (109174))).add ((((hasDerivAt_id x).pow 11).const_mul (-63)).div_const (1016158)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 -  9/152*y^20 + 35/646*y^18 -  105/5168*y^16 + 45/16796*y^14 -  21/369512*y^12)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-9)).div_const (152))).add ((((hasDerivAt_id x).pow 18).const_mul (35)).div_const (646))).add ((((hasDerivAt_id x).pow 16).const_mul (-105)).div_const (5168))).add ((((hasDerivAt_id x).pow 14).const_mul (45)).div_const (16796))).add ((((hasDerivAt_id x).pow 12).const_mul (-21)).div_const (369512)))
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 10 * (basis u / 2) = 65536/44801898141 := by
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 11 * (basis u / 2) = -65536*k/12218699493 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 11 * (basis u / 2))
      = fun u : ℝ => (-1/177147*k^11) * (u ^ 0 * (basis u / 2)) + (11/59049*k^10) * (u ^ 1 * (basis u / 2)) + (-55/19683*k^9) * (u ^ 2 * (basis u / 2)) + (55/2187*k^8) * (u ^ 3 * (basis u / 2)) + (-110/729*k^7) * (u ^ 4 * (basis u / 2)) + (154/243*k^6) * (u ^ 5 * (basis u / 2)) + (-154/81*k^5) * (u ^ 6 * (basis u / 2)) + (110/27*k^4) * (u ^ 7 * (basis u / 2)) + (-55/9*k^3) * (u ^ 8 * (basis u / 2)) + (55/9*k^2) * (u ^ 9 * (basis u / 2)) + (-11/3*k) * (u ^ 10 * (basis u / 2)) + (1) * (u ^ 11 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11]
  ring


end

end DecicLegendreCap

#print axioms DecicLegendreCap.integral_basis_half
#print axioms DecicLegendreCap.integral_F
#print axioms DecicLegendreCap.R_pos_sq_interval1
#print axioms DecicLegendreCap.R_neg_sq_interval2
#print axioms DecicLegendreCap.R_pos_sq_interval5
#print axioms DecicLegendreCap.basis_abs_le
#print axioms DecicLegendreCap.lower_side_iff
#print axioms DecicLegendreCap.moment9
#print axioms DecicLegendreCap.moment10
#print axioms DecicLegendreCap.moment11
