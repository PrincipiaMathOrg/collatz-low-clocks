import Mathlib

/-!
Nonic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace NonicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u ^ 9 - 36 * u ^ 7 / 17 + 126 * u ^ 5 / 85 - 84 * u ^ 3 / 221 + 63 * u / 2431

def F (t : ℝ) : ℝ :=
  t ^ 10 / 20 - 9 * t ^ 8 / 68 + 21 * t ^ 6 / 170 - 21 * t ^ 4 / 442
    + 63 * t ^ 2 / 9724 - 7 / 48620

def R (t : ℝ) : ℝ :=
  t ^ 11 / 220 - t ^ 9 / 68 + 3 * t ^ 7 / 170 - 21 * t ^ 5 / 2210
    + 21 * t ^ 3 / 9724 - 7 * t / 48620

def D (y : ℝ) : ℝ := 442 * y ^ 3 - 546 * y ^ 2 + 182 * y - 14

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = 0 := by unfold R; norm_num
theorem R_odd (t : ℝ) : R (-t) = -R t := by unfold R; ring
theorem basis_one : basis 1 = 128 / 12155 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -128 / 12155 := by unfold basis; norm_num
theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := ((((((((hasDerivAt_id x).pow 10).div_const (20)).add ((((hasDerivAt_id x).pow 8).const_mul (-9)).div_const (68))).add ((((hasDerivAt_id x).pow 6).const_mul (21)).div_const (170))).add ((((hasDerivAt_id x).pow 4).const_mul (-21)).div_const (442))).add ((((hasDerivAt_id x).pow 2).const_mul (63)).div_const (9724))).add (hasDerivAt_const x (-7/48620)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := ((((((((hasDerivAt_id x).pow 11).div_const (220)).add ((((hasDerivAt_id x).pow 9).const_mul (-1)).div_const (68))).add ((((hasDerivAt_id x).pow 7).const_mul (3)).div_const (170))).add ((((hasDerivAt_id x).pow 5).const_mul (-21)).div_const (2210))).add ((((hasDerivAt_id x).pow 3).const_mul (21)).div_const (9724))).add ((((hasDerivAt_id x).pow 1).const_mul (-7)).div_const (48620)))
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
  rw [integral_eq_of_deriv hasDerivAt_R (by unfold F; fun_prop)]
  unfold R; norm_num

theorem R_factor (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 *
      (t ^ 6 / 220 - 21 * t ^ 4 / 3740 + 7 * t ^ 2 / 3740 - 7 / 48620) := by
  unfold R; ring

theorem R_eq_D (t : ℝ) : R t = t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 97240 := by
  unfold R D; ring

/-- Exact rational bracket endpoint signs for the cubic factor D
(roots y ≈ 0.109978, 0.393603, 0.731713). -/
theorem D_bracket_signs :
    D (1099 / 10000) < 0 ∧ 0 < D (11 / 100) ∧
    0 < D (3935 / 10000) ∧ D (3937 / 10000) < 0 ∧
    D (7316 / 10000) < 0 ∧ 0 < D (7318 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num

theorem D_neg_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (1099/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1099/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-442*y^3 + 546*y^2 - 182*y + 14) := by
    have ha := ha'
    have hb := hb'
    have hid : (2000000000000 * (y - (0))^0 * ((1099/10000) - y)^3 + 3142600000000 * (y - (0))^1 * ((1099/10000) - y)^2 + 1227284780000 * (y - (0))^2 * ((1099/10000) - y)^1 + 870637406 * (y - (0))^3 * ((1099/10000) - y)^0) / 189624757 = (-442*y^3 + 546*y^2 - 182*y + 14) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2), mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith

theorem D_pos_interval2 {y : ℝ} (ha : (11/100 : ℝ) < y) (hb : y < (787/2000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (11/100 : ℝ) := by linarith
  have hb' : (0:ℝ) < (787/2000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (442*y^3 - 546*y^2 + 182*y - 14) := by
    have ha := ha'
    have hb := hb'
    have hid : (13616000 * (y - (11/100))^0 * ((787/2000) - y)^3 + 176773840800 * (y - (11/100))^1 * ((787/2000) - y)^2 + 96225616680 * (y - (11/100))^2 * ((787/2000) - y)^1 + 35036126 * (y - (11/100))^3 * ((787/2000) - y)^0) / 182284263 = (442*y^3 - 546*y^2 + 182*y - 14) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2), mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith

theorem D_neg_interval3 {y : ℝ} (ha : (3937/10000 : ℝ) < y) (hb : y < (1829/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (3937/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1829/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-442*y^3 + 546*y^2 - 182*y + 14) := by
    have ha := ha'
    have hb := hb'
    have hid : (4097684774 * (y - (3937/10000))^0 * ((1829/2500) - y)^3 + 14336148111496 * (y - (3937/10000))^1 * ((1829/2500) - y)^2 + 31394962058528 * (y - (3937/10000))^2 * ((1829/2500) - y)^1 + 10459280768 * (y - (3937/10000))^3 * ((1829/2500) - y)^0) / 38580208939 = (-442*y^3 + 546*y^2 - 182*y + 14) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2), mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith

theorem D_pos_interval4 {y : ℝ} (ha : (3659/5000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (3659/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (442*y^3 - 546*y^2 + 182*y - 14) := by
    have ha := ha'
    have hb := hb'
    have hid : (1015189118 * (y - (3659/5000))^0 * ((1) - y)^3 + 3120495900000 * (y - (3659/5000))^1 * ((1) - y)^2 + 10053600000000 * (y - (3659/5000))^2 * ((1) - y)^1 + 8000000000000 * (y - (3659/5000))^3 * ((1) - y)^0) / 2411494821 = (442*y^3 - 546*y^2 + 182*y - 14) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2), mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith

theorem R_neg_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1099/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := by
    exact mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith

theorem R_pos_of_neg_sq_interval1 {t : ℝ}
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1099/10000 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := by
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith

theorem R_pos_of_pos_sq_interval2 {t : ℝ}
    (ht : 0 < t) (h1 : (11/100 : ℝ) < t ^ 2) (h2 : t ^ 2 < (787/2000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := by
    exact mul_pos (mul_pos ht hsq) hD
  linarith

theorem R_neg_of_neg_sq_interval2 {t : ℝ}
    (ht : t < 0) (h1 : (11/100 : ℝ) < t ^ 2) (h2 : t ^ 2 < (787/2000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith

theorem R_neg_of_pos_sq_interval3 {t : ℝ}
    (ht : 0 < t) (h1 : (3937/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1829/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := by
    exact mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith

theorem R_pos_of_neg_sq_interval3 {t : ℝ}
    (ht : t < 0) (h1 : (3937/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1829/2500 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := by
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith

theorem R_pos_of_pos_sq_interval4 {t : ℝ}
    (ht : 0 < t) (h1 : (3659/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := by
    exact mul_pos (mul_pos ht hsq) hD
  linarith

theorem R_neg_of_neg_sq_interval4 {t : ℝ}
    (ht : t < 0) (h1 : (3659/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith

set_option maxHeartbeats 1600000 in
theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 128 / 12155 := by
  rw [abs_le] at hu
  have hgoal : (0:ℝ) ≤ 128 / 12155 - basis u := by
    unfold basis
    by_cases hcase0 : u ≤ (-1/2 : ℝ)
    · have ha : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith [hu.1, hu.2]
      have hb : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith [hu.1, hu.2, hcase0]
      have hid : (1048576 * (u - (-1))^0 * ((-1/2) - u)^12 + 786432 * (u - (-1))^1 * ((-1/2) - u)^11 + 4325376 * (u - (-1))^2 * ((-1/2) - u)^10 + 79298560 * (u - (-1))^3 * ((-1/2) - u)^9 + 314265600 * (u - (-1))^4 * ((-1/2) - u)^8 + 620218368 * (u - (-1))^5 * ((-1/2) - u)^7 + 743102976 * (u - (-1))^6 * ((-1/2) - u)^6 + 585243648 * (u - (-1))^7 * ((-1/2) - u)^5 + 314241840 * (u - (-1))^8 * ((-1/2) - u)^4 + 116615400 * (u - (-1))^9 * ((-1/2) - u)^3 + 29589912 * (u - (-1))^10 * ((-1/2) - u)^2 + 4795704 * (u - (-1))^11 * ((-1/2) - u)^1 + 383832 * (u - (-1))^12 * ((-1/2) - u)^0) / 12155 = (128/12155 - (u^9 - 36*u^7/17 + 126*u^5/85 - 84*u^3/221 + 63*u/2431)) := by ring
      rw [← hid]
      apply div_nonneg _ (by norm_num)
      repeat' apply add_nonneg
      all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha _)) (pow_nonneg hb _)
    · by_cases hcase1 : u ≤ (0 : ℝ)
      · have ha : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith [hu.1, hu.2, hcase0]
        have hb : (0:ℝ) ≤ (0 : ℝ) - u := by linarith [hu.1, hu.2, hcase1]
        have hid : (383832 * (u - (-1/2))^0 * ((0) - u)^12 + 4416264 * (u - (-1/2))^1 * ((0) - u)^11 + 25416072 * (u - (-1/2))^2 * ((0) - u)^10 + 95672280 * (u - (-1/2))^3 * ((0) - u)^9 + 250968960 * (u - (-1/2))^4 * ((0) - u)^8 + 462844800 * (u - (-1/2))^5 * ((0) - u)^7 + 599934720 * (u - (-1/2))^6 * ((0) - u)^6 + 545276160 * (u - (-1/2))^7 * ((0) - u)^5 + 344678400 * (u - (-1/2))^8 * ((0) - u)^4 + 148459520 * (u - (-1/2))^9 * ((0) - u)^3 + 41699328 * (u - (-1/2))^10 * ((0) - u)^2 + 6936576 * (u - (-1/2))^11 * ((0) - u)^1 + 524288 * (u - (-1/2))^12 * ((0) - u)^0) / 12155 = (128/12155 - (u^9 - 36*u^7/17 + 126*u^5/85 - 84*u^3/221 + 63*u/2431)) := by ring
        rw [← hid]
        apply div_nonneg _ (by norm_num)
        repeat' apply add_nonneg
        all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha _)) (pow_nonneg hb _)
      · by_cases hcase2 : u ≤ (1/2 : ℝ)
        · have ha : (0:ℝ) ≤ u - (0 : ℝ) := by linarith [hu.1, hu.2, hcase1]
          have hb : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith [hu.1, hu.2, hcase2]
          have hid : (524288 * (u - (0))^0 * ((1/2) - u)^12 + 5646336 * (u - (0))^1 * ((1/2) - u)^11 + 27506688 * (u - (0))^2 * ((1/2) - u)^10 + 82227200 * (u - (0))^3 * ((1/2) - u)^9 + 174366720 * (u - (0))^4 * ((1/2) - u)^8 + 285196032 * (u - (0))^5 * ((1/2) - u)^7 + 368949504 * (u - (0))^6 * ((1/2) - u)^6 + 367627392 * (u - (0))^7 * ((1/2) - u)^5 + 268076160 * (u - (0))^8 * ((1/2) - u)^4 + 135014440 * (u - (0))^9 * ((1/2) - u)^3 + 43789944 * (u - (0))^10 * ((1/2) - u)^2 + 8166648 * (u - (0))^11 * ((1/2) - u)^1 + 664744 * (u - (0))^12 * ((1/2) - u)^0) / 12155 = (128/12155 - (u^9 - 36*u^7/17 + 126*u^5/85 - 84*u^3/221 + 63*u/2431)) := by ring
          rw [← hid]
          apply div_nonneg _ (by norm_num)
          repeat' apply add_nonneg
          all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha _)) (pow_nonneg hb _)
        · have ha : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith [hu.1, hu.2, hcase2]
          have hb : (0:ℝ) ≤ (1 : ℝ) - u := by linarith [hu.1, hu.2]
          have hid : (664744 * (u - (1/2))^0 * ((1) - u)^12 + 7787208 * (u - (1/2))^1 * ((1) - u)^11 + 39616104 * (u - (1/2))^2 * ((1) - u)^10 + 114071320 * (u - (1/2))^3 * ((1) - u)^9 + 204803280 * (u - (1/2))^4 * ((1) - u)^8 + 245228544 * (u - (1/2))^5 * ((1) - u)^7 + 225781248 * (u - (1/2))^6 * ((1) - u)^6 + 210253824 * (u - (1/2))^7 * ((1) - u)^5 + 204779520 * (u - (1/2))^8 * ((1) - u)^4 + 151388160 * (u - (1/2))^9 * ((1) - u)^3 + 64880640 * (u - (1/2))^10 * ((1) - u)^2 + 11796480 * (u - (1/2))^11 * ((1) - u)^1) / 12155 = (128/12155 - (u^9 - 36*u^7/17 + 126*u^5/85 - 84*u^3/221 + 63*u/2431)) := by ring
          rw [← hid]
          apply div_nonneg _ (by norm_num)
          repeat' apply add_nonneg
          all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha _)) (pow_nonneg hb _)
  linarith

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -128 / 12155 ≤ basis u := by
  have h := basis_le (u := -u) (by rwa [abs_neg])
  rw [basis_odd] at h
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 128 / 12155 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩

theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^10/20 - 9*y^8/68 + 21*y^6/170 - 21*y^4/442 + 63*y^2/9724)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 10).div_const (20)).add ((((hasDerivAt_id x).pow 8).const_mul (-9)).div_const (68))).add ((((hasDerivAt_id x).pow 6).const_mul (21)).div_const (170))).add ((((hasDerivAt_id x).pow 4).const_mul (-21)).div_const (442))).add ((((hasDerivAt_id x).pow 2).const_mul (63)).div_const (9724)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^11/22 - 2*y^9/17 + 9*y^7/85 - 42*y^5/1105 + 21*y^3/4862)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 11).div_const (22)).add ((((hasDerivAt_id x).pow 9).const_mul (-2)).div_const (17))).add ((((hasDerivAt_id x).pow 7).const_mul (9)).div_const (85))).add ((((hasDerivAt_id x).pow 5).const_mul (-42)).div_const (1105))).add ((((hasDerivAt_id x).pow 3).const_mul (21)).div_const (4862)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^12/24 - 9*y^10/85 + 63*y^8/680 - 7*y^6/221 + 63*y^4/19448)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 12).div_const (24)).add ((((hasDerivAt_id x).pow 10).const_mul (-9)).div_const (85))).add ((((hasDerivAt_id x).pow 8).const_mul (63)).div_const (680))).add ((((hasDerivAt_id x).pow 6).const_mul (-7)).div_const (221))).add ((((hasDerivAt_id x).pow 4).const_mul (63)).div_const (19448)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^13/26 - 18*y^11/187 + 7*y^9/85 - 6*y^7/221 + 63*y^5/24310)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 13).div_const (26)).add ((((hasDerivAt_id x).pow 11).const_mul (-18)).div_const (187))).add ((((hasDerivAt_id x).pow 9).const_mul (7)).div_const (85))).add ((((hasDerivAt_id x).pow 7).const_mul (-6)).div_const (221))).add ((((hasDerivAt_id x).pow 5).const_mul (63)).div_const (24310)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^14/28 - 3*y^12/34 + 63*y^10/850 - 21*y^8/884 + 21*y^6/9724)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 14).div_const (28)).add ((((hasDerivAt_id x).pow 12).const_mul (-3)).div_const (34))).add ((((hasDerivAt_id x).pow 10).const_mul (63)).div_const (850))).add ((((hasDerivAt_id x).pow 8).const_mul (-21)).div_const (884))).add ((((hasDerivAt_id x).pow 6).const_mul (21)).div_const (9724)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^15/30 - 18*y^13/221 + 63*y^11/935 - 14*y^9/663 + 9*y^7/4862)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 15).div_const (30)).add ((((hasDerivAt_id x).pow 13).const_mul (-18)).div_const (221))).add ((((hasDerivAt_id x).pow 11).const_mul (63)).div_const (935))).add ((((hasDerivAt_id x).pow 9).const_mul (-14)).div_const (663))).add ((((hasDerivAt_id x).pow 7).const_mul (9)).div_const (4862)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^16/32 - 9*y^14/119 + 21*y^12/340 - 21*y^10/1105 + 63*y^8/38896)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-9)).div_const (119))).add ((((hasDerivAt_id x).pow 12).const_mul (21)).div_const (340))).add ((((hasDerivAt_id x).pow 10).const_mul (-21)).div_const (1105))).add ((((hasDerivAt_id x).pow 8).const_mul (63)).div_const (38896)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^17/34 - 6*y^15/85 + 63*y^13/1105 - 42*y^11/2431 + 7*y^9/4862)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 17).div_const (34)).add ((((hasDerivAt_id x).pow 15).const_mul (-6)).div_const (85))).add ((((hasDerivAt_id x).pow 13).const_mul (63)).div_const (1105))).add ((((hasDerivAt_id x).pow 11).const_mul (-42)).div_const (2431))).add ((((hasDerivAt_id x).pow 9).const_mul (7)).div_const (4862)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^18/36 - 9*y^16/136 + 9*y^14/170 - 7*y^12/442 + 63*y^10/48620)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-9)).div_const (136))).add ((((hasDerivAt_id x).pow 14).const_mul (9)).div_const (170))).add ((((hasDerivAt_id x).pow 12).const_mul (-7)).div_const (442))).add ((((hasDerivAt_id x).pow 10).const_mul (63)).div_const (48620)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem basis_moment9 :
    ∫ u in (-1)..(1 : ℝ), u ^ 9 * (basis u / 2) = 16384/2807136475 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^19/38 - 18*y^17/289 + 21*y^15/425 - 42*y^13/2873 + 63*y^11/53482)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-18)).div_const (289))).add ((((hasDerivAt_id x).pow 15).const_mul (21)).div_const (425))).add ((((hasDerivAt_id x).pow 13).const_mul (-42)).div_const (2873))).add ((((hasDerivAt_id x).pow 11).const_mul (63)).div_const (53482)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment0 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 0 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 0 * (basis u / 2))
      = fun u : ℝ => (1) * (u ^ 0 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  
  rw [intervalIntegral.integral_const_mul, basis_moment0]
  ring

theorem moment1 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 1 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 1 * (basis u / 2))
      = fun u : ℝ => (-c) * (u ^ 0 * (basis u / 2)) + (1) * (u ^ 1 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1]
  ring

theorem moment2 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 2 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 2 * (basis u / 2))
      = fun u : ℝ => (c^2) * (u ^ 0 * (basis u / 2)) + (-2*c) * (u ^ 1 * (basis u / 2)) + (1) * (u ^ 2 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2]
  ring

theorem moment3 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 3 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 3 * (basis u / 2))
      = fun u : ℝ => (-c^3) * (u ^ 0 * (basis u / 2)) + (3*c^2) * (u ^ 1 * (basis u / 2)) + (-3*c) * (u ^ 2 * (basis u / 2)) + (1) * (u ^ 3 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3]
  ring

theorem moment4 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 4 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 4 * (basis u / 2))
      = fun u : ℝ => (c^4) * (u ^ 0 * (basis u / 2)) + (-4*c^3) * (u ^ 1 * (basis u / 2)) + (6*c^2) * (u ^ 2 * (basis u / 2)) + (-4*c) * (u ^ 3 * (basis u / 2)) + (1) * (u ^ 4 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4]
  ring

theorem moment5 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 5 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 5 * (basis u / 2))
      = fun u : ℝ => (-c^5) * (u ^ 0 * (basis u / 2)) + (5*c^4) * (u ^ 1 * (basis u / 2)) + (-10*c^3) * (u ^ 2 * (basis u / 2)) + (10*c^2) * (u ^ 3 * (basis u / 2)) + (-5*c) * (u ^ 4 * (basis u / 2)) + (1) * (u ^ 5 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5]
  ring

theorem moment6 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 6 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 6 * (basis u / 2))
      = fun u : ℝ => (c^6) * (u ^ 0 * (basis u / 2)) + (-6*c^5) * (u ^ 1 * (basis u / 2)) + (15*c^4) * (u ^ 2 * (basis u / 2)) + (-20*c^3) * (u ^ 3 * (basis u / 2)) + (15*c^2) * (u ^ 4 * (basis u / 2)) + (-6*c) * (u ^ 5 * (basis u / 2)) + (1) * (u ^ 6 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6]
  ring

theorem moment7 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 7 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 7 * (basis u / 2))
      = fun u : ℝ => (-c^7) * (u ^ 0 * (basis u / 2)) + (7*c^6) * (u ^ 1 * (basis u / 2)) + (-21*c^5) * (u ^ 2 * (basis u / 2)) + (35*c^4) * (u ^ 3 * (basis u / 2)) + (-35*c^3) * (u ^ 4 * (basis u / 2)) + (21*c^2) * (u ^ 5 * (basis u / 2)) + (-7*c) * (u ^ 6 * (basis u / 2)) + (1) * (u ^ 7 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7]
  ring

theorem moment8 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 8 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - c) ^ 8 * (basis u / 2))
      = fun u : ℝ => (c^8) * (u ^ 0 * (basis u / 2)) + (-8*c^7) * (u ^ 1 * (basis u / 2)) + (28*c^6) * (u ^ 2 * (basis u / 2)) + (-56*c^5) * (u ^ 3 * (basis u / 2)) + (70*c^4) * (u ^ 4 * (basis u / 2)) + (-56*c^3) * (u ^ 5 * (basis u / 2)) + (28*c^2) * (u ^ 6 * (basis u / 2)) + (-8*c) * (u ^ 7 * (basis u / 2)) + (1) * (u ^ 8 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8]
  ring

theorem moment9 (c : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - c) ^ 9 * (basis u / 2) = 16384/2807136475 := by
  have hexp : (fun u : ℝ => (u - c) ^ 9 * (basis u / 2))
      = fun u : ℝ => (-c^9) * (u ^ 0 * (basis u / 2)) + (9*c^8) * (u ^ 1 * (basis u / 2)) + (-36*c^7) * (u ^ 2 * (basis u / 2)) + (84*c^6) * (u ^ 3 * (basis u / 2)) + (-126*c^5) * (u ^ 4 * (basis u / 2)) + (126*c^4) * (u ^ 5 * (basis u / 2)) + (-84*c^3) * (u ^ 6 * (basis u / 2)) + (36*c^2) * (u ^ 7 * (basis u / 2)) + (-9*c) * (u ^ 8 * (basis u / 2)) + (1) * (u ^ 9 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9]
  ring

end

end NonicLegendreCap

#print axioms NonicLegendreCap.integral_basis_half
#print axioms NonicLegendreCap.integral_F
#print axioms NonicLegendreCap.R_neg_of_pos_sq_interval1
#print axioms NonicLegendreCap.R_pos_of_pos_sq_interval2
#print axioms NonicLegendreCap.R_neg_of_neg_sq_interval2
#print axioms NonicLegendreCap.basis_abs_le
#print axioms NonicLegendreCap.moment8
#print axioms NonicLegendreCap.moment9
