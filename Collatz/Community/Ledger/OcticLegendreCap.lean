import Mathlib

/-!
Octic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace OcticLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u ^ 8 - 28 * u ^ 6 / 15 + 14 * u ^ 4 / 13 - 28 * u ^ 2 / 143 + 7 / 1287

def F (t : ℝ) : ℝ :=
  7 * t / 2574 - 14 * t ^ 3 / 429 + 7 * t ^ 5 / 65 - 2 * t ^ 7 / 15 + t ^ 9 / 18

def R (t : ℝ) : ℝ :=
  (t ^ 2 - 1) ^ 2 * (t ^ 6 / 180 - t ^ 4 / 180 + t ^ 2 / 780 - 1 / 25740)

def D (y : ℝ) : ℝ := 143 * y ^ 3 - 143 * y ^ 2 + 33 * y - 1

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = -1 / 25740 := by unfold R; norm_num
theorem basis_one : basis 1 = 128 / 6435 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 128 / 6435 := by unfold basis; norm_num

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((hasDerivAt_id x).pow 1).const_mul (7)).div_const (2574)).sub
    ((((hasDerivAt_id x).pow 3).const_mul (14)).div_const (429))).add
    ((((hasDerivAt_id x).pow 5).const_mul (7)).div_const (65))).sub
    ((((hasDerivAt_id x).pow 7).const_mul (2)).div_const (15))).add
    (((hasDerivAt_id x).pow 9).div_const (18))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp
    ring

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1)..t, basis u / 2 = F t := by
  rw [integral_eq_of_deriv hasDerivAt_F (by unfold basis; fun_prop)]
  unfold F; norm_num

theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  have h : HasDerivAt (fun t : ℝ =>
      t ^ 10 / 180 - t ^ 8 / 60 + 7 * t ^ 6 / 390 - 7 * t ^ 4 / 858
        + 7 * t ^ 2 / 5148 - 1 / 25740) (F x) x := by
    unfold F
    have hterm := (((((((((hasDerivAt_id x).pow 10).div_const (180)).sub
      (((hasDerivAt_id x).pow 8).div_const (60))).add
      ((((hasDerivAt_id x).pow 6).const_mul (7)).div_const (390))).sub
      ((((hasDerivAt_id x).pow 4).const_mul (7)).div_const (858))).add
      ((((hasDerivAt_id x).pow 2).const_mul (7)).div_const (5148))).sub
      (hasDerivAt_const x (1 / 25740))))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  have heq : R = fun t : ℝ =>
      t ^ 10 / 180 - t ^ 8 / 60 + 7 * t ^ 6 / 390 - 7 * t ^ 4 / 858
        + 7 * t ^ 2 / 5148 - 1 / 25740 := by
    ext t
    unfold R
    ring
  rw [heq]
  exact h

theorem integral_F (t : ℝ) : ∫ u in (-1)..t, F u = R t := by
  rw [integral_eq_of_deriv hasDerivAt_R (by unfold F; fun_prop)]
  unfold R; norm_num

theorem R_eq_D (t : ℝ) : R t = (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 25740 := by
  unfold R D; ring

/-- Exact rational bracket endpoint signs for the cubic factor D. -/
theorem D_bracket_signs :
    D (355 / 10000) < 0 ∧ 0 < D (357 / 10000) ∧
    0 < D (2922 / 10000) ∧ D (2924 / 10000) < 0 ∧
    D (6720 / 10000) < 0 ∧ 0 < D (6723 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


theorem D_neg_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (71/2000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (71/2000 : ℝ) - y := by linarith
  -- Bernstein certificate on the interval
  have hpos : (0:ℝ) < (-143*y^3 + 143*y^2 - 33*y + 1) := by
    have ha := ha'
    have hb := hb'
    have hid : (8000000000 * (y - (0))^0 * ((71/2000) - y)^3 + 14628000000 * (y - (0))^1 * ((71/2000) - y)^2 + 6697726000 * (y - (0))^2 * ((71/2000) - y)^1 + 18544727 * (y - (0))^3 * ((71/2000) - y)^0) / 357911 = (-143*y^3 + 143*y^2 - 33*y + 1) := by ring
    rw [← hid]
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2),
      mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval2 {y : ℝ} (ha : (357/10000 : ℝ) < y) (hb : y < (1461/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (357/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1461/5000 : ℝ) - y := by linarith
  -- Bernstein certificate on the interval
  have hpos : (0:ℝ) < (143*y^3 - 143*y^2 + 33*y - 1) := by
    have ha := ha'
    have hb := hb'
    have hid : (2354328899 * (y - (357/10000))^0 * ((1461/5000) - y)^3 + 5992889654562 * (y - (357/10000))^1 * ((1461/5000) - y)^2 + 3578052618852 * (y - (357/10000))^2 * ((1461/5000) - y)^1 + 744127064 * (y - (357/10000))^3 * ((1461/5000) - y)^0) / 16875712125 = (143*y^3 - 143*y^2 + 33*y - 1) := by ring
    rw [← hid]
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2),
      mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_neg_interval3 {y : ℝ} (ha : (731/2500 : ℝ) < y) (hb : y < (84/125 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (731/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (84/125 : ℝ) - y := by linarith
  -- Bernstein certificate on the interval
  have hpos : (0:ℝ) < (-143*y^3 + 143*y^2 - 33*y + 1) := by
    have ha := ha'
    have hb := hb'
    have hid : (31949087 * (y - (731/2500))^0 * ((84/125) - y)^3 + 82824097580 * (y - (731/2500))^1 * ((84/125) - y)^2 + 205089632400 * (y - (731/2500))^2 * ((84/125) - y)^1 + 79624000 * (y - (731/2500))^3 * ((84/125) - y)^0) / 854670349 = (-143*y^3 + 143*y^2 - 33*y + 1) := by ring
    rw [← hid]
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2),
      mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem D_pos_interval4 {y : ℝ} (ha : (6723/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (6723/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  -- Bernstein certificate on the interval
  have hpos : (0:ℝ) < (143*y^3 - 143*y^2 + 33*y - 1) := by
    have ha := ha'
    have hb := hb'
    have hid : (5278404581 * (y - (6723/10000))^0 * ((1) - y)^3 + 11362364940000 * (y - (6723/10000))^1 * ((1) - y)^2 + 38324800000000 * (y - (6723/10000))^2 * ((1) - y)^1 + 32000000000000 * (y - (6723/10000))^3 * ((1) - y)^0) / 35190814933 = (143*y^3 - 143*y^2 + 33*y - 1) := by ring
    rw [← hid]
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 3), mul_pos (pow_pos ha 1) (pow_pos hb 2),
      mul_pos (pow_pos ha 2) (pow_pos hb 1), mul_pos (pow_pos ha 3) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_neg_of_sq_interval1 {t : ℝ} (h1 : (0:ℝ) < t ^ 2)
    (h2 : t ^ 2 < 355 / 10000) : R t < 0 := by
  rw [R_eq_D]
  have hD := D_neg_interval1 (y := t ^ 2) (by linarith) (by linarith)
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have := mul_neg_of_pos_of_neg hsq hD
  linarith

theorem R_pos_of_sq_interval2 {t : ℝ} (h1 : (357 / 10000 : ℝ) < t ^ 2)
    (h2 : t ^ 2 < 2922 / 10000) : 0 < R t := by
  rw [R_eq_D]
  have hD := D_pos_interval2 (y := t ^ 2) (by linarith) (by linarith)
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have := mul_pos hsq hD
  linarith

theorem R_neg_of_sq_interval3 {t : ℝ} (h1 : (2924 / 10000 : ℝ) < t ^ 2)
    (h2 : t ^ 2 < 6720 / 10000) : R t < 0 := by
  rw [R_eq_D]
  have hD := D_neg_interval3 (y := t ^ 2) (by linarith) (by linarith)
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have := mul_neg_of_pos_of_neg hsq hD
  linarith

theorem R_pos_of_sq_interval4 {t : ℝ} (h1 : (6723 / 10000 : ℝ) < t ^ 2)
    (h2 : t ^ 2 < 1) : 0 < R t := by
  rw [R_eq_D]
  have hD := D_pos_interval4 (y := t ^ 2) (by linarith) (by linarith)
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have := mul_pos hsq hD
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 128 / 6435 := by
  have hy1 : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  set y := u ^ 2 with hydef
  have ha : (0:ℝ) ≤ y - (0 : ℝ) := by simpa using hy0
  have hb : (0:ℝ) ≤ (1 : ℝ) - y := by linarith
  have hS : (0:ℝ) ≤ (2145*y^3 - 1859*y^2 + 451*y + 31) := by
    have hid : (31 * (y - (0))^0 * ((1) - y)^7 + 668 * (y - (0))^1 * ((1) - y)^6 + 1498 * (y - (0))^2 * ((1) - y)^5 + 700 * (y - (0))^3 * ((1) - y)^4 + 95 * (y - (0))^4 * ((1) - y)^3 + 1696 * (y - (0))^5 * ((1) - y)^2 + 2208 * (y - (0))^6 * ((1) - y)^1 + 768 * (y - (0))^7 * ((1) - y)^0) / 1 = (2145*y^3 - 1859*y^2 + 451*y + 31) := by ring
    rw [← hid]
    nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 7), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 6),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 5), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 4),
      mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 1), mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 0)]
  have hbasis : basis u =
      y ^ 4 - 28 * y ^ 3 / 15 + 14 * y ^ 2 / 13 - 28 * y / 143 + 7 / 1287 := by
    unfold basis
    rw [← hydef]
    ring
  rw [hbasis]
  nlinarith [mul_nonneg hb hS]


theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -128 / 6435 ≤ basis u := by
  have hy1 : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hy0 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  set y := u ^ 2 with hydef
  have ha : (0:ℝ) ≤ y - (0 : ℝ) := by simpa using hy0
  have hb : (0:ℝ) ≤ (1 : ℝ) - y := by linarith
  have hB : (0:ℝ) ≤ (y^4 - 28*y^3/15 + 14*y^2/13 - 28*y/143 + 163/6435) := by
    have hid : (163 * (y - (0))^0 * ((1) - y)^9 + 207 * (y - (0))^1 * ((1) - y)^8 + 2718 * (y - (0))^2 * ((1) - y)^7 + 14910 * (y - (0))^3 * ((1) - y)^6 + 29871 * (y - (0))^4 * ((1) - y)^5 + 26883 * (y - (0))^5 * ((1) - y)^4 + 9792 * (y - (0))^6 * ((1) - y)^3 + 288 * (y - (0))^7 * ((1) - y)^2 + 256 * (y - (0))^9 * ((1) - y)^0) / 6435 = (y^4 - 28*y^3/15 + 14*y^2/13 - 28*y/143 + 163/6435) := by ring
    rw [← hid]
    nlinarith [mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 9), mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 8),
      mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 7), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 6),
      mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 5), mul_nonneg (pow_nonneg ha 5) (pow_nonneg hb 4),
      mul_nonneg (pow_nonneg ha 6) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 7) (pow_nonneg hb 2),
      mul_nonneg (pow_nonneg ha 9) (pow_nonneg hb 0)]
  have hbasis : basis u =
      y ^ 4 - 28 * y ^ 3 / 15 + 14 * y ^ 2 / 13 - 28 * y / 143 + 7 / 1287 := by
    unfold basis
    rw [← hydef]
    ring
  rw [hbasis]
  linarith


theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 128 / 6435 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩

/-- Lower side of o-only positivity: necessary, and sufficient on o ≤ 0. -/
theorem o_lower_necessary {o : ℝ}
    (h : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 1 + o * basis u) :
    -6435 / 128 ≤ o := by
  have h1 := h 1 (by norm_num)
  rw [basis_one] at h1
  linarith

theorem o_lower_sufficient {o : ℝ} (ho1 : -6435 / 128 ≤ o) (ho2 : o ≤ 0) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 1 + o * basis u := by
  intro u hu
  have hb := basis_le (by
    rw [abs_le]
    exact ⟨hu.1, hu.2⟩)
  nlinarith [mul_nonneg (neg_nonneg.mpr ho2) (sub_nonneg.mpr hb)]

theorem o_abs_sufficient {o : ℝ} (ho : |o| ≤ 6435 / 128) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 1 + o * basis u := by
  intro u hu
  have hb := basis_abs_le (by
    rw [abs_le]
    exact ⟨hu.1, hu.2⟩)
  have hprod : |o * basis u| ≤ 1 := by
    calc |o * basis u| = |o| * |basis u| := abs_mul o (basis u)
      _ ≤ (6435 / 128) * (128 / 6435) :=
          mul_le_mul ho hb (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have := neg_abs_le (o * basis u)
  linarith




theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^9/18 - 2*y^7/15 + 7*y^5/65 - 14*y^3/429 + 7*y/2574)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 9).div_const (18)).add ((((hasDerivAt_id x).pow 7).const_mul (-2)).div_const (15))).add ((((hasDerivAt_id x).pow 5).const_mul (7)).div_const (65))).add ((((hasDerivAt_id x).pow 3).const_mul (-14)).div_const (429))).add ((((hasDerivAt_id x).pow 1).const_mul (7)).div_const (2574)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^10/20 - 7*y^8/60 + 7*y^6/78 - 7*y^4/286 + 7*y^2/5148)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 10).div_const (20)).add ((((hasDerivAt_id x).pow 8).const_mul (-7)).div_const (60))).add ((((hasDerivAt_id x).pow 6).const_mul (7)).div_const (78))).add ((((hasDerivAt_id x).pow 4).const_mul (-7)).div_const (286))).add ((((hasDerivAt_id x).pow 2).const_mul (7)).div_const (5148)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^11/22 - 14*y^9/135 + y^7/13 - 14*y^5/715 + 7*y^3/7722)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 11).div_const (22)).add ((((hasDerivAt_id x).pow 9).const_mul (-14)).div_const (135))).add (((hasDerivAt_id x).pow 7).div_const (13))).add ((((hasDerivAt_id x).pow 5).const_mul (-14)).div_const (715))).add ((((hasDerivAt_id x).pow 3).const_mul (7)).div_const (7722)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^12/24 - 7*y^10/75 + 7*y^8/104 - 7*y^6/429 + 7*y^4/10296)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 12).div_const (24)).add ((((hasDerivAt_id x).pow 10).const_mul (-7)).div_const (75))).add ((((hasDerivAt_id x).pow 8).const_mul (7)).div_const (104))).add ((((hasDerivAt_id x).pow 6).const_mul (-7)).div_const (429))).add ((((hasDerivAt_id x).pow 4).const_mul (7)).div_const (10296)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^13/26 - 14*y^11/165 + 7*y^9/117 - 2*y^7/143 + 7*y^5/12870)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 13).div_const (26)).add ((((hasDerivAt_id x).pow 11).const_mul (-14)).div_const (165))).add ((((hasDerivAt_id x).pow 9).const_mul (7)).div_const (117))).add ((((hasDerivAt_id x).pow 7).const_mul (-2)).div_const (143))).add ((((hasDerivAt_id x).pow 5).const_mul (7)).div_const (12870)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^14/28 - 7*y^12/90 + 7*y^10/130 - 7*y^8/572 + 7*y^6/15444)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 14).div_const (28)).add ((((hasDerivAt_id x).pow 12).const_mul (-7)).div_const (90))).add ((((hasDerivAt_id x).pow 10).const_mul (7)).div_const (130))).add ((((hasDerivAt_id x).pow 8).const_mul (-7)).div_const (572))).add ((((hasDerivAt_id x).pow 6).const_mul (7)).div_const (15444)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^15/30 - 14*y^13/195 + 7*y^11/143 - 14*y^9/1287 + y^7/2574)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 15).div_const (30)).add ((((hasDerivAt_id x).pow 13).const_mul (-14)).div_const (195))).add ((((hasDerivAt_id x).pow 11).const_mul (7)).div_const (143))).add ((((hasDerivAt_id x).pow 9).const_mul (-14)).div_const (1287))).add (((hasDerivAt_id x).pow 7).div_const (2574)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^16/32 - y^14/15 + 7*y^12/156 - 7*y^10/715 + 7*y^8/20592)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-1)).div_const (15))).add ((((hasDerivAt_id x).pow 12).const_mul (7)).div_const (156))).add ((((hasDerivAt_id x).pow 10).const_mul (-7)).div_const (715))).add ((((hasDerivAt_id x).pow 8).const_mul (7)).div_const (20592)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


theorem basis_moment8 :
    ∫ u in (-1)..(1 : ℝ), u ^ 8 * (basis u / 2) = 16384/703956825 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^17/34 - 14*y^15/225 + 7*y^13/169 - 14*y^11/1573 + 7*y^9/23166)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 17).div_const (34)).add ((((hasDerivAt_id x).pow 15).const_mul (-14)).div_const (225))).add ((((hasDerivAt_id x).pow 13).const_mul (7)).div_const (169))).add ((((hasDerivAt_id x).pow 11).const_mul (-14)).div_const (1573))).add ((((hasDerivAt_id x).pow 9).const_mul (7)).div_const (23166)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^18/36 - 7*y^16/120 + y^14/26 - 7*y^12/858 + 7*y^10/25740)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-7)).div_const (120))).add (((hasDerivAt_id x).pow 14).div_const (26))).add ((((hasDerivAt_id x).pow 12).const_mul (-7)).div_const (858))).add ((((hasDerivAt_id x).pow 10).const_mul (7)).div_const (25740)))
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
      = fun u : ℝ => (-k/3) * (u ^ 0 * (basis u / 2)) + (1) * (u ^ 1 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1]
  ring


theorem moment2 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 2 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 2 * (basis u / 2))
      = fun u : ℝ => (k^2/9) * (u ^ 0 * (basis u / 2)) + (-2*k/3) * (u ^ 1 * (basis u / 2)) + (1) * (u ^ 2 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2]
  ring


theorem moment3 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 3 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 3 * (basis u / 2))
      = fun u : ℝ => (-k^3/27) * (u ^ 0 * (basis u / 2)) + (k^2/3) * (u ^ 1 * (basis u / 2)) + (-k) * (u ^ 2 * (basis u / 2)) + (1) * (u ^ 3 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3]
  ring


theorem moment4 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 4 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 4 * (basis u / 2))
      = fun u : ℝ => (k^4/81) * (u ^ 0 * (basis u / 2)) + (-4*k^3/27) * (u ^ 1 * (basis u / 2)) + (2*k^2/3) * (u ^ 2 * (basis u / 2)) + (-4*k/3) * (u ^ 3 * (basis u / 2)) + (1) * (u ^ 4 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4]
  ring


theorem moment5 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 5 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 5 * (basis u / 2))
      = fun u : ℝ => (-k^5/243) * (u ^ 0 * (basis u / 2)) + (5*k^4/81) * (u ^ 1 * (basis u / 2)) + (-10*k^3/27) * (u ^ 2 * (basis u / 2)) + (10*k^2/9) * (u ^ 3 * (basis u / 2)) + (-5*k/3) * (u ^ 4 * (basis u / 2)) + (1) * (u ^ 5 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5]
  ring


theorem moment6 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 6 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 6 * (basis u / 2))
      = fun u : ℝ => (k^6/729) * (u ^ 0 * (basis u / 2)) + (-2*k^5/81) * (u ^ 1 * (basis u / 2)) + (5*k^4/27) * (u ^ 2 * (basis u / 2)) + (-20*k^3/27) * (u ^ 3 * (basis u / 2)) + (5*k^2/3) * (u ^ 4 * (basis u / 2)) + (-2*k) * (u ^ 5 * (basis u / 2)) + (1) * (u ^ 6 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6]
  ring


theorem moment7 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 7 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 7 * (basis u / 2))
      = fun u : ℝ => (-k^7/2187) * (u ^ 0 * (basis u / 2)) + (7*k^6/729) * (u ^ 1 * (basis u / 2)) + (-7*k^5/81) * (u ^ 2 * (basis u / 2)) + (35*k^4/81) * (u ^ 3 * (basis u / 2)) + (-35*k^3/27) * (u ^ 4 * (basis u / 2)) + (7*k^2/3) * (u ^ 5 * (basis u / 2)) + (-7*k/3) * (u ^ 6 * (basis u / 2)) + (1) * (u ^ 7 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7]
  ring


theorem moment8 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 8 * (basis u / 2) = 16384/703956825 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 8 * (basis u / 2))
      = fun u : ℝ => (k^8/6561) * (u ^ 0 * (basis u / 2)) + (-8*k^7/2187) * (u ^ 1 * (basis u / 2)) + (28*k^6/729) * (u ^ 2 * (basis u / 2)) + (-56*k^5/243) * (u ^ 3 * (basis u / 2)) + (70*k^4/81) * (u ^ 4 * (basis u / 2)) + (-56*k^3/27) * (u ^ 5 * (basis u / 2)) + (28*k^2/9) * (u ^ 6 * (basis u / 2)) + (-8*k/3) * (u ^ 7 * (basis u / 2)) + (1) * (u ^ 8 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8]
  ring


theorem moment9 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 9 * (basis u / 2) = -16384*k/234652275 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 9 * (basis u / 2))
      = fun u : ℝ => (-k^9/19683) * (u ^ 0 * (basis u / 2)) + (k^8/729) * (u ^ 1 * (basis u / 2)) + (-4*k^7/243) * (u ^ 2 * (basis u / 2)) + (28*k^6/243) * (u ^ 3 * (basis u / 2)) + (-14*k^5/27) * (u ^ 4 * (basis u / 2)) + (14*k^4/9) * (u ^ 5 * (basis u / 2)) + (-28*k^3/9) * (u ^ 6 * (basis u / 2)) + (4*k^2) * (u ^ 7 * (basis u / 2)) + (-3*k) * (u ^ 8 * (basis u / 2)) + (1) * (u ^ 9 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9]
  ring


end

end OcticLegendreCap

#print axioms OcticLegendreCap.integral_basis_half
#print axioms OcticLegendreCap.integral_F
#print axioms OcticLegendreCap.R_neg_of_sq_interval1
#print axioms OcticLegendreCap.R_pos_of_sq_interval2
#print axioms OcticLegendreCap.R_neg_of_sq_interval3
#print axioms OcticLegendreCap.R_pos_of_sq_interval4
#print axioms OcticLegendreCap.basis_abs_le
#print axioms OcticLegendreCap.o_lower_necessary
#print axioms OcticLegendreCap.moment7
#print axioms OcticLegendreCap.moment8
#print axioms OcticLegendreCap.moment9
