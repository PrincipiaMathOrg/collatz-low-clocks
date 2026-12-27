import Mathlib

/-!
Quintic Legendre cap law (thinking-g), abstract closed forms.
Density basis stated explicitly; no census identification.
Gamma/persistence/StepOnS are NOT claimed.
-/

namespace QuinticLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ := u ^ 5 - 10 * u ^ 3 / 9 + 5 * u / 21

def density (k q r v z u : ℝ) : ℝ :=
  (1 + k * u + q * (u ^ 2 - 1 / 3) + r * (u ^ 3 - 3 * u / 5)
    + v * (u ^ 4 - 6 * u ^ 2 / 7 + 3 / 35) + z * basis u) / 2

def F (t : ℝ) : ℝ := t ^ 6 / 12 - 5 * t ^ 4 / 36 + 5 * t ^ 2 / 84 - 1 / 252

def G (t : ℝ) : ℝ := t * (t ^ 2 - 1) ^ 2 * (3 * t ^ 2 - 1) / 252

theorem F_factor (t : ℝ) :
    F t = (t ^ 2 - 1) * (t ^ 4 / 12 - t ^ 2 / 18 + 1 / 252) := by
  unfold F; ring

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1)..t, basis u / 2 = F t := by
  have h : ∀ x, HasDerivAt F (basis x / 2) x := by
    intro x
    unfold F basis
    have hterm := ((((((hasDerivAt_id x).pow 6).div_const (12)).sub ((((hasDerivAt_id x).pow 4).const_mul (5)).div_const (36))).add ((((hasDerivAt_id x).pow 2).const_mul (5)).div_const (84))).sub (hasDerivAt_const x (1/252)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  unfold F; norm_num

theorem integral_F (t : ℝ) :
    ∫ u in (-1)..t, F u = G t := by
  have h : ∀ x, HasDerivAt G (F x) x := by
    intro x
    unfold G F
    have hterm := ((((hasDerivAt_id x).mul
      ((((hasDerivAt_id x).pow 2).sub_const 1).pow 2)).mul
      ((((hasDerivAt_id x).pow 2).const_mul 3).sub_const 1)).div_const 252)
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold F; fun_prop)]
  unfold G; norm_num

theorem G_eq_zero {t : ℝ} (h : t = 0 ∨ t ^ 2 = 1 / 3) : G t = 0 := by
  unfold G
  rcases h with rfl | h
  · norm_num
  · have : 3 * t ^ 2 - 1 = 0 := by linarith
    rw [this]; ring

theorem G_neg_of_neg_gt {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0)
    (h : 1 / 3 < t ^ 2) : G t < 0 := by
  unfold G
  have h1 : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    nlinarith
  have h2 : 0 < 3 * t ^ 2 - 1 := by linarith
  have h3 : t * (t ^ 2 - 1) ^ 2 * (3 * t ^ 2 - 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht0 h1) h2
  linarith

theorem G_pos_of_neg_lt {t : ℝ} (ht1 : -1 < t) (ht0 : t < 0)
    (h : t ^ 2 < 1 / 3) : 0 < G t := by
  unfold G
  have h1 : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have h2 : 3 * t ^ 2 - 1 < 0 := by linarith
  have h3 : 0 < t * (t ^ 2 - 1) ^ 2 * (3 * t ^ 2 - 1) :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht0 h1) h2
  linarith

theorem G_neg_of_pos_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : t ^ 2 < 1 / 3) : G t < 0 := by
  unfold G
  have h1 : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  have h2 : 3 * t ^ 2 - 1 < 0 := by linarith
  have h3 : t * (t ^ 2 - 1) ^ 2 * (3 * t ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos ht0 h1) h2
  linarith

theorem G_pos_of_pos_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : 1 / 3 < t ^ 2) : 0 < G t := by
  unfold G
  have h1 : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    nlinarith
  have h2 : 0 < 3 * t ^ 2 - 1 := by linarith
  have h3 : 0 < t * (t ^ 2 - 1) ^ 2 * (3 * t ^ 2 - 1) :=
    mul_pos (mul_pos ht0 h1) h2
  linarith

theorem moment0 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^6/12 - 5*y^4/36 + 5*y^2/84)
      ((x - k / 3) ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((hasDerivAt_id x).pow 6).div_const (12)).sub ((((hasDerivAt_id x).pow 4).const_mul (5)).div_const (36))).add ((((hasDerivAt_id x).pow 2).const_mul (5)).div_const (84)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment1 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 1 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k*y^6/36 + 5*k*y^4/108 - 5*k*y^2/252 + y^7/14 - y^5/9 + 5*y^3/126)
      ((x - k / 3) ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((hasDerivAt_id x).pow 6).const_mul (-k)).div_const (36)).add ((((hasDerivAt_id x).pow 4).const_mul (5*k)).div_const (108))).sub ((((hasDerivAt_id x).pow 2).const_mul (5*k)).div_const (252))).add (((hasDerivAt_id x).pow 7).div_const (14))).sub (((hasDerivAt_id x).pow 5).div_const (9))).add ((((hasDerivAt_id x).pow 3).const_mul (5)).div_const (126)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment2 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 2 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^2*y^6/108 - 5*k^2*y^4/324 + 5*k^2*y^2/756 - k*y^7/21 + 2*k*y^5/27 - 5*k*y^3/189 + y^8/16 - 5*y^6/54 + 5*y^4/168)
      ((x - k / 3) ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 6).const_mul (k^2)).div_const (108)).sub ((((hasDerivAt_id x).pow 4).const_mul (5*k^2)).div_const (324))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k^2)).div_const (756))).sub ((((hasDerivAt_id x).pow 7).const_mul (k)).div_const (21))).add ((((hasDerivAt_id x).pow 5).const_mul (2*k)).div_const (27))).sub ((((hasDerivAt_id x).pow 3).const_mul (5*k)).div_const (189))).add (((hasDerivAt_id x).pow 8).div_const (16))).sub ((((hasDerivAt_id x).pow 6).const_mul (5)).div_const (54))).add ((((hasDerivAt_id x).pow 4).const_mul (5)).div_const (168)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment3 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 3 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k^3*y^6/324 + 5*k^3*y^4/972 - 5*k^3*y^2/2268 + k^2*y^7/42 - k^2*y^5/27 + 5*k^2*y^3/378 - k*y^8/16 + 5*k*y^6/54 - 5*k*y^4/168 + y^9/18 - 5*y^7/63 + y^5/42)
      ((x - k / 3) ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((hasDerivAt_id x).pow 6).const_mul (-k^3)).div_const (324)).add ((((hasDerivAt_id x).pow 4).const_mul (5*k^3)).div_const (972))).sub ((((hasDerivAt_id x).pow 2).const_mul (5*k^3)).div_const (2268))).add ((((hasDerivAt_id x).pow 7).const_mul (k^2)).div_const (42))).sub ((((hasDerivAt_id x).pow 5).const_mul (k^2)).div_const (27))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k^2)).div_const (378))).sub ((((hasDerivAt_id x).pow 8).const_mul (k)).div_const (16))).add ((((hasDerivAt_id x).pow 6).const_mul (5*k)).div_const (54))).sub ((((hasDerivAt_id x).pow 4).const_mul (5*k)).div_const (168))).add (((hasDerivAt_id x).pow 9).div_const (18))).sub ((((hasDerivAt_id x).pow 7).const_mul (5)).div_const (63))).add (((hasDerivAt_id x).pow 5).div_const (42)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment4 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 4 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^4*y^6/972 - 5*k^4*y^4/2916 + 5*k^4*y^2/6804 - 2*k^3*y^7/189 + 4*k^3*y^5/243 - 10*k^3*y^3/1701 + k^2*y^8/24 - 5*k^2*y^6/81 + 5*k^2*y^4/252 - 2*k*y^9/27 + 20*k*y^7/189 - 2*k*y^5/63 + y^10/20 - 5*y^8/72 + 5*y^6/252)
      ((x - k / 3) ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((((hasDerivAt_id x).pow 6).const_mul (k^4)).div_const (972)).sub ((((hasDerivAt_id x).pow 4).const_mul (5*k^4)).div_const (2916))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k^4)).div_const (6804))).sub ((((hasDerivAt_id x).pow 7).const_mul (2*k^3)).div_const (189))).add ((((hasDerivAt_id x).pow 5).const_mul (4*k^3)).div_const (243))).sub ((((hasDerivAt_id x).pow 3).const_mul (10*k^3)).div_const (1701))).add ((((hasDerivAt_id x).pow 8).const_mul (k^2)).div_const (24))).sub ((((hasDerivAt_id x).pow 6).const_mul (5*k^2)).div_const (81))).add ((((hasDerivAt_id x).pow 4).const_mul (5*k^2)).div_const (252))).sub ((((hasDerivAt_id x).pow 9).const_mul (2*k)).div_const (27))).add ((((hasDerivAt_id x).pow 7).const_mul (20*k)).div_const (189))).sub ((((hasDerivAt_id x).pow 5).const_mul (2*k)).div_const (63))).add (((hasDerivAt_id x).pow 10).div_const (20))).sub ((((hasDerivAt_id x).pow 8).const_mul (5)).div_const (72))).add ((((hasDerivAt_id x).pow 6).const_mul (5)).div_const (252)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment5 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 5 * (basis u / 2) = 64 / 43659 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k^5*y^6/2916 + 5*k^5*y^4/8748 - 5*k^5*y^2/20412 + 5*k^4*y^7/1134 - 5*k^4*y^5/729 + 25*k^4*y^3/10206 - 5*k^3*y^8/216 + 25*k^3*y^6/729 - 25*k^3*y^4/2268 + 5*k^2*y^9/81 - 50*k^2*y^7/567 + 5*k^2*y^5/189 - k*y^10/12 + 25*k*y^8/216 - 25*k*y^6/756 + y^11/22 - 5*y^9/81 + 5*y^7/294)
      ((x - k / 3) ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((((hasDerivAt_id x).pow 6).const_mul (-k^5)).div_const (2916)).add ((((hasDerivAt_id x).pow 4).const_mul (5*k^5)).div_const (8748))).sub ((((hasDerivAt_id x).pow 2).const_mul (5*k^5)).div_const (20412))).add ((((hasDerivAt_id x).pow 7).const_mul (5*k^4)).div_const (1134))).sub ((((hasDerivAt_id x).pow 5).const_mul (5*k^4)).div_const (729))).add ((((hasDerivAt_id x).pow 3).const_mul (25*k^4)).div_const (10206))).sub ((((hasDerivAt_id x).pow 8).const_mul (5*k^3)).div_const (216))).add ((((hasDerivAt_id x).pow 6).const_mul (25*k^3)).div_const (729))).sub ((((hasDerivAt_id x).pow 4).const_mul (25*k^3)).div_const (2268))).add ((((hasDerivAt_id x).pow 9).const_mul (5*k^2)).div_const (81))).sub ((((hasDerivAt_id x).pow 7).const_mul (50*k^2)).div_const (567))).add ((((hasDerivAt_id x).pow 5).const_mul (5*k^2)).div_const (189))).sub ((((hasDerivAt_id x).pow 10).const_mul (k)).div_const (12))).add ((((hasDerivAt_id x).pow 8).const_mul (25*k)).div_const (216))).sub ((((hasDerivAt_id x).pow 6).const_mul (25*k)).div_const (756))).add (((hasDerivAt_id x).pow 11).div_const (22))).sub ((((hasDerivAt_id x).pow 9).const_mul (5)).div_const (81))).add ((((hasDerivAt_id x).pow 7).const_mul (5)).div_const (294)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment6 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 6 * (basis u / 2) = -128 * k / 43659 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^6*y^6/8748 - 5*k^6*y^4/26244 + 5*k^6*y^2/61236 - k^5*y^7/567 + 2*k^5*y^5/729 - 5*k^5*y^3/5103 + 5*k^4*y^8/432 - 25*k^4*y^6/1458 + 25*k^4*y^4/4536 - 10*k^3*y^9/243 + 100*k^3*y^7/1701 - 10*k^3*y^5/567 + k^2*y^10/12 - 25*k^2*y^8/216 + 25*k^2*y^6/756 - k*y^11/11 + 10*k*y^9/81 - 5*k*y^7/147 + y^12/24 - y^10/18 + 5*y^8/336)
      ((x - k / 3) ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((((((((((hasDerivAt_id x).pow 6).const_mul (k^6)).div_const (8748)).sub ((((hasDerivAt_id x).pow 4).const_mul (5*k^6)).div_const (26244))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k^6)).div_const (61236))).sub ((((hasDerivAt_id x).pow 7).const_mul (k^5)).div_const (567))).add ((((hasDerivAt_id x).pow 5).const_mul (2*k^5)).div_const (729))).sub ((((hasDerivAt_id x).pow 3).const_mul (5*k^5)).div_const (5103))).add ((((hasDerivAt_id x).pow 8).const_mul (5*k^4)).div_const (432))).sub ((((hasDerivAt_id x).pow 6).const_mul (25*k^4)).div_const (1458))).add ((((hasDerivAt_id x).pow 4).const_mul (25*k^4)).div_const (4536))).sub ((((hasDerivAt_id x).pow 9).const_mul (10*k^3)).div_const (243))).add ((((hasDerivAt_id x).pow 7).const_mul (100*k^3)).div_const (1701))).sub ((((hasDerivAt_id x).pow 5).const_mul (10*k^3)).div_const (567))).add ((((hasDerivAt_id x).pow 10).const_mul (k^2)).div_const (12))).sub ((((hasDerivAt_id x).pow 8).const_mul (25*k^2)).div_const (216))).add ((((hasDerivAt_id x).pow 6).const_mul (25*k^2)).div_const (756))).sub ((((hasDerivAt_id x).pow 11).const_mul (k)).div_const (11))).add ((((hasDerivAt_id x).pow 9).const_mul (10*k)).div_const (81))).sub ((((hasDerivAt_id x).pow 7).const_mul (5*k)).div_const (147))).add (((hasDerivAt_id x).pow 12).div_const (24))).sub (((hasDerivAt_id x).pow 10).div_const (18))).add ((((hasDerivAt_id x).pow 8).const_mul (5)).div_const (336)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem basis_one : basis 1 = 8 / 63 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -8 / 63 := by unfold basis; norm_num

theorem basis_abs_le {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    |basis u| ≤ 8 / 63 := by
  obtain ⟨hu1, hu2⟩ := hu
  rw [abs_le]
  constructor
  · -- -8/63 ≤ basis u
    have hq : 0 ≤ 63 * u ^ 4 - 63 * u ^ 3 - 7 * u ^ 2 + 7 * u + 8 := by
      have h1 := sq_nonneg (u ^ 2 - u / 2 - 3 / 14)
      have h2 := sq_nonneg (u - 13 / 17)
      nlinarith
    have hid : basis u + 8 / 63
        = (u + 1) * (63 * u ^ 4 - 63 * u ^ 3 - 7 * u ^ 2 + 7 * u + 8) / 63 := by
      unfold basis; ring
    have : 0 ≤ basis u + 8 / 63 := by
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith) hq) (by norm_num)
    linarith
  · have hq : 0 ≤ 63 * u ^ 4 + 63 * u ^ 3 - 7 * u ^ 2 - 7 * u + 8 := by
      have h1 := sq_nonneg (u ^ 2 + u / 2 - 3 / 14)
      have h2 := sq_nonneg (u + 13 / 17)
      nlinarith
    have hid : 8 / 63 - basis u
        = (1 - u) * (63 * u ^ 4 + 63 * u ^ 3 - 7 * u ^ 2 - 7 * u + 8) / 63 := by
      unfold basis; ring
    have : 0 ≤ 8 / 63 - basis u := by
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith) hq) (by norm_num)
    linarith

theorem z_only_positivity_iff (z : ℝ) :
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ density 0 0 0 0 z u)
      ↔ |z| ≤ 63 / 8 := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    unfold density basis at h1 h2
    norm_num at h1 h2
    rw [abs_le]
    constructor <;> linarith
  · intro hz u hu
    have hb := basis_abs_le hu
    unfold density
    have hprod : |z * basis u| ≤ 1 := by
      calc |z * basis u| = |z| * |basis u| := abs_mul z (basis u)
        _ ≤ (63 / 8) * (8 / 63) := by
            apply mul_le_mul hz hb (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have := neg_abs_le (z * basis u)
    simp only [zero_mul, zero_add] at *
    linarith [abs_le.mp hprod |>.1]

end

end QuinticLegendreCap

#print axioms QuinticLegendreCap.integral_basis_half
#print axioms QuinticLegendreCap.integral_F
#print axioms QuinticLegendreCap.moment5
#print axioms QuinticLegendreCap.moment6
#print axioms QuinticLegendreCap.basis_abs_le
#print axioms QuinticLegendreCap.z_only_positivity_iff
