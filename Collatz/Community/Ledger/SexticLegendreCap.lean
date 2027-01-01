import Mathlib

/-!
Sextic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace SexticLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ := u ^ 6 - 15 * u ^ 4 / 11 + 5 * u ^ 2 / 11 - 5 / 231

def F (t : ℝ) : ℝ := t ^ 7 / 14 - 3 * t ^ 5 / 22 + 5 * t ^ 3 / 66 - 5 * t / 462

def R (t : ℝ) : ℝ := (t ^ 2 - 1) ^ 2 * (t ^ 4 / 112 - 3 * t ^ 2 / 616 + 1 / 3696)

def r1 : ℝ := 3 / 11 - 4 * Real.sqrt 3 / 33

def r2 : ℝ := 3 / 11 + 4 * Real.sqrt 3 / 33

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := ((((((hasDerivAt_id x).pow 7).div_const (14)).sub
    ((((hasDerivAt_id x).pow 5).const_mul (3)).div_const (22))).add
    ((((hasDerivAt_id x).pow 3).const_mul (5)).div_const (66))).sub
    ((((hasDerivAt_id x).pow 1).const_mul (5)).div_const (462)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp
    ring

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1)..t, basis u / 2 = F t := by
  rw [integral_eq_of_deriv hasDerivAt_F (by unfold basis; fun_prop)]
  unfold F; norm_num

theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num

theorem R_zero : R 0 = 1 / 3696 := by unfold R; norm_num

theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  have h : HasDerivAt (fun t : ℝ =>
      t ^ 8 / 112 - t ^ 6 / 44 + 5 * t ^ 4 / 264 - 5 * t ^ 2 / 924
        + 1 / 3696) (F x) x := by
    unfold F
    have hterm := (((((((hasDerivAt_id x).pow 8).div_const (112)).sub
      (((hasDerivAt_id x).pow 6).div_const (44))).add
      ((((hasDerivAt_id x).pow 4).const_mul (5)).div_const (264))).sub
      ((((hasDerivAt_id x).pow 2).const_mul (5)).div_const (924))).add
      (hasDerivAt_const x (1 / 3696)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · simp
      ring
  have heq : R = fun t : ℝ =>
      t ^ 8 / 112 - t ^ 6 / 44 + 5 * t ^ 4 / 264 - 5 * t ^ 2 / 924
        + 1 / 3696 := by
    ext t
    unfold R
    ring
  rw [heq]
  exact h

theorem integral_F (t : ℝ) : ∫ u in (-1)..t, F u = R t := by
  rw [integral_eq_of_deriv hasDerivAt_R (by unfold F; fun_prop)]
  unfold R; norm_num

theorem sqrt_three_bounds : 17320 / 10000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem r1_bounds : 627 / 10000 < r1 ∧ r1 < 628 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt_three_bounds
  unfold r1
  constructor <;> linarith

theorem r2_bounds : 4826 / 10000 < r2 ∧ r2 < 4827 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt_three_bounds
  unfold r2
  constructor <;> linarith

theorem r1_pos : 0 < r1 := by
  have := r1_bounds.1
  linarith

theorem r1_lt_r2 : r1 < r2 := by
  have h1 := r1_bounds.2
  have h2 := r2_bounds.1
  linarith

theorem r2_lt_one : r2 < 1 := by
  have := r2_bounds.2
  linarith

theorem quad_factor (y : ℝ) :
    y ^ 2 / 112 - 3 * y / 616 + 1 / 3696 = (y - r1) * (y - r2) / 112 := by
  unfold r1 r2
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 7623) * h

theorem R_factor (t : ℝ) :
    R t = (t ^ 2 - 1) ^ 2 * ((t ^ 2 - r1) * (t ^ 2 - r2) / 112) := by
  unfold R
  rw [show t ^ 4 / 112 - 3 * t ^ 2 / 616 + 1 / 3696
      = (t ^ 2) ^ 2 / 112 - 3 * t ^ 2 / 616 + 1 / 3696 by ring, quad_factor]

theorem R_pos_of_sq_lt_r1 {t : ℝ} (h : t ^ 2 < r1) : 0 < R t := by
  rw [R_factor]
  have hsq : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have h1 : t ^ 2 = 1 := by linarith
    have h2 := r1_bounds.2
    linarith
  have hq : 0 < (t ^ 2 - r1) * (t ^ 2 - r2) / 112 := by
    have ha : t ^ 2 - r1 < 0 := by linarith
    have hb : t ^ 2 - r2 < 0 := by
      have := r1_lt_r2
      linarith
    exact div_pos (mul_pos_of_neg_of_neg ha hb) (by norm_num)
  exact mul_pos hsq hq

theorem R_neg_of_sq_between {t : ℝ} (h1 : r1 < t ^ 2) (h2 : t ^ 2 < r2) :
    R t < 0 := by
  rw [R_factor]
  have hsq : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have h3 : t ^ 2 = 1 := by linarith
    have h4 := r2_lt_one
    linarith
  have hq : (t ^ 2 - r1) * (t ^ 2 - r2) / 112 < 0 := by
    have ha : 0 < t ^ 2 - r1 := by linarith
    have hb : t ^ 2 - r2 < 0 := by linarith
    have := mul_neg_of_pos_of_neg ha hb
    linarith
  exact mul_neg_of_pos_of_neg hsq hq

theorem R_pos_of_sq_between_r2_one {t : ℝ} (h1 : r2 < t ^ 2) (h2 : t ^ 2 < 1) :
    0 < R t := by
  rw [R_factor]
  have hsq : 0 < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have h3 : t ^ 2 = 1 := by linarith
    linarith
  have hq : 0 < (t ^ 2 - r1) * (t ^ 2 - r2) / 112 := by
    have ha : 0 < t ^ 2 - r1 := by
      have := r1_lt_r2
      linarith
    have hb : 0 < t ^ 2 - r2 := by linarith
    exact div_pos (mul_pos ha hb) (by norm_num)
  exact mul_pos hsq hq

theorem R_pos_of_abs_lt_sqrt_r1 {t : ℝ} (h : |t| < Real.sqrt r1) : 0 < R t := by
  apply R_pos_of_sq_lt_r1
  have h1 : |t| ^ 2 < Real.sqrt r1 ^ 2 :=
    sq_lt_sq' (by
      have := abs_nonneg t
      have := Real.sqrt_nonneg r1
      linarith) h
  rw [sq_abs, Real.sq_sqrt r1_pos.le] at h1
  exact h1

theorem R_neg_of_abs_between {t : ℝ}
    (h1 : Real.sqrt r1 < |t|) (h2 : |t| < Real.sqrt r2) : R t < 0 := by
  apply R_neg_of_sq_between
  · have hr2 : 0 < r2 := by
      have := r2_bounds.1
      linarith
    have hsq : Real.sqrt r1 ^ 2 < |t| ^ 2 :=
      sq_lt_sq' (by
        have := abs_nonneg t
        have := Real.sqrt_nonneg r1
        linarith) h1
    rw [sq_abs, Real.sq_sqrt r1_pos.le] at hsq
    exact hsq
  · have hr2 : 0 < r2 := by
      have := r2_bounds.1
      linarith
    have hsq : |t| ^ 2 < Real.sqrt r2 ^ 2 :=
      sq_lt_sq' (by
        have := abs_nonneg t
        have := Real.sqrt_nonneg r2
        linarith) h2
    rw [sq_abs, Real.sq_sqrt hr2.le] at hsq
    exact hsq

theorem R_pos_of_abs_between_sqrt_r2_one {t : ℝ}
    (h1 : Real.sqrt r2 < |t|) (h2 : |t| < 1) : 0 < R t := by
  apply R_pos_of_sq_between_r2_one
  · have hr2 : 0 < r2 := by
      have := r2_bounds.1
      linarith
    have hsq : Real.sqrt r2 ^ 2 < |t| ^ 2 :=
      sq_lt_sq' (by
        have := abs_nonneg t
        have := Real.sqrt_nonneg r2
        linarith) h1
    rw [sq_abs, Real.sq_sqrt hr2.le] at hsq
    exact hsq
  · nlinarith [abs_nonneg t, sq_abs t]

theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 16 / 231 := by
  unfold basis
  have hy : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hy0 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith [mul_nonneg (sub_nonneg.mpr hy)
    (show (0:ℝ) ≤ 11 * (u ^ 2) ^ 2 - 4 * u ^ 2 + 1 by
      nlinarith [sq_nonneg (u ^ 2 - 2 / 11)])]

theorem basis_gt {u : ℝ} (hu : |u| ≤ 1) : -288 / 10000 < basis u := by
  unfold basis
  have hy : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hy0 : 0 ≤ u ^ 2 := sq_nonneg u
  set y := u ^ 2 with hydef
  nlinarith [mul_nonneg (sq_nonneg (y - 689 / 1000))
      (show (0:ℝ) ≤ y + 79 / 5500 by linarith),
    sq_nonneg (y - 689 / 1000 + 4207 / 11000000 / (2 * (79 / 5500))),
    sq_nonneg (y - 689 / 1000)]

theorem basis_bounds {u : ℝ} (hu : |u| ≤ 1) :
    -288 / 10000 < basis u ∧ basis u ≤ 16 / 231 :=
  ⟨basis_gt hu, basis_le hu⟩

theorem basis_one : basis 1 = 16 / 231 := by unfold basis; norm_num

theorem basis_neg_one : basis (-1) = 16 / 231 := by unfold basis; norm_num

theorem moment0 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => y^7/14 - 3*y^5/22 + 5*y^3/66 - 5*y/462)
      ((x - k / 3) ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((hasDerivAt_id x).pow 7).div_const (14)).add ((((hasDerivAt_id x).pow 5).const_mul (-3)).div_const (22))).add ((((hasDerivAt_id x).pow 3).const_mul (5)).div_const (66))).add ((((hasDerivAt_id x).pow 1).const_mul (-5)).div_const (462)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment1 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 1 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k*y^7/42 + k*y^5/22 - 5*k*y^3/198 + 5*k*y/1386 + y^8/16 - 5*y^6/44 + 5*y^4/88 - 5*y^2/924)
      ((x - k / 3) ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 7).const_mul (-k)).div_const (42)).add ((((hasDerivAt_id x).pow 5).const_mul (k)).div_const (22))).add ((((hasDerivAt_id x).pow 3).const_mul (-5*k)).div_const (198))).add ((((hasDerivAt_id x).pow 1).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 8).div_const (16))).add ((((hasDerivAt_id x).pow 6).const_mul (-5)).div_const (44))).add ((((hasDerivAt_id x).pow 4).const_mul (5)).div_const (88))).add ((((hasDerivAt_id x).pow 2).const_mul (-5)).div_const (924)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment2 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 2 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^2*y^7/126 - k^2*y^5/66 + 5*k^2*y^3/594 - 5*k^2*y/4158 - k*y^8/24 + 5*k*y^6/66 - 5*k*y^4/132 + 5*k*y^2/1386 + y^9/18 - 15*y^7/154 + y^5/22 - 5*y^3/1386)
      ((x - k / 3) ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((hasDerivAt_id x).pow 7).const_mul (k^2)).div_const (126)).add ((((hasDerivAt_id x).pow 5).const_mul (-k^2)).div_const (66))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k^2)).div_const (594))).add ((((hasDerivAt_id x).pow 1).const_mul (-5*k^2)).div_const (4158))).add ((((hasDerivAt_id x).pow 8).const_mul (-k)).div_const (24))).add ((((hasDerivAt_id x).pow 6).const_mul (5*k)).div_const (66))).add ((((hasDerivAt_id x).pow 4).const_mul (-5*k)).div_const (132))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 9).div_const (18))).add ((((hasDerivAt_id x).pow 7).const_mul (-15)).div_const (154))).add (((hasDerivAt_id x).pow 5).div_const (22))).add ((((hasDerivAt_id x).pow 3).const_mul (-5)).div_const (1386)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment3 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 3 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k^3*y^7/378 + k^3*y^5/198 - 5*k^3*y^3/1782 + 5*k^3*y/12474 + k^2*y^8/48 - 5*k^2*y^6/132 + 5*k^2*y^4/264 - 5*k^2*y^2/2772 - k*y^9/18 + 15*k*y^7/154 - k*y^5/22 + 5*k*y^3/1386 + y^10/20 - 15*y^8/176 + 5*y^6/132 - 5*y^4/1848)
      ((x - k / 3) ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 7).const_mul (-k^3)).div_const (378)).add ((((hasDerivAt_id x).pow 5).const_mul (k^3)).div_const (198))).add ((((hasDerivAt_id x).pow 3).const_mul (-5*k^3)).div_const (1782))).add ((((hasDerivAt_id x).pow 1).const_mul (5*k^3)).div_const (12474))).add ((((hasDerivAt_id x).pow 8).const_mul (k^2)).div_const (48))).add ((((hasDerivAt_id x).pow 6).const_mul (-5*k^2)).div_const (132))).add ((((hasDerivAt_id x).pow 4).const_mul (5*k^2)).div_const (264))).add ((((hasDerivAt_id x).pow 2).const_mul (-5*k^2)).div_const (2772))).add ((((hasDerivAt_id x).pow 9).const_mul (-k)).div_const (18))).add ((((hasDerivAt_id x).pow 7).const_mul (15*k)).div_const (154))).add ((((hasDerivAt_id x).pow 5).const_mul (-k)).div_const (22))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 10).div_const (20))).add ((((hasDerivAt_id x).pow 8).const_mul (-15)).div_const (176))).add ((((hasDerivAt_id x).pow 6).const_mul (5)).div_const (132))).add ((((hasDerivAt_id x).pow 4).const_mul (-5)).div_const (1848)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment4 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 4 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^4*y^7/1134 - k^4*y^5/594 + 5*k^4*y^3/5346 - 5*k^4*y/37422 - k^3*y^8/108 + 5*k^3*y^6/297 - 5*k^3*y^4/594 + 5*k^3*y^2/6237 + k^2*y^9/27 - 5*k^2*y^7/77 + k^2*y^5/33 - 5*k^2*y^3/2079 - k*y^10/15 + 5*k*y^8/44 - 5*k*y^6/99 + 5*k*y^4/1386 + y^11/22 - 5*y^9/66 + 5*y^7/154 - y^5/462)
      ((x - k / 3) ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((((((hasDerivAt_id x).pow 7).const_mul (k^4)).div_const (1134)).add ((((hasDerivAt_id x).pow 5).const_mul (-k^4)).div_const (594))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k^4)).div_const (5346))).add ((((hasDerivAt_id x).pow 1).const_mul (-5*k^4)).div_const (37422))).add ((((hasDerivAt_id x).pow 8).const_mul (-k^3)).div_const (108))).add ((((hasDerivAt_id x).pow 6).const_mul (5*k^3)).div_const (297))).add ((((hasDerivAt_id x).pow 4).const_mul (-5*k^3)).div_const (594))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k^3)).div_const (6237))).add ((((hasDerivAt_id x).pow 9).const_mul (k^2)).div_const (27))).add ((((hasDerivAt_id x).pow 7).const_mul (-5*k^2)).div_const (77))).add ((((hasDerivAt_id x).pow 5).const_mul (k^2)).div_const (33))).add ((((hasDerivAt_id x).pow 3).const_mul (-5*k^2)).div_const (2079))).add ((((hasDerivAt_id x).pow 10).const_mul (-k)).div_const (15))).add ((((hasDerivAt_id x).pow 8).const_mul (5*k)).div_const (44))).add ((((hasDerivAt_id x).pow 6).const_mul (-5*k)).div_const (99))).add ((((hasDerivAt_id x).pow 4).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 11).div_const (22))).add ((((hasDerivAt_id x).pow 9).const_mul (-5)).div_const (66))).add ((((hasDerivAt_id x).pow 7).const_mul (5)).div_const (154))).add ((((hasDerivAt_id x).pow 5).const_mul (-1)).div_const (462)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

theorem moment5 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 5 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k^5*y^7/3402 + k^5*y^5/1782 - 5*k^5*y^3/16038 + 5*k^5*y/112266 + 5*k^4*y^8/1296 - 25*k^4*y^6/3564 + 25*k^4*y^4/7128 - 25*k^4*y^2/74844 - 5*k^3*y^9/243 + 25*k^3*y^7/693 - 5*k^3*y^5/297 + 25*k^3*y^3/18711 + k^2*y^10/18 - 25*k^2*y^8/264 + 25*k^2*y^6/594 - 25*k^2*y^4/8316 - 5*k*y^11/66 + 25*k*y^9/198 - 25*k*y^7/462 + 5*k*y^5/1386 + y^12/24 - 3*y^10/44 + 5*y^8/176 - 5*y^6/2772)
      ((x - k / 3) ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((((((((((hasDerivAt_id x).pow 7).const_mul (-k^5)).div_const (3402)).add ((((hasDerivAt_id x).pow 5).const_mul (k^5)).div_const (1782))).add ((((hasDerivAt_id x).pow 3).const_mul (-5*k^5)).div_const (16038))).add ((((hasDerivAt_id x).pow 1).const_mul (5*k^5)).div_const (112266))).add ((((hasDerivAt_id x).pow 8).const_mul (5*k^4)).div_const (1296))).add ((((hasDerivAt_id x).pow 6).const_mul (-25*k^4)).div_const (3564))).add ((((hasDerivAt_id x).pow 4).const_mul (25*k^4)).div_const (7128))).add ((((hasDerivAt_id x).pow 2).const_mul (-25*k^4)).div_const (74844))).add ((((hasDerivAt_id x).pow 9).const_mul (-5*k^3)).div_const (243))).add ((((hasDerivAt_id x).pow 7).const_mul (25*k^3)).div_const (693))).add ((((hasDerivAt_id x).pow 5).const_mul (-5*k^3)).div_const (297))).add ((((hasDerivAt_id x).pow 3).const_mul (25*k^3)).div_const (18711))).add ((((hasDerivAt_id x).pow 10).const_mul (k^2)).div_const (18))).add ((((hasDerivAt_id x).pow 8).const_mul (-25*k^2)).div_const (264))).add ((((hasDerivAt_id x).pow 6).const_mul (25*k^2)).div_const (594))).add ((((hasDerivAt_id x).pow 4).const_mul (-25*k^2)).div_const (8316))).add ((((hasDerivAt_id x).pow 11).const_mul (-5*k)).div_const (66))).add ((((hasDerivAt_id x).pow 9).const_mul (25*k)).div_const (198))).add ((((hasDerivAt_id x).pow 7).const_mul (-25*k)).div_const (462))).add ((((hasDerivAt_id x).pow 5).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 12).div_const (24))).add ((((hasDerivAt_id x).pow 10).const_mul (-3)).div_const (44))).add ((((hasDerivAt_id x).pow 8).const_mul (5)).div_const (176))).add ((((hasDerivAt_id x).pow 6).const_mul (-5)).div_const (2772)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

set_option maxHeartbeats 1600000 in
theorem moment6 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 6 * (basis u / 2) = 256/693693 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => k^6*y^7/10206 - k^6*y^5/5346 + 5*k^6*y^3/48114 - 5*k^6*y/336798 - k^5*y^8/648 + 5*k^5*y^6/1782 - 5*k^5*y^4/3564 + 5*k^5*y^2/37422 + 5*k^4*y^9/486 - 25*k^4*y^7/1386 + 5*k^4*y^5/594 - 25*k^4*y^3/37422 - k^3*y^10/27 + 25*k^3*y^8/396 - 25*k^3*y^6/891 + 25*k^3*y^4/12474 + 5*k^2*y^11/66 - 25*k^2*y^9/198 + 25*k^2*y^7/462 - 5*k^2*y^5/1386 - k*y^12/12 + 3*k*y^10/22 - 5*k*y^8/88 + 5*k*y^6/1386 + y^13/26 - 15*y^11/242 + 5*y^9/198 - 5*y^7/3234)
      ((x - k / 3) ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((((((((((((((hasDerivAt_id x).pow 7).const_mul (k^6)).div_const (10206)).add ((((hasDerivAt_id x).pow 5).const_mul (-k^6)).div_const (5346))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k^6)).div_const (48114))).add ((((hasDerivAt_id x).pow 1).const_mul (-5*k^6)).div_const (336798))).add ((((hasDerivAt_id x).pow 8).const_mul (-k^5)).div_const (648))).add ((((hasDerivAt_id x).pow 6).const_mul (5*k^5)).div_const (1782))).add ((((hasDerivAt_id x).pow 4).const_mul (-5*k^5)).div_const (3564))).add ((((hasDerivAt_id x).pow 2).const_mul (5*k^5)).div_const (37422))).add ((((hasDerivAt_id x).pow 9).const_mul (5*k^4)).div_const (486))).add ((((hasDerivAt_id x).pow 7).const_mul (-25*k^4)).div_const (1386))).add ((((hasDerivAt_id x).pow 5).const_mul (5*k^4)).div_const (594))).add ((((hasDerivAt_id x).pow 3).const_mul (-25*k^4)).div_const (37422))).add ((((hasDerivAt_id x).pow 10).const_mul (-k^3)).div_const (27))).add ((((hasDerivAt_id x).pow 8).const_mul (25*k^3)).div_const (396))).add ((((hasDerivAt_id x).pow 6).const_mul (-25*k^3)).div_const (891))).add ((((hasDerivAt_id x).pow 4).const_mul (25*k^3)).div_const (12474))).add ((((hasDerivAt_id x).pow 11).const_mul (5*k^2)).div_const (66))).add ((((hasDerivAt_id x).pow 9).const_mul (-25*k^2)).div_const (198))).add ((((hasDerivAt_id x).pow 7).const_mul (25*k^2)).div_const (462))).add ((((hasDerivAt_id x).pow 5).const_mul (-5*k^2)).div_const (1386))).add ((((hasDerivAt_id x).pow 12).const_mul (-k)).div_const (12))).add ((((hasDerivAt_id x).pow 10).const_mul (3*k)).div_const (22))).add ((((hasDerivAt_id x).pow 8).const_mul (-5*k)).div_const (88))).add ((((hasDerivAt_id x).pow 6).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 13).div_const (26))).add ((((hasDerivAt_id x).pow 11).const_mul (-15)).div_const (242))).add ((((hasDerivAt_id x).pow 9).const_mul (5)).div_const (198))).add ((((hasDerivAt_id x).pow 7).const_mul (-5)).div_const (3234)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

set_option maxHeartbeats 1600000 in
theorem moment7 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 7 * (basis u / 2) = -256*k/297297 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => -k^7*y^7/30618 + k^7*y^5/16038 - 5*k^7*y^3/144342 + 5*k^7*y/1010394 + 7*k^6*y^8/11664 - 35*k^6*y^6/32076 + 35*k^6*y^4/64152 - 5*k^6*y^2/96228 - 7*k^5*y^9/1458 + 5*k^5*y^7/594 - 7*k^5*y^5/1782 + 5*k^5*y^3/16038 + 7*k^4*y^10/324 - 175*k^4*y^8/4752 + 175*k^4*y^6/10692 - 25*k^4*y^4/21384 - 35*k^3*y^11/594 + 175*k^3*y^9/1782 - 25*k^3*y^7/594 + 5*k^3*y^5/1782 + 7*k^2*y^12/72 - 7*k^2*y^10/44 + 35*k^2*y^8/528 - 5*k^2*y^6/1188 - 7*k*y^13/78 + 35*k*y^11/242 - 35*k*y^9/594 + 5*k*y^7/1386 + y^14/28 - 5*y^12/88 + y^10/44 - 5*y^8/3696)
      ((x - k / 3) ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((((((((((((((((((hasDerivAt_id x).pow 7).const_mul (-k^7)).div_const (30618)).add ((((hasDerivAt_id x).pow 5).const_mul (k^7)).div_const (16038))).add ((((hasDerivAt_id x).pow 3).const_mul (-5*k^7)).div_const (144342))).add ((((hasDerivAt_id x).pow 1).const_mul (5*k^7)).div_const (1010394))).add ((((hasDerivAt_id x).pow 8).const_mul (7*k^6)).div_const (11664))).add ((((hasDerivAt_id x).pow 6).const_mul (-35*k^6)).div_const (32076))).add ((((hasDerivAt_id x).pow 4).const_mul (35*k^6)).div_const (64152))).add ((((hasDerivAt_id x).pow 2).const_mul (-5*k^6)).div_const (96228))).add ((((hasDerivAt_id x).pow 9).const_mul (-7*k^5)).div_const (1458))).add ((((hasDerivAt_id x).pow 7).const_mul (5*k^5)).div_const (594))).add ((((hasDerivAt_id x).pow 5).const_mul (-7*k^5)).div_const (1782))).add ((((hasDerivAt_id x).pow 3).const_mul (5*k^5)).div_const (16038))).add ((((hasDerivAt_id x).pow 10).const_mul (7*k^4)).div_const (324))).add ((((hasDerivAt_id x).pow 8).const_mul (-175*k^4)).div_const (4752))).add ((((hasDerivAt_id x).pow 6).const_mul (175*k^4)).div_const (10692))).add ((((hasDerivAt_id x).pow 4).const_mul (-25*k^4)).div_const (21384))).add ((((hasDerivAt_id x).pow 11).const_mul (-35*k^3)).div_const (594))).add ((((hasDerivAt_id x).pow 9).const_mul (175*k^3)).div_const (1782))).add ((((hasDerivAt_id x).pow 7).const_mul (-25*k^3)).div_const (594))).add ((((hasDerivAt_id x).pow 5).const_mul (5*k^3)).div_const (1782))).add ((((hasDerivAt_id x).pow 12).const_mul (7*k^2)).div_const (72))).add ((((hasDerivAt_id x).pow 10).const_mul (-7*k^2)).div_const (44))).add ((((hasDerivAt_id x).pow 8).const_mul (35*k^2)).div_const (528))).add ((((hasDerivAt_id x).pow 6).const_mul (-5*k^2)).div_const (1188))).add ((((hasDerivAt_id x).pow 13).const_mul (-7*k)).div_const (78))).add ((((hasDerivAt_id x).pow 11).const_mul (35*k)).div_const (242))).add ((((hasDerivAt_id x).pow 9).const_mul (-35*k)).div_const (594))).add ((((hasDerivAt_id x).pow 7).const_mul (5*k)).div_const (1386))).add (((hasDerivAt_id x).pow 14).div_const (28))).add ((((hasDerivAt_id x).pow 12).const_mul (-5)).div_const (88))).add (((hasDerivAt_id x).pow 10).div_const (44))).add ((((hasDerivAt_id x).pow 8).const_mul (-5)).div_const (3696)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring

end

end SexticLegendreCap

#print axioms SexticLegendreCap.R_pos_of_abs_lt_sqrt_r1
#print axioms SexticLegendreCap.R_neg_of_abs_between
#print axioms SexticLegendreCap.R_pos_of_abs_between_sqrt_r2_one
#print axioms SexticLegendreCap.basis_bounds
#print axioms SexticLegendreCap.moment6
#print axioms SexticLegendreCap.moment7
