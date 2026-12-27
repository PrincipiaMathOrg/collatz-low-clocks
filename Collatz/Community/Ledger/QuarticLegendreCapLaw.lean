import Mathlib

/-!
# Quartic Legendre cap law (abstract core)

Basis `u^4 - 6u^2/7 + 3/35` on `[-1,1]`: exact antiderivatives,
corrected second-integral factorization
`(t^2-1)^2 (7t^2-1)/420` (the part statement's
`(t^2-1)^2 (t^2/60 - 1/420)` is exactly 6x too small; sign pattern
unchanged), sign pattern, moment neutrality for powers 2 and 3,
fourth-moment coefficient `64/11025`, and basis extrema.
Abstract polynomial facts only; no probability/Collatz claim.
-/

open intervalIntegral

namespace QuarticLegendreCapLaw

noncomputable def basis (u : ℝ) : ℝ := u ^ 4 - 6 * u ^ 2 / 7 + 3 / 35

noncomputable def F (t : ℝ) : ℝ := t ^ 5 / 10 - t ^ 3 / 7 + 3 * t / 70

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := F) (f := fun u => basis u / 2)
    (fun u => by unfold F basis; exact (((((hasDerivAt_id u).pow 5).div_const (10)).sub (((hasDerivAt_id u).pow 3).div_const (7))).add (((hasDerivAt_id u).const_mul (3)).div_const (70))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  simp [F]; norm_num

theorem integral_F (t : ℝ) :
    ∫ u in (-1 : ℝ)..t, F u = (t ^ 2 - 1) ^ 2 * (7 * t ^ 2 - 1) / 420 := by
  rw [ftc (G := fun s : ℝ => (s ^ 2 - 1) ^ 2 * (7 * s ^ 2 - 1) / 420)
    (f := F)
    (fun u => by unfold F; exact ((((((hasDerivAt_id u).pow 2).sub (hasDerivAt_const u (1))).pow 2).mul ((((hasDerivAt_id u).pow 2).const_mul (7)).sub (hasDerivAt_const u (1)))).div_const (420)).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold F; fun_prop)]
  norm_num

theorem integral_F_neg (t : ℝ) (h1 : t ^ 2 < 1 / 7) (h2 : |t| < 1) :
    ∫ u in (-1 : ℝ)..t, F u < 0 := by
  rw [integral_F]
  have hsq : (0 : ℝ) < (t ^ 2 - 1) ^ 2 :=
    sq_pos_of_ne_zero (ne_of_lt (by linarith : t ^ 2 - 1 < 0))
  have hneg : (t ^ 2 - 1) ^ 2 * (7 * t ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg hsq (by linarith)
  linarith

theorem integral_F_pos (t : ℝ) (h1 : 1 / 7 < t ^ 2) (h2 : t ^ 2 < 1) :
    0 < ∫ u in (-1 : ℝ)..t, F u := by
  rw [integral_F]
  have hsq : (0 : ℝ) < (t ^ 2 - 1) ^ 2 :=
    sq_pos_of_ne_zero (ne_of_lt (by linarith : t ^ 2 - 1 < 0))
  have hpos : 0 < (t ^ 2 - 1) ^ 2 * (7 * t ^ 2 - 1) :=
    mul_pos hsq (by linarith)
  linarith

theorem basis_bounds (u : ℝ) (hu : |u| ≤ 1) :
    -24 / 245 ≤ basis u ∧ basis u ≤ 8 / 35 := by
  have hs : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
  have hs0 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  constructor <;> unfold basis <;> nlinarith [sq_nonneg (u ^ 2 - 3 / 7),
    mul_nonneg hs0 (sub_nonneg.mpr hs : (0 : ℝ) ≤ 1 - u ^ 2)]

theorem moment2 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 2 * basis u / 2 = 0 := by
  rw [ftc (G := fun s : ℝ =>
      3 * c ^ 2 * s / 70 - c * s ^ 6 / 6 + 3 * c * s ^ 4 / 14
        - 3 * c * s ^ 2 / 70 + s ^ 7 / 14 + s ^ 5 * (c ^ 2 / 10 - 3 / 35)
        + s ^ 3 * (1 / 70 - c ^ 2 / 7))
    (f := fun u => (u - c) ^ 2 * basis u / 2)
    (fun u => by unfold basis; exact (((((((((hasDerivAt_id u).const_mul (3 * c ^ 2)).div_const (70)).sub ((((hasDerivAt_id u).pow 6).const_mul (c)).div_const (6))).add ((((hasDerivAt_id u).pow 4).const_mul (3 * c)).div_const (14))).sub ((((hasDerivAt_id u).pow 2).const_mul (3 * c)).div_const (70))).add (((hasDerivAt_id u).pow 7).div_const (14))).add (((hasDerivAt_id u).pow 5).mul (hasDerivAt_const u (c ^ 2 / 10 - 3 / 35)))).add (((hasDerivAt_id u).pow 3).mul (hasDerivAt_const u (1 / 70 - c ^ 2 / 7)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  ring

theorem moment3 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 3 * basis u / 2 = 0 := by
  rw [ftc (G := fun s : ℝ =>
      -3 * c ^ 3 * s / 70 + 9 * c ^ 2 * s ^ 2 / 140 - 3 * c * s ^ 7 / 14
        + s ^ 8 / 16 + s ^ 6 * (c ^ 2 / 4 - 1 / 14)
        + s ^ 5 * (-c ^ 3 / 10 + 9 * c / 35)
        + s ^ 4 * (3 / 280 - 9 * c ^ 2 / 28)
        + s ^ 3 * (c ^ 3 / 7 - 3 * c / 70))
    (f := fun u => (u - c) ^ 3 * basis u / 2)
    (fun u => by unfold basis; exact ((((((((((hasDerivAt_id u).const_mul (-3 * c ^ 3)).div_const (70)).add ((((hasDerivAt_id u).pow 2).const_mul (9 * c ^ 2)).div_const (140))).sub ((((hasDerivAt_id u).pow 7).const_mul (3 * c)).div_const (14))).add (((hasDerivAt_id u).pow 8).div_const (16))).add (((hasDerivAt_id u).pow 6).mul (hasDerivAt_const u (c ^ 2 / 4 - 1 / 14)))).add (((hasDerivAt_id u).pow 5).mul (hasDerivAt_const u (-c ^ 3 / 10 + 9 * c / 35)))).add (((hasDerivAt_id u).pow 4).mul (hasDerivAt_const u (3 / 280 - 9 * c ^ 2 / 28)))).add (((hasDerivAt_id u).pow 3).mul (hasDerivAt_const u (c ^ 3 / 7 - 3 * c / 70)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  ring

theorem moment4 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 4 * basis u / 2 = 64 / 11025 := by
  rw [ftc (G := fun s : ℝ =>
      3 * c ^ 4 * s / 70 - 3 * c ^ 3 * s ^ 2 / 35 - c * s ^ 8 / 4
        + s ^ 9 / 18 + s ^ 7 * (3 * c ^ 2 / 7 - 3 / 49)
        + s ^ 6 * (-c ^ 3 / 3 + 2 * c / 7)
        + s ^ 5 * (c ^ 4 / 10 - 18 * c ^ 2 / 35 + 3 / 350)
        + s ^ 4 * (3 * c ^ 3 / 7 - 3 * c / 70)
        + s ^ 3 * (-c ^ 4 / 7 + 3 * c ^ 2 / 35))
    (f := fun u => (u - c) ^ 4 * basis u / 2)
    (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).const_mul (3 * c ^ 4)).div_const (70)).sub ((((hasDerivAt_id u).pow 2).const_mul (3 * c ^ 3)).div_const (35))).sub ((((hasDerivAt_id u).pow 8).const_mul (c)).div_const (4))).add (((hasDerivAt_id u).pow 9).div_const (18))).add (((hasDerivAt_id u).pow 7).mul (hasDerivAt_const u (3 * c ^ 2 / 7 - 3 / 49)))).add (((hasDerivAt_id u).pow 6).mul (hasDerivAt_const u (-c ^ 3 / 3 + 2 * c / 7)))).add (((hasDerivAt_id u).pow 5).mul (hasDerivAt_const u (c ^ 4 / 10 - 18 * c ^ 2 / 35 + 3 / 350)))).add (((hasDerivAt_id u).pow 4).mul (hasDerivAt_const u (3 * c ^ 3 / 7 - 3 * c / 70)))).add (((hasDerivAt_id u).pow 3).mul (hasDerivAt_const u (-c ^ 4 / 7 + 3 * c ^ 2 / 35)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  ring

end QuarticLegendreCapLaw
