import Mathlib

/-!
# Tetradecic Legendre cap law (abstract core)

Basis `B14` (a positive scalar multiple of the degree-14 Legendre
polynomial) on `[-1,1]`: exact odd antiderivative `F` with
`F(1) = F(-1) = 0`, exact even second integral `R` with
`R(t) = (t^2-1)^2 * Q(t^2)` and `R(0) = 11/53488800`, moment
neutrality `∫ (u-c)^p * B14 u / 2 = 0` for `p ≤ 13` and every centre
`c`, and the fourteenth moment `4194304/729232910488125`.
Exact algebra only: no sign-region/root claim, no census
identification, no gamma/persistence claim.
-/

open intervalIntegral

namespace TetradecicLegendreCapLaw

noncomputable def basis (u : ℝ) : ℝ :=
  u ^ 14 - 91 * u ^ 12 / 27 + 1001 * u ^ 10 / 225 - 1001 * u ^ 8 / 345
    + 1001 * u ^ 6 / 1035 - 1001 * u ^ 4 / 6555 + 1001 * u ^ 2 / 111435
    - 143 / 1671525

noncomputable def F (t : ℝ) : ℝ := (1/30 : ℝ) * t^15 + (-7/54 : ℝ) * t^13 + (91/450 : ℝ) * t^11 + (-1001/6210 : ℝ) * t^9 + (143/2070 : ℝ) * t^7 + (-1001/65550 : ℝ) * t^5 + (1001/668610 : ℝ) * t^3 + (-143/3343050 : ℝ) * t^1

noncomputable def Rdef (t : ℝ) : ℝ := (1/480 : ℝ) * t^16 + (-1/108 : ℝ) * t^14 + (91/5400 : ℝ) * t^12 + (-1001/62100 : ℝ) * t^10 + (143/16560 : ℝ) * t^8 + (-1001/393300 : ℝ) * t^6 + (1001/2674440 : ℝ) * t^4 + (-143/6686100 : ℝ) * t^2 + (11/53488800 : ℝ)

noncomputable def Qdef (s : ℝ) : ℝ := (1/480 : ℝ) * s^6 + (-11/2160 : ℝ) * s^5 + (11/2400 : ℝ) * s^4 + (-77/41400 : ℝ) * s^3 + (11/33120 : ℝ) * s^2 + (-11/524400 : ℝ) * s^1 + (11/53488800 : ℝ)


theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_even (u : ℝ) : basis (-u) = basis u := by
  unfold basis; ring

theorem F_odd (t : ℝ) : F (-t) = -F t := by
  unfold F; ring

theorem F_one : F 1 = 0 := by unfold F; norm_num

theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num

theorem Rdef_even (t : ℝ) : Rdef (-t) = Rdef t := by
  unfold Rdef; ring

theorem Rdef_zero : Rdef 0 = 11 / 53488800 := by
  unfold Rdef; norm_num

theorem Rdef_factor (t : ℝ) : Rdef t = (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring


theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/30 : ℝ) * s^15 + (-7/54 : ℝ) * s^13 + (91/450 : ℝ) * s^11 + (-1001/6210 : ℝ) * s^9 + (143/2070 : ℝ) * s^7 + (-1001/65550 : ℝ) * s^5 + (1001/668610 : ℝ) * s^3 + (-143/3343050 : ℝ) * s^1)
    (f := fun u => basis u / 2)
    (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 15).const_mul (1/30 : ℝ)).add (((hasDerivAt_id u).pow 13).const_mul (-7/54 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (91/450 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-1001/6210 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (143/2070 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-1001/65550 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (1001/668610 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-143/3343050 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  unfold F; ring


theorem integral_F (t : ℝ) :
    ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/480 : ℝ) * s^16 + (-1/108 : ℝ) * s^14 + (91/5400 : ℝ) * s^12 + (-1001/62100 : ℝ) * s^10 + (143/16560 : ℝ) * s^8 + (-1001/393300 : ℝ) * s^6 + (1001/2674440 : ℝ) * s^4 + (-143/6686100 : ℝ) * s^2 + (11/53488800 : ℝ))
    (f := F)
    (fun u => by unfold F; exact ((((((((((((hasDerivAt_id u).pow 16).const_mul (1/480 : ℝ)).add (((hasDerivAt_id u).pow 14).const_mul (-1/108 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (91/5400 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-1001/62100 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (143/16560 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-1001/393300 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (1001/2674440 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-143/6686100 : ℝ))).add (hasDerivAt_const u (11/53488800 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring


theorem mono_moment_le (n : ℕ) (hn : n ≤ 13) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  interval_cases n
  · rw [ftc (G := fun s : ℝ => (1/30 : ℝ) * s^15 + (-7/54 : ℝ) * s^13 + (91/450 : ℝ) * s^11 + (-1001/6210 : ℝ) * s^9 + (143/2070 : ℝ) * s^7 + (-1001/65550 : ℝ) * s^5 + (1001/668610 : ℝ) * s^3 + (-143/3343050 : ℝ) * s^1)
      (f := fun u => u ^ 0 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 15).const_mul (1/30 : ℝ)).add (((hasDerivAt_id u).pow 13).const_mul (-7/54 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (91/450 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-1001/6210 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (143/2070 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-1001/65550 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (1001/668610 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-143/3343050 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/32 : ℝ) * s^16 + (-13/108 : ℝ) * s^14 + (1001/5400 : ℝ) * s^12 + (-1001/6900 : ℝ) * s^10 + (1001/16560 : ℝ) * s^8 + (-1001/78660 : ℝ) * s^6 + (1001/891480 : ℝ) * s^4 + (-143/6686100 : ℝ) * s^2)
      (f := fun u => u ^ 1 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 16).const_mul (1/32 : ℝ)).add (((hasDerivAt_id u).pow 14).const_mul (-13/108 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1001/5400 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-1001/6900 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1001/16560 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-1001/78660 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (1001/891480 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-143/6686100 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/34 : ℝ) * s^17 + (-91/810 : ℝ) * s^15 + (77/450 : ℝ) * s^13 + (-91/690 : ℝ) * s^11 + (1001/18630 : ℝ) * s^9 + (-143/13110 : ℝ) * s^7 + (1001/1114350 : ℝ) * s^5 + (-143/10029150 : ℝ) * s^3)
      (f := fun u => u ^ 2 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 17).const_mul (1/34 : ℝ)).add (((hasDerivAt_id u).pow 15).const_mul (-91/810 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (77/450 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-91/690 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (1001/18630 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-143/13110 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (1001/1114350 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-143/10029150 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/36 : ℝ) * s^18 + (-91/864 : ℝ) * s^16 + (143/900 : ℝ) * s^14 + (-1001/8280 : ℝ) * s^12 + (1001/20700 : ℝ) * s^10 + (-1001/104880 : ℝ) * s^8 + (1001/1337220 : ℝ) * s^6 + (-143/13372200 : ℝ) * s^4)
      (f := fun u => u ^ 3 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 18).const_mul (1/36 : ℝ)).add (((hasDerivAt_id u).pow 16).const_mul (-91/864 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (143/900 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-1001/8280 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (1001/20700 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-1001/104880 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (1001/1337220 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-143/13372200 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/38 : ℝ) * s^19 + (-91/918 : ℝ) * s^17 + (1001/6750 : ℝ) * s^15 + (-77/690 : ℝ) * s^13 + (91/2070 : ℝ) * s^11 + (-1001/117990 : ℝ) * s^9 + (143/222870 : ℝ) * s^7 + (-143/16715250 : ℝ) * s^5)
      (f := fun u => u ^ 4 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 19).const_mul (1/38 : ℝ)).add (((hasDerivAt_id u).pow 17).const_mul (-91/918 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (1001/6750 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-77/690 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (91/2070 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-1001/117990 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (143/222870 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-143/16715250 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/40 : ℝ) * s^20 + (-91/972 : ℝ) * s^18 + (1001/7200 : ℝ) * s^16 + (-143/1380 : ℝ) * s^14 + (1001/24840 : ℝ) * s^12 + (-1001/131100 : ℝ) * s^10 + (1001/1782960 : ℝ) * s^8 + (-143/20058300 : ℝ) * s^6)
      (f := fun u => u ^ 5 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 20).const_mul (1/40 : ℝ)).add (((hasDerivAt_id u).pow 18).const_mul (-91/972 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1001/7200 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-143/1380 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1001/24840 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-1001/131100 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1001/1782960 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-143/20058300 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/42 : ℝ) * s^21 + (-91/1026 : ℝ) * s^19 + (1001/7650 : ℝ) * s^17 + (-1001/10350 : ℝ) * s^15 + (77/2070 : ℝ) * s^13 + (-91/13110 : ℝ) * s^11 + (1001/2005830 : ℝ) * s^9 + (-143/23401350 : ℝ) * s^7)
      (f := fun u => u ^ 6 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 21).const_mul (1/42 : ℝ)).add (((hasDerivAt_id u).pow 19).const_mul (-91/1026 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (1001/7650 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-1001/10350 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (77/2070 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-91/13110 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (1001/2005830 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-143/23401350 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/44 : ℝ) * s^22 + (-91/1080 : ℝ) * s^20 + (1001/8100 : ℝ) * s^18 + (-1001/11040 : ℝ) * s^16 + (143/4140 : ℝ) * s^14 + (-1001/157320 : ℝ) * s^12 + (1001/2228700 : ℝ) * s^10 + (-143/26744400 : ℝ) * s^8)
      (f := fun u => u ^ 7 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 22).const_mul (1/44 : ℝ)).add (((hasDerivAt_id u).pow 20).const_mul (-91/1080 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (1001/8100 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1001/11040 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (143/4140 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-1001/157320 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (1001/2228700 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-143/26744400 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/46 : ℝ) * s^23 + (-13/162 : ℝ) * s^21 + (1001/8550 : ℝ) * s^19 + (-1001/11730 : ℝ) * s^17 + (1001/31050 : ℝ) * s^15 + (-77/13110 : ℝ) * s^13 + (91/222870 : ℝ) * s^11 + (-143/30087450 : ℝ) * s^9)
      (f := fun u => u ^ 8 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 23).const_mul (1/46 : ℝ)).add (((hasDerivAt_id u).pow 21).const_mul (-13/162 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (1001/8550 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-1001/11730 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (1001/31050 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-77/13110 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (91/222870 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-143/30087450 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/48 : ℝ) * s^24 + (-91/1188 : ℝ) * s^22 + (1001/9000 : ℝ) * s^20 + (-1001/12420 : ℝ) * s^18 + (1001/33120 : ℝ) * s^16 + (-143/26220 : ℝ) * s^14 + (1001/2674440 : ℝ) * s^12 + (-143/33430500 : ℝ) * s^10)
      (f := fun u => u ^ 9 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 24).const_mul (1/48 : ℝ)).add (((hasDerivAt_id u).pow 22).const_mul (-91/1188 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (1001/9000 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-1001/12420 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1001/33120 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-143/26220 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1001/2674440 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-143/33430500 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/50 : ℝ) * s^25 + (-91/1242 : ℝ) * s^23 + (143/1350 : ℝ) * s^21 + (-1001/13110 : ℝ) * s^19 + (1001/35190 : ℝ) * s^17 + (-1001/196650 : ℝ) * s^15 + (77/222870 : ℝ) * s^13 + (-13/3343050 : ℝ) * s^11)
      (f := fun u => u ^ 10 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 25).const_mul (1/50 : ℝ)).add (((hasDerivAt_id u).pow 23).const_mul (-91/1242 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (143/1350 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-1001/13110 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (1001/35190 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-1001/196650 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (77/222870 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-13/3343050 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/52 : ℝ) * s^26 + (-91/1296 : ℝ) * s^24 + (91/900 : ℝ) * s^22 + (-1001/13800 : ℝ) * s^20 + (1001/37260 : ℝ) * s^18 + (-1001/209760 : ℝ) * s^16 + (143/445740 : ℝ) * s^14 + (-143/40116600 : ℝ) * s^12)
      (f := fun u => u ^ 11 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 26).const_mul (1/52 : ℝ)).add (((hasDerivAt_id u).pow 24).const_mul (-91/1296 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (91/900 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1001/13800 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (1001/37260 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1001/209760 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (143/445740 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-143/40116600 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-91/1350 : ℝ) * s^25 + (1001/10350 : ℝ) * s^23 + (-143/2070 : ℝ) * s^21 + (1001/39330 : ℝ) * s^19 + (-1001/222870 : ℝ) * s^17 + (1001/3343050 : ℝ) * s^15 + (-11/3343050 : ℝ) * s^13)
      (f := fun u => u ^ 12 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ)).add (((hasDerivAt_id u).pow 25).const_mul (-91/1350 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (1001/10350 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-143/2070 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (1001/39330 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-1001/222870 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (1001/3343050 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-11/3343050 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/56 : ℝ) * s^28 + (-7/108 : ℝ) * s^26 + (1001/10800 : ℝ) * s^24 + (-91/1380 : ℝ) * s^22 + (1001/41400 : ℝ) * s^20 + (-1001/235980 : ℝ) * s^18 + (1001/3565920 : ℝ) * s^16 + (-143/46802700 : ℝ) * s^14)
      (f := fun u => u ^ 13 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 28).const_mul (1/56 : ℝ)).add (((hasDerivAt_id u).pow 26).const_mul (-7/108 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1001/10800 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-91/1380 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (1001/41400 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-1001/235980 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1001/3565920 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-143/46802700 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num

theorem mono_moment_14 :
    ∫ u in (-1 : ℝ)..1, u ^ 14 * basis u / 2
      = 4194304 / 729232910488125 := by
  rw [ftc (G := fun s : ℝ => (1/58 : ℝ) * s^29 + (-91/1458 : ℝ) * s^27 + (1001/11250 : ℝ) * s^25 + (-1001/15870 : ℝ) * s^23 + (143/6210 : ℝ) * s^21 + (-1001/249090 : ℝ) * s^19 + (1001/3788790 : ℝ) * s^17 + (-143/50145750 : ℝ) * s^15)
    (f := fun u => u ^ 14 * basis u / 2)
    (fun u => by unfold basis; exact (((((((((((hasDerivAt_id u).pow 29).const_mul (1/58 : ℝ)).add (((hasDerivAt_id u).pow 27).const_mul (-91/1458 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (1001/11250 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-1001/15870 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (143/6210 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-1001/249090 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (1001/3788790 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-143/50145750 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  norm_num


theorem integral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume (-1) 1) :
    ∫ u in (-1 : ℝ)..1, ∑ i ∈ Finset.range n, f i u
      = ∑ i ∈ Finset.range n, ∫ u in (-1 : ℝ)..1, f i u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [intervalIntegral.integral_congr
        (fun u _ => Finset.sum_range_succ (fun i => f i u) n),
      intervalIntegral.integral_add, ih, Finset.sum_range_succ]
    · have hint : ∀ m : ℕ, IntervalIntegrable
          (fun x => ∑ i ∈ Finset.range m, f i x)
          MeasureTheory.volume (-1) 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hfun : (fun x => ∑ i ∈ Finset.range (m + 1), f i x)
              = (fun x => (∑ i ∈ Finset.range m, f i x) + f m x) :=
            funext fun x => Finset.sum_range_succ _ _
          rw [hfun]
          exact ihm.add (hf m)
      exact hint n
    · exact hf n

theorem moment_sum (p : ℕ) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2
      = ∑ i ∈ Finset.range (p + 1),
          ((-c) ^ (p - i) * (p.choose i : ℝ))
            * ∫ u in (-1 : ℝ)..1, u ^ i * basis u / 2 := by
  have hexp : ∀ u : ℝ, (u - c) ^ p * basis u / 2
      = ∑ i ∈ Finset.range (p + 1),
          ((-c) ^ (p - i) * (p.choose i : ℝ)) * (u ^ i * basis u / 2) := by
    intro u
    rw [show u - c = u + (-c) by ring, add_pow, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hexp u),
    integral_sum_range (f := fun i u =>
      ((-c) ^ (p - i) * (p.choose i : ℝ)) * (u ^ i * basis u / 2))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
  · intro i
    apply IntervalIntegrable.const_mul
    exact (by unfold basis; fun_prop :
      Continuous fun u : ℝ => u ^ i * basis u / 2).intervalIntegrable _ _

theorem moment_le (p : ℕ) (hp : p ≤ 13) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_14 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 14 * basis u / 2
      = 4194304 / 729232910488125 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 14]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_14
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end TetradecicLegendreCapLaw
