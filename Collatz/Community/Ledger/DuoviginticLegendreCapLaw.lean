import Mathlib

/-!
# Duovigintic Legendre cap law (abstract core)

Basis `B22` (a positive scalar multiple of the degree-22 Legendre
polynomial): exact odd antiderivative `F` with `F(1) = F(-1) = 0`,
exact even second integral `R` with `R(t) = (t^2-1)^2 * Q(t^2)`,
`R(0) = 323/971122598640`, `R(1) = R(-1) = 0`, endpoint value
`B22(1) = 524288/263012370465`, moment neutrality
`∫ (u-c)^p * B22 u / 2 = 0` for `p ≤ 21` and every centre `c`, and
the 22nd moment `274877906944/3112897815792828194230125`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace DuoviginticLegendreCapLaw

noncomputable def basis (u : ℝ) : ℝ := (1 : ℝ) * u^22 + (-231/43 : ℝ) * u^20 + (21945/1763 : ℝ) * u^18 + (-373065/22919 : ℝ) * u^16 + (11191950/848003 : ℝ) * u^14 + (-447678/65231 : ℝ) * u^12 + (149226/65231 : ℝ) * u^10 + (-959310/2022161 : ℝ) * u^8 + (3357585/58642669 : ℝ) * u^6 + (-621775/175928007 : ℝ) * u^4 + (24871/293213345 : ℝ) * u^2 + (-2261/6743906935 : ℝ)

noncomputable def F (t : ℝ) : ℝ := (1/46 : ℝ) * t^23 + (-11/86 : ℝ) * t^21 + (1155/3526 : ℝ) * t^19 + (-21945/45838 : ℝ) * t^17 + (373065/848003 : ℝ) * t^15 + (-223839/848003 : ℝ) * t^13 + (6783/65231 : ℝ) * t^11 + (-53295/2022161 : ℝ) * t^9 + (479655/117285338 : ℝ) * t^7 + (-124355/351856014 : ℝ) * t^5 + (24871/1759280070 : ℝ) * t^3 + (-2261/13487813870 : ℝ) * t^1

noncomputable def Rdef (t : ℝ) : ℝ := (1/1104 : ℝ) * t^24 + (-1/172 : ℝ) * t^22 + (231/14104 : ℝ) * t^20 + (-7315/275028 : ℝ) * t^18 + (373065/13568048 : ℝ) * t^16 + (-31977/1696006 : ℝ) * t^14 + (2261/260924 : ℝ) * t^12 + (-10659/4044322 : ℝ) * t^10 + (479655/938282704 : ℝ) * t^8 + (-124355/2111136084 : ℝ) * t^6 + (24871/7037120280 : ℝ) * t^4 + (-2261/26975627740 : ℝ) * t^2 + (323/971122598640 : ℝ)

noncomputable def Qdef (s : ℝ) : ℝ := (1/1104 : ℝ) * s^10 + (-95/23736 : ℝ) * s^9 + (4845/648784 : ℝ) * s^8 + (-8075/1054274 : ℝ) * s^7 + (56525/12002504 : ℝ) * s^6 + (-10659/6001252 : ℝ) * s^5 + (4845/12002504 : ℝ) * s^4 + (-4845/93019406 : ℝ) * s^3 + (72675/21580502192 : ℝ) * s^2 + (-8075/97112259864 : ℝ) * s^1 + (323/971122598640 : ℝ) * s^0


theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring
theorem basis_one : basis 1 = 524288 / 263012370465 := by unfold basis; norm_num
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t : ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 323 / 971122598640 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t : ℝ) : Rdef t = (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring


theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/46 : ℝ) * s^23 + (-11/86 : ℝ) * s^21 + (1155/3526 : ℝ) * s^19 + (-21945/45838 : ℝ) * s^17 + (373065/848003 : ℝ) * s^15 + (-223839/848003 : ℝ) * s^13 + (6783/65231 : ℝ) * s^11 + (-53295/2022161 : ℝ) * s^9 + (479655/117285338 : ℝ) * s^7 + (-124355/351856014 : ℝ) * s^5 + (24871/1759280070 : ℝ) * s^3 + (-2261/13487813870 : ℝ) * s^1)
    (f := fun u => basis u / 2)
    (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 23).const_mul (1/46 : ℝ)).add (((hasDerivAt_id u).pow 21).const_mul (-11/86 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (1155/3526 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-21945/45838 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (373065/848003 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-223839/848003 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (6783/65231 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-53295/2022161 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (479655/117285338 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-124355/351856014 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (24871/1759280070 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-2261/13487813870 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  unfold F; ring


theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/1104 : ℝ) * s^24 + (-1/172 : ℝ) * s^22 + (231/14104 : ℝ) * s^20 + (-7315/275028 : ℝ) * s^18 + (373065/13568048 : ℝ) * s^16 + (-31977/1696006 : ℝ) * s^14 + (2261/260924 : ℝ) * s^12 + (-10659/4044322 : ℝ) * s^10 + (479655/938282704 : ℝ) * s^8 + (-124355/2111136084 : ℝ) * s^6 + (24871/7037120280 : ℝ) * s^4 + (-2261/26975627740 : ℝ) * s^2 + (323/971122598640 : ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact (((((((((((((((hasDerivAt_id u).pow 24).const_mul (1/1104 : ℝ)).add (((hasDerivAt_id u).pow 22).const_mul (-1/172 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (231/14104 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-7315/275028 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (373065/13568048 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-31977/1696006 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (2261/260924 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-10659/4044322 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (479655/938282704 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-124355/2111136084 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (24871/7037120280 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-2261/26975627740 : ℝ))).add ((hasDerivAt_const u (323/971122598640 : ℝ)))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring


set_option maxHeartbeats 0 in
theorem mono_moment_le (n : ℕ) (hn : n ≤ 21) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  interval_cases n
  · rw [ftc (G := fun s : ℝ => (1/46 : ℝ) * s^23 + (-11/86 : ℝ) * s^21 + (1155/3526 : ℝ) * s^19 + (-21945/45838 : ℝ) * s^17 + (373065/848003 : ℝ) * s^15 + (-223839/848003 : ℝ) * s^13 + (6783/65231 : ℝ) * s^11 + (-53295/2022161 : ℝ) * s^9 + (479655/117285338 : ℝ) * s^7 + (-124355/351856014 : ℝ) * s^5 + (24871/1759280070 : ℝ) * s^3 + (-2261/13487813870 : ℝ) * s^1)
      (f := fun u => u ^ 0 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 23).const_mul (1/46 : ℝ)).add (((hasDerivAt_id u).pow 21).const_mul (-11/86 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (1155/3526 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-21945/45838 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (373065/848003 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-223839/848003 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (6783/65231 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-53295/2022161 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (479655/117285338 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-124355/351856014 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (24871/1759280070 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-2261/13487813870 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/48 : ℝ) * s^24 + (-21/172 : ℝ) * s^22 + (4389/14104 : ℝ) * s^20 + (-124355/275028 : ℝ) * s^18 + (5595975/13568048 : ℝ) * s^16 + (-31977/130462 : ℝ) * s^14 + (24871/260924 : ℝ) * s^12 + (-95931/4044322 : ℝ) * s^10 + (3357585/938282704 : ℝ) * s^8 + (-621775/2111136084 : ℝ) * s^6 + (24871/2345706760 : ℝ) * s^4 + (-2261/26975627740 : ℝ) * s^2)
      (f := fun u => u ^ 1 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 24).const_mul (1/48 : ℝ)).add (((hasDerivAt_id u).pow 22).const_mul (-21/172 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (4389/14104 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-124355/275028 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (5595975/13568048 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-31977/130462 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (24871/260924 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-95931/4044322 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (3357585/938282704 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-621775/2111136084 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (24871/2345706760 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-2261/26975627740 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/50 : ℝ) * s^25 + (-231/1978 : ℝ) * s^23 + (1045/3526 : ℝ) * s^21 + (-19635/45838 : ℝ) * s^19 + (329175/848003 : ℝ) * s^17 + (-74613/326155 : ℝ) * s^15 + (74613/848003 : ℝ) * s^13 + (-43605/2022161 : ℝ) * s^11 + (373065/117285338 : ℝ) * s^9 + (-88825/351856014 : ℝ) * s^7 + (24871/2932133450 : ℝ) * s^5 + (-2261/40463441610 : ℝ) * s^3)
      (f := fun u => u ^ 2 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 25).const_mul (1/50 : ℝ)).add (((hasDerivAt_id u).pow 23).const_mul (-231/1978 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (1045/3526 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-19635/45838 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (329175/848003 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-74613/326155 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (74613/848003 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-43605/2022161 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (373065/117285338 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-88825/351856014 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (24871/2932133450 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-2261/40463441610 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/52 : ℝ) * s^26 + (-77/688 : ℝ) * s^24 + (1995/7052 : ℝ) * s^22 + (-74613/183352 : ℝ) * s^20 + (621775/1696006 : ℝ) * s^18 + (-223839/1043696 : ℝ) * s^16 + (10659/130462 : ℝ) * s^14 + (-159885/8088644 : ℝ) * s^12 + (671517/234570676 : ℝ) * s^10 + (-621775/2814848112 : ℝ) * s^8 + (24871/3518560140 : ℝ) * s^6 + (-2261/53951255480 : ℝ) * s^4)
      (f := fun u => u ^ 3 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 26).const_mul (1/52 : ℝ)).add (((hasDerivAt_id u).pow 24).const_mul (-77/688 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (1995/7052 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-74613/183352 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (621775/1696006 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-223839/1043696 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (10659/130462 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-159885/8088644 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (671517/234570676 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-621775/2814848112 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (24871/3518560140 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-2261/53951255480 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-231/2150 : ℝ) * s^25 + (21945/81098 : ℝ) * s^23 + (-17765/45838 : ℝ) * s^21 + (294525/848003 : ℝ) * s^19 + (-13167/65231 : ℝ) * s^17 + (24871/326155 : ℝ) * s^15 + (-479655/26288093 : ℝ) * s^13 + (305235/117285338 : ℝ) * s^11 + (-621775/3166704126 : ℝ) * s^9 + (3553/586426690 : ℝ) * s^7 + (-2261/67439069350 : ℝ) * s^5)
      (f := fun u => u ^ 4 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ)).add (((hasDerivAt_id u).pow 25).const_mul (-231/2150 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (21945/81098 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-17765/45838 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (294525/848003 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-13167/65231 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (24871/326155 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-479655/26288093 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (305235/117285338 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-621775/3166704126 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (3553/586426690 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-2261/67439069350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/56 : ℝ) * s^28 + (-231/2236 : ℝ) * s^26 + (7315/28208 : ℝ) * s^24 + (-33915/91676 : ℝ) * s^22 + (1119195/3392012 : ℝ) * s^20 + (-24871/130462 : ℝ) * s^18 + (74613/1043696 : ℝ) * s^16 + (-479655/28310254 : ℝ) * s^14 + (1119195/469141352 : ℝ) * s^12 + (-124355/703712028 : ℝ) * s^10 + (24871/4691413520 : ℝ) * s^8 + (-2261/80926883220 : ℝ) * s^6)
      (f := fun u => u ^ 5 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 28).const_mul (1/56 : ℝ)).add (((hasDerivAt_id u).pow 26).const_mul (-231/2236 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (7315/28208 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-33915/91676 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (1119195/3392012 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-24871/130462 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (74613/1043696 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-479655/28310254 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1119195/469141352 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-124355/703712028 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (24871/4691413520 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-2261/80926883220 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/58 : ℝ) * s^29 + (-77/774 : ℝ) * s^27 + (4389/17630 : ℝ) * s^25 + (-373065/1054274 : ℝ) * s^23 + (266475/848003 : ℝ) * s^21 + (-11781/65231 : ℝ) * s^19 + (4389/65231 : ℝ) * s^17 + (-31977/2022161 : ℝ) * s^15 + (3357585/1524709394 : ℝ) * s^13 + (-56525/351856014 : ℝ) * s^11 + (24871/5277840210 : ℝ) * s^9 + (-323/13487813870 : ℝ) * s^7)
      (f := fun u => u ^ 6 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 29).const_mul (1/58 : ℝ)).add (((hasDerivAt_id u).pow 27).const_mul (-77/774 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (4389/17630 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-373065/1054274 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (266475/848003 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-11781/65231 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (4389/65231 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-31977/2022161 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (3357585/1524709394 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-56525/351856014 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (24871/5277840210 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-323/13487813870 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/60 : ℝ) * s^30 + (-33/344 : ℝ) * s^28 + (21945/91676 : ℝ) * s^26 + (-124355/366704 : ℝ) * s^24 + (508725/1696006 : ℝ) * s^22 + (-223839/1304620 : ℝ) * s^20 + (24871/391386 : ℝ) * s^18 + (-479655/32354576 : ℝ) * s^16 + (479655/234570676 : ℝ) * s^14 + (-621775/4222272168 : ℝ) * s^12 + (24871/5864266900 : ℝ) * s^10 + (-2261/107902510960 : ℝ) * s^8)
      (f := fun u => u ^ 7 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 30).const_mul (1/60 : ℝ)).add (((hasDerivAt_id u).pow 28).const_mul (-33/344 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (21945/91676 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-124355/366704 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (508725/1696006 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-223839/1304620 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (24871/391386 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-479655/32354576 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (479655/234570676 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-621775/4222272168 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (24871/5864266900 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-2261/107902510960 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/62 : ℝ) * s^31 + (-231/2494 : ℝ) * s^29 + (7315/31734 : ℝ) * s^27 + (-74613/229190 : ℝ) * s^25 + (5595975/19504069 : ℝ) * s^23 + (-10659/65231 : ℝ) * s^21 + (3927/65231 : ℝ) * s^19 + (-28215/2022161 : ℝ) * s^17 + (223839/117285338 : ℝ) * s^15 + (-621775/4574128182 : ℝ) * s^13 + (2261/586426690 : ℝ) * s^11 + (-2261/121390324830 : ℝ) * s^9)
      (f := fun u => u ^ 8 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 31).const_mul (1/62 : ℝ)).add (((hasDerivAt_id u).pow 29).const_mul (-231/2494 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (7315/31734 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-74613/229190 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (5595975/19504069 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-10659/65231 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (3927/65231 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-28215/2022161 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (223839/117285338 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-621775/4574128182 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (2261/586426690 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-2261/121390324830 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/64 : ℝ) * s^32 + (-77/860 : ℝ) * s^30 + (3135/14104 : ℝ) * s^28 + (-373065/1191788 : ℝ) * s^26 + (1865325/6784024 : ℝ) * s^24 + (-20349/130462 : ℝ) * s^22 + (74613/1304620 : ℝ) * s^20 + (-53295/4044322 : ℝ) * s^18 + (3357585/1876565408 : ℝ) * s^16 + (-88825/703712028 : ℝ) * s^14 + (24871/7037120280 : ℝ) * s^12 + (-2261/134878138700 : ℝ) * s^10)
      (f := fun u => u ^ 9 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 32).const_mul (1/64 : ℝ)).add (((hasDerivAt_id u).pow 30).const_mul (-77/860 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (3135/14104 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-373065/1191788 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1865325/6784024 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-20349/130462 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (74613/1304620 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-53295/4044322 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (3357585/1876565408 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-88825/703712028 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (24871/7037120280 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-2261/134878138700 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/66 : ℝ) * s^33 + (-231/2666 : ℝ) * s^31 + (21945/102254 : ℝ) * s^29 + (-124355/412542 : ℝ) * s^27 + (223839/848003 : ℝ) * s^25 + (-223839/1500313 : ℝ) * s^23 + (3553/65231 : ℝ) * s^21 + (-25245/2022161 : ℝ) * s^19 + (197505/117285338 : ℝ) * s^17 + (-124355/1055568042 : ℝ) * s^15 + (24871/7623546970 : ℝ) * s^13 + (-2261/148365952570 : ℝ) * s^11)
      (f := fun u => u ^ 10 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 33).const_mul (1/66 : ℝ)).add (((hasDerivAt_id u).pow 31).const_mul (-231/2666 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (21945/102254 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-124355/412542 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (223839/848003 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-223839/1500313 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (3553/65231 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-25245/2022161 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (197505/117285338 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-124355/1055568042 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (24871/7623546970 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-2261/148365952570 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/68 : ℝ) * s^34 + (-231/2752 : ℝ) * s^32 + (1463/7052 : ℝ) * s^30 + (-53295/183352 : ℝ) * s^28 + (5595975/22048078 : ℝ) * s^26 + (-74613/521848 : ℝ) * s^24 + (6783/130462 : ℝ) * s^22 + (-95931/8088644 : ℝ) * s^20 + (373065/234570676 : ℝ) * s^18 + (-621775/5629696224 : ℝ) * s^16 + (3553/1172853380 : ℝ) * s^14 + (-2261/161853766440 : ℝ) * s^12)
      (f := fun u => u ^ 11 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 34).const_mul (1/68 : ℝ)).add (((hasDerivAt_id u).pow 32).const_mul (-231/2752 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (1463/7052 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-53295/183352 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (5595975/22048078 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-74613/521848 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (6783/130462 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-95931/8088644 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (373065/234570676 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-621775/5629696224 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (3553/1172853380 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-2261/161853766440 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/70 : ℝ) * s^35 + (-7/86 : ℝ) * s^33 + (21945/109306 : ℝ) * s^31 + (-373065/1329302 : ℝ) * s^29 + (621775/2544009 : ℝ) * s^27 + (-223839/1630775 : ℝ) * s^25 + (74613/1500313 : ℝ) * s^23 + (-159885/14155127 : ℝ) * s^21 + (176715/117285338 : ℝ) * s^19 + (-36575/351856014 : ℝ) * s^17 + (24871/8796400350 : ℝ) * s^15 + (-2261/175341580310 : ℝ) * s^13)
      (f := fun u => u ^ 12 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 35).const_mul (1/70 : ℝ)).add (((hasDerivAt_id u).pow 33).const_mul (-7/86 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (21945/109306 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-373065/1329302 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (621775/2544009 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-223839/1630775 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (74613/1500313 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-159885/14155127 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (176715/117285338 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-36575/351856014 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (24871/8796400350 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-2261/175341580310 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/72 : ℝ) * s^36 + (-231/2924 : ℝ) * s^34 + (21945/112832 : ℝ) * s^32 + (-24871/91676 : ℝ) * s^30 + (799425/3392012 : ℝ) * s^28 + (-223839/1696006 : ℝ) * s^26 + (24871/521848 : ℝ) * s^24 + (-43605/4044322 : ℝ) * s^22 + (671517/469141352 : ℝ) * s^20 + (-621775/6333408252 : ℝ) * s^18 + (24871/9382827040 : ℝ) * s^16 + (-323/26975627740 : ℝ) * s^14)
      (f := fun u => u ^ 13 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 36).const_mul (1/72 : ℝ)).add (((hasDerivAt_id u).pow 34).const_mul (-231/2924 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (21945/112832 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-24871/91676 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (799425/3392012 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-223839/1696006 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (24871/521848 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-43605/4044322 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (671517/469141352 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-621775/6333408252 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (24871/9382827040 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-323/26975627740 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/74 : ℝ) * s^37 + (-33/430 : ℝ) * s^35 + (665/3526 : ℝ) * s^33 + (-373065/1420978 : ℝ) * s^31 + (5595975/24592087 : ℝ) * s^29 + (-24871/195693 : ℝ) * s^27 + (74613/1630775 : ℝ) * s^25 + (-479655/46509703 : ℝ) * s^23 + (159885/117285338 : ℝ) * s^21 + (-32725/351856014 : ℝ) * s^19 + (1463/586426690 : ℝ) * s^17 + (-2261/202317208050 : ℝ) * s^15)
      (f := fun u => u ^ 14 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 37).const_mul (1/74 : ℝ)).add (((hasDerivAt_id u).pow 35).const_mul (-33/430 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (665/3526 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-373065/1420978 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (5595975/24592087 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-24871/195693 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (74613/1630775 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-479655/46509703 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (159885/117285338 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-32725/351856014 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (1463/586426690 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-2261/202317208050 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/76 : ℝ) * s^38 + (-77/1032 : ℝ) * s^36 + (21945/119884 : ℝ) * s^34 + (-373065/1466816 : ℝ) * s^32 + (373065/1696006 : ℝ) * s^30 + (-31977/260924 : ℝ) * s^28 + (74613/1696006 : ℝ) * s^26 + (-159885/16177288 : ℝ) * s^24 + (305235/234570676 : ℝ) * s^22 + (-124355/1407424056 : ℝ) * s^20 + (24871/10555680420 : ℝ) * s^18 + (-2261/215805021920 : ℝ) * s^16)
      (f := fun u => u ^ 15 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 38).const_mul (1/76 : ℝ)).add (((hasDerivAt_id u).pow 36).const_mul (-77/1032 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (21945/119884 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-373065/1466816 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (373065/1696006 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-31977/260924 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (74613/1696006 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-159885/16177288 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (305235/234570676 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-124355/1407424056 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (24871/10555680420 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-2261/215805021920 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/78 : ℝ) * s^39 + (-231/3182 : ℝ) * s^37 + (627/3526 : ℝ) * s^35 + (-11305/45838 : ℝ) * s^33 + (5595975/26288093 : ℝ) * s^31 + (-223839/1891699 : ℝ) * s^29 + (24871/587079 : ℝ) * s^27 + (-95931/10110805 : ℝ) * s^25 + (3357585/2697562774 : ℝ) * s^23 + (-88825/1055568042 : ℝ) * s^21 + (1309/586426690 : ℝ) * s^19 + (-133/13487813870 : ℝ) * s^17)
      (f := fun u => u ^ 16 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 39).const_mul (1/78 : ℝ)).add (((hasDerivAt_id u).pow 37).const_mul (-231/3182 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (627/3526 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-11305/45838 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (5595975/26288093 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-223839/1891699 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (24871/587079 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-95931/10110805 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (3357585/2697562774 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-88825/1055568042 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (1309/586426690 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-133/13487813870 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/80 : ℝ) * s^40 + (-231/3268 : ℝ) * s^38 + (7315/42312 : ℝ) * s^36 + (-21945/91676 : ℝ) * s^34 + (5595975/27136096 : ℝ) * s^32 + (-74613/652310 : ℝ) * s^30 + (10659/260924 : ℝ) * s^28 + (-479655/52576186 : ℝ) * s^26 + (1119195/938282704 : ℝ) * s^24 + (-56525/703712028 : ℝ) * s^22 + (24871/11728533800 : ℝ) * s^20 + (-2261/242780649660 : ℝ) * s^18)
      (f := fun u => u ^ 17 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 40).const_mul (1/80 : ℝ)).add (((hasDerivAt_id u).pow 38).const_mul (-231/3268 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (7315/42312 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-21945/91676 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (5595975/27136096 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-74613/652310 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (10659/260924 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-479655/52576186 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1119195/938282704 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-56525/703712028 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (24871/11728533800 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-2261/242780649660 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/82 : ℝ) * s^41 + (-77/1118 : ℝ) * s^39 + (21945/130462 : ℝ) * s^37 + (-10659/45838 : ℝ) * s^35 + (169575/848003 : ℝ) * s^33 + (-223839/2022161 : ℝ) * s^31 + (74613/1891699 : ℝ) * s^29 + (-17765/2022161 : ℝ) * s^27 + (671517/586426690 : ℝ) * s^25 + (-621775/8092688322 : ℝ) * s^23 + (3553/1759280070 : ℝ) * s^21 + (-119/13487813870 : ℝ) * s^19)
      (f := fun u => u ^ 18 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 41).const_mul (1/82 : ℝ)).add (((hasDerivAt_id u).pow 39).const_mul (-77/1118 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (21945/130462 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-10659/45838 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (169575/848003 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-223839/2022161 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (74613/1891699 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-17765/2022161 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (671517/586426690 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-621775/8092688322 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (3553/1759280070 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-119/13487813870 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/84 : ℝ) * s^42 + (-231/3440 : ℝ) * s^40 + (1155/7052 : ℝ) * s^38 + (-124355/550056 : ℝ) * s^36 + (329175/1696006 : ℝ) * s^34 + (-223839/2087392 : ℝ) * s^32 + (24871/652310 : ℝ) * s^30 + (-479655/56620508 : ℝ) * s^28 + (3357585/3049418788 : ℝ) * s^26 + (-621775/8444544336 : ℝ) * s^24 + (2261/1172853380 : ℝ) * s^22 + (-2261/269756277400 : ℝ) * s^20)
      (f := fun u => u ^ 19 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 42).const_mul (1/84 : ℝ)).add (((hasDerivAt_id u).pow 40).const_mul (-231/3440 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (1155/7052 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-124355/550056 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (329175/1696006 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-223839/2087392 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (24871/652310 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-479655/56620508 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (3357585/3049418788 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-621775/8444544336 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (2261/1172853380 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-2261/269756277400 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/86 : ℝ) * s^43 + (-231/3526 : ℝ) * s^41 + (7315/45838 : ℝ) * s^39 + (-373065/1696006 : ℝ) * s^37 + (159885/848003 : ℝ) * s^35 + (-6783/65231 : ℝ) * s^33 + (74613/2022161 : ℝ) * s^31 + (-479655/58642669 : ℝ) * s^29 + (124355/117285338 : ℝ) * s^27 + (-24871/351856014 : ℝ) * s^25 + (24871/13487813870 : ℝ) * s^23 + (-323/40463441610 : ℝ) * s^21)
      (f := fun u => u ^ 20 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 43).const_mul (1/86 : ℝ)).add (((hasDerivAt_id u).pow 41).const_mul (-231/3526 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (7315/45838 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-373065/1696006 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (159885/848003 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-6783/65231 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (74613/2022161 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-479655/58642669 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (124355/117285338 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-24871/351856014 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (24871/13487813870 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-323/40463441610 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/88 : ℝ) * s^44 + (-11/172 : ℝ) * s^42 + (4389/28208 : ℝ) * s^40 + (-19635/91676 : ℝ) * s^38 + (621775/3392012 : ℝ) * s^36 + (-13167/130462 : ℝ) * s^34 + (74613/2087392 : ℝ) * s^32 + (-31977/4044322 : ℝ) * s^30 + (479655/469141352 : ℝ) * s^28 + (-621775/9148256364 : ℝ) * s^26 + (24871/14074240560 : ℝ) * s^24 + (-2261/296731905140 : ℝ) * s^22)
      (f := fun u => u ^ 21 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/88 : ℝ)).add (((hasDerivAt_id u).pow 42).const_mul (-11/172 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (4389/28208 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-19635/91676 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (621775/3392012 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-13167/130462 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (74613/2087392 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-31977/4044322 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (479655/469141352 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-621775/9148256364 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (24871/14074240560 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-2261/296731905140 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num


set_option maxHeartbeats 0 in
theorem mono_moment_22 :
    ∫ u in (-1 : ℝ)..1, u ^ 22 * basis u / 2
      = 274877906944 / 3112897815792828194230125 := by
  rw [ftc (G := fun s : ℝ => (1/90 : ℝ) * s^45 + (-231/3698 : ℝ) * s^43 + (21945/144566 : ℝ) * s^41 + (-124355/595894 : ℝ) * s^39 + (5595975/31376111 : ℝ) * s^37 + (-31977/326155 : ℝ) * s^35 + (2261/65231 : ℝ) * s^33 + (-479655/62686991 : ℝ) * s^31 + (3357585/3401274802 : ℝ) * s^29 + (-621775/9500112378 : ℝ) * s^27 + (24871/14660667250 : ℝ) * s^25 + (-2261/310219719010 : ℝ) * s^23)
    (f := fun u => u ^ 22 * basis u / 2)
    (fun u => by unfold basis; exact ((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/90 : ℝ)).add (((hasDerivAt_id u).pow 43).const_mul (-231/3698 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (21945/144566 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-124355/595894 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (5595975/31376111 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-31977/326155 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (2261/65231 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-479655/62686991 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (3357585/3401274802 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-621775/9500112378 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (24871/14660667250 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-2261/310219719010 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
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

theorem moment_le (p : ℕ) (hp : p ≤ 21) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_22 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 22 * basis u / 2
      = 274877906944 / 3112897815792828194230125 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 22]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_22
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end DuoviginticLegendreCapLaw
