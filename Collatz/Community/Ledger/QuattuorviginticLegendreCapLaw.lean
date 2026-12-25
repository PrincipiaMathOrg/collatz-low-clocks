import Mathlib

/-!
# Quattuorvigintic Legendre cap law (abstract core)

Basis `B24` (a positive scalar multiple of the degree-24 Legendre
polynomial): exact odd antiderivative `F` with `F(1) = F(-1) = 0`,
exact even second integral `R` with `R(t) = (t^2-1)^2 * Q(t^2)`,
`R(0) = -2261/32247603683100`, `R(1) = R(-1) = 0`, endpoint value
`B24(1) = 4194304/8061900920775`, moment neutrality
`∫ (u-c)^p * B24 u / 2 = 0` for `p ≤ 23` and every centre `c`, and
the 24th moment `17592186044416/3184718076363246848503430625`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace QuattuorviginticLegendreCapLaw
noncomputable def basis (u : ℝ) : ℝ := (1 : ℝ) * u^24 + (-276/47 : ℝ) * u^22 + (3542/235 : ℝ) * u^20 + (-134596/6063 : ℝ) * u^18 + (1716099/82861 : ℝ) * u^16 + (-13728792/1077193 : ℝ) * u^14 + (16016924/3065857 : ℝ) * u^12 + (-21573816/15329285 : ℝ) * u^10 + (735471/3065857 : ℝ) * u^8 + (-2288132/95041567 : ℝ) * u^6 + (3432198/2756205443 : ℝ) * u^4 + (-208012/8268616329 : ℝ) * u^2 + (52003/620146224675 : ℝ)
noncomputable def F (t : ℝ) : ℝ := (1/50 : ℝ) * t^25 + (-6/47 : ℝ) * t^23 + (253/705 : ℝ) * t^21 + (-3542/6063 : ℝ) * t^19 + (100947/165722 : ℝ) * t^17 + (-2288132/5385965 : ℝ) * t^15 + (8008462/39856141 : ℝ) * t^13 + (-980628/15329285 : ℝ) * t^11 + (81719/6131714 : ℝ) * t^9 + (-163438/95041567 : ℝ) * t^7 + (1716099/13781027215 : ℝ) * t^5 + (-104006/24805848987 : ℝ) * t^3 + (52003/1240292449350 : ℝ) * t^1
noncomputable def Rdef (t : ℝ) : ℝ := (1/1300 : ℝ) * t^26 + (-1/188 : ℝ) * t^24 + (23/1410 : ℝ) * t^22 + (-1771/60630 : ℝ) * t^20 + (33649/994332 : ℝ) * t^18 + (-572033/21543860 : ℝ) * t^16 + (572033/39856141 : ℝ) * t^14 + (-81719/15329285 : ℝ) * t^12 + (81719/61317140 : ℝ) * t^10 + (-81719/380166268 : ℝ) * t^8 + (572033/27562054430 : ℝ) * t^6 + (-52003/49611697974 : ℝ) * t^4 + (52003/2480584898700 : ℝ) * t^2 + (-2261/32247603683100 : ℝ)
noncomputable def Qdef (s : ℝ) : ℝ := (1/1300 : ℝ) * s^11 + (-231/61100 : ℝ) * s^10 + (1463/183300 : ℝ) * s^9 + (-24871/2627300 : ℝ) * s^8 + (74613/10771930 : ℝ) * s^7 + (-174097/53859650 : ℝ) * s^6 + (1915067/1992807050 : ℝ) * s^5 + (-351747/1992807050 : ℝ) * s^4 + (74613/3985614100 : ℝ) * s^3 + (-24871/24710807420 : ℝ) * s^2 + (74613/3583067075900 : ℝ) * s^1 + (-2261/32247603683100 : ℝ) * s^0

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring
theorem basis_one : basis 1 = 4194304 / 8061900920775 := by unfold basis; norm_num
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t : ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = -2261 / 32247603683100 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t : ℝ) : Rdef t = (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring

theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/50 : ℝ) * s^25 + (-6/47 : ℝ) * s^23 + (253/705 : ℝ) * s^21 + (-3542/6063 : ℝ) * s^19 + (100947/165722 : ℝ) * s^17 + (-2288132/5385965 : ℝ) * s^15 + (8008462/39856141 : ℝ) * s^13 + (-980628/15329285 : ℝ) * s^11 + (81719/6131714 : ℝ) * s^9 + (-163438/95041567 : ℝ) * s^7 + (1716099/13781027215 : ℝ) * s^5 + (-104006/24805848987 : ℝ) * s^3 + (52003/1240292449350 : ℝ) * s^1)
    (f := fun u => basis u / 2)
    (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 25).const_mul (1/50 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-6/47 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (253/705 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-3542/6063 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (100947/165722 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-2288132/5385965 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (8008462/39856141 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-980628/15329285 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (81719/6131714 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-163438/95041567 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (1716099/13781027215 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-104006/24805848987 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (52003/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold basis; fun_prop)]
  unfold F; ring

theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/1300 : ℝ) * s^26 + (-1/188 : ℝ) * s^24 + (23/1410 : ℝ) * s^22 + (-1771/60630 : ℝ) * s^20 + (33649/994332 : ℝ) * s^18 + (-572033/21543860 : ℝ) * s^16 + (572033/39856141 : ℝ) * s^14 + (-81719/15329285 : ℝ) * s^12 + (81719/61317140 : ℝ) * s^10 + (-81719/380166268 : ℝ) * s^8 + (572033/27562054430 : ℝ) * s^6 + (-52003/49611697974 : ℝ) * s^4 + (52003/2480584898700 : ℝ) * s^2 + (-2261/32247603683100 : ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact (((((((((((((((((hasDerivAt_id u).pow 26).const_mul (1/1300 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-1/188 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (23/1410 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1771/60630 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (33649/994332 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-572033/21543860 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (572033/39856141 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-81719/15329285 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (81719/61317140 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-81719/380166268 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (572033/27562054430 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-52003/49611697974 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (52003/2480584898700 : ℝ))).add (hasDerivAt_const u (-2261/32247603683100 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring

set_option maxHeartbeats 0 in
theorem mono_moment_le (n : ℕ) (hn : n ≤ 23) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  interval_cases n
  · rw [ftc (G := fun s : ℝ => (1/50 : ℝ) * s^25 + (-6/47 : ℝ) * s^23 + (253/705 : ℝ) * s^21 + (-3542/6063 : ℝ) * s^19 + (100947/165722 : ℝ) * s^17 + (-2288132/5385965 : ℝ) * s^15 + (8008462/39856141 : ℝ) * s^13 + (-980628/15329285 : ℝ) * s^11 + (81719/6131714 : ℝ) * s^9 + (-163438/95041567 : ℝ) * s^7 + (1716099/13781027215 : ℝ) * s^5 + (-104006/24805848987 : ℝ) * s^3 + (52003/1240292449350 : ℝ) * s^1)
      (f := fun u => u ^ 0 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 25).const_mul (1/50 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-6/47 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (253/705 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-3542/6063 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (100947/165722 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-2288132/5385965 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (8008462/39856141 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-980628/15329285 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (81719/6131714 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-163438/95041567 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (1716099/13781027215 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-104006/24805848987 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (52003/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/52 : ℝ) * s^26 + (-23/188 : ℝ) * s^24 + (161/470 : ℝ) * s^22 + (-33649/60630 : ℝ) * s^20 + (572033/994332 : ℝ) * s^18 + (-1716099/4308772 : ℝ) * s^16 + (572033/3065857 : ℝ) * s^14 + (-898909/15329285 : ℝ) * s^12 + (735471/61317140 : ℝ) * s^10 + (-572033/380166268 : ℝ) * s^8 + (572033/5512410886 : ℝ) * s^6 + (-52003/16537232658 : ℝ) * s^4 + (52003/2480584898700 : ℝ) * s^2)
      (f := fun u => u ^ 1 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 26).const_mul (1/52 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-23/188 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (161/470 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-33649/60630 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (572033/994332 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1716099/4308772 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (572033/3065857 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-898909/15329285 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (735471/61317140 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-572033/380166268 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (572033/5512410886 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-52003/16537232658 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (52003/2480584898700 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-138/1175 : ℝ) * s^25 + (77/235 : ℝ) * s^23 + (-9614/18189 : ℝ) * s^21 + (90321/165722 : ℝ) * s^19 + (-403788/1077193 : ℝ) * s^17 + (8008462/45987855 : ℝ) * s^15 + (-10786908/199280705 : ℝ) * s^13 + (66861/6131714 : ℝ) * s^11 + (-1144066/855374103 : ℝ) * s^9 + (245157/2756205443 : ℝ) * s^7 + (-104006/41343081645 : ℝ) * s^5 + (52003/3720877348050 : ℝ) * s^3)
      (f := fun u => u ^ 2 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-138/1175 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (77/235 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-9614/18189 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (90321/165722 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-403788/1077193 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (8008462/45987855 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-10786908/199280705 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (66861/6131714 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-1144066/855374103 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (245157/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-104006/41343081645 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (52003/3720877348050 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/56 : ℝ) * s^28 + (-69/611 : ℝ) * s^26 + (1771/5640 : ℝ) * s^24 + (-3059/6063 : ℝ) * s^22 + (1716099/3314440 : ℝ) * s^20 + (-1144066/3231579 : ℝ) * s^18 + (4004231/24526856 : ℝ) * s^16 + (-5393454/107304995 : ℝ) * s^14 + (245157/24526856 : ℝ) * s^12 + (-572033/475207835 : ℝ) * s^10 + (1716099/22049643544 : ℝ) * s^8 + (-52003/24805848987 : ℝ) * s^6 + (52003/4961169797400 : ℝ) * s^4)
      (f := fun u => u ^ 3 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 28).const_mul (1/56 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-69/611 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1771/5640 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-3059/6063 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (1716099/3314440 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-1144066/3231579 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (4004231/24526856 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-5393454/107304995 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (245157/24526856 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-572033/475207835 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1716099/22049643544 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-52003/24805848987 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (52003/4961169797400 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/58 : ℝ) * s^29 + (-46/423 : ℝ) * s^27 + (1771/5875 : ℝ) * s^25 + (-2926/6063 : ℝ) * s^23 + (81719/165722 : ℝ) * s^21 + (-361284/1077193 : ℝ) * s^19 + (471086/3065857 : ℝ) * s^17 + (-3595636/76646425 : ℝ) * s^15 + (735471/79712282 : ℝ) * s^13 + (-104006/95041567 : ℝ) * s^11 + (572033/8268616329 : ℝ) * s^9 + (-14858/8268616329 : ℝ) * s^7 + (52003/6201462246750 : ℝ) * s^5)
      (f := fun u => u ^ 4 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 29).const_mul (1/58 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-46/423 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (1771/5875 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-2926/6063 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (81719/165722 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-361284/1077193 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (471086/3065857 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-3595636/76646425 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (735471/79712282 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-104006/95041567 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (572033/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-14858/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (52003/6201462246750 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/60 : ℝ) * s^30 + (-69/658 : ℝ) * s^28 + (1771/6110 : ℝ) * s^26 + (-33649/72756 : ℝ) * s^24 + (156009/331444 : ℝ) * s^22 + (-1716099/5385965 : ℝ) * s^20 + (4004231/27592713 : ℝ) * s^18 + (-2696727/61317140 : ℝ) * s^16 + (735471/85843996 : ℝ) * s^14 + (-572033/570249402 : ℝ) * s^12 + (1716099/27562054430 : ℝ) * s^10 + (-52003/33074465316 : ℝ) * s^8 + (52003/7441754696100 : ℝ) * s^6)
      (f := fun u => u ^ 5 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 30).const_mul (1/60 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-69/658 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (1771/6110 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-33649/72756 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (156009/331444 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1716099/5385965 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (4004231/27592713 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-2696727/61317140 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (735471/85843996 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-572033/570249402 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (1716099/27562054430 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-52003/33074465316 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (52003/7441754696100 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/62 : ℝ) * s^31 + (-138/1363 : ℝ) * s^29 + (1771/6345 : ℝ) * s^27 + (-67298/151575 : ℝ) * s^25 + (74613/165722 : ℝ) * s^23 + (-326876/1077193 : ℝ) * s^21 + (421498/3065857 : ℝ) * s^19 + (-634524/15329285 : ℝ) * s^17 + (245157/30658570 : ℝ) * s^15 + (-1144066/1235540371 : ℝ) * s^13 + (156009/2756205443 : ℝ) * s^11 + (-104006/74417546961 : ℝ) * s^9 + (7429/1240292449350 : ℝ) * s^7)
      (f := fun u => u ^ 6 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 31).const_mul (1/62 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-138/1363 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (1771/6345 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-67298/151575 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (74613/165722 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-326876/1077193 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (421498/3065857 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-634524/15329285 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (245157/30658570 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-1144066/1235540371 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (156009/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-104006/74417546961 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (7429/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/64 : ℝ) * s^32 + (-23/235 : ℝ) * s^30 + (253/940 : ℝ) * s^28 + (-33649/78819 : ℝ) * s^26 + (572033/1325776 : ℝ) * s^24 + (-312018/1077193 : ℝ) * s^22 + (4004231/30658570 : ℝ) * s^20 + (-1797818/45987855 : ℝ) * s^18 + (735471/98107424 : ℝ) * s^16 + (-81719/95041567 : ℝ) * s^14 + (572033/11024821772 : ℝ) * s^12 + (-52003/41343081645 : ℝ) * s^10 + (52003/9922339594800 : ℝ) * s^8)
      (f := fun u => u ^ 7 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 32).const_mul (1/64 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-23/235 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (253/940 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-33649/78819 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (572033/1325776 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-312018/1077193 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (4004231/30658570 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-1797818/45987855 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (735471/98107424 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-81719/95041567 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (572033/11024821772 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-52003/41343081645 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (52003/9922339594800 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/66 : ℝ) * s^33 + (-138/1457 : ℝ) * s^31 + (1771/6815 : ℝ) * s^29 + (-67298/163701 : ℝ) * s^27 + (1716099/4143050 : ℝ) * s^25 + (-298452/1077193 : ℝ) * s^23 + (1144066/9197571 : ℝ) * s^21 + (-567732/15329285 : ℝ) * s^19 + (43263/6131714 : ℝ) * s^17 + (-1144066/1425623505 : ℝ) * s^15 + (1716099/35830670759 : ℝ) * s^13 + (-104006/90954779619 : ℝ) * s^11 + (52003/11162632044150 : ℝ) * s^9)
      (f := fun u => u ^ 8 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 33).const_mul (1/66 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-138/1457 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (1771/6815 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-67298/163701 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (1716099/4143050 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-298452/1077193 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (1144066/9197571 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-567732/15329285 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (43263/6131714 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-1144066/1425623505 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (1716099/35830670759 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-104006/90954779619 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (52003/11162632044150 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/68 : ℝ) * s^34 + (-69/752 : ℝ) * s^32 + (1771/7050 : ℝ) * s^30 + (-4807/12126 : ℝ) * s^28 + (1716099/4308772 : ℝ) * s^26 + (-572033/2154386 : ℝ) * s^24 + (364021/3065857 : ℝ) * s^22 + (-2696727/76646425 : ℝ) * s^20 + (81719/12263428 : ℝ) * s^18 + (-572033/760332536 : ℝ) * s^16 + (245157/5512410886 : ℝ) * s^14 + (-52003/49611697974 : ℝ) * s^12 + (52003/12402924493500 : ℝ) * s^10)
      (f := fun u => u ^ 9 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 34).const_mul (1/68 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-69/752 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (1771/7050 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-4807/12126 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (1716099/4308772 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-572033/2154386 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (364021/3065857 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-2696727/76646425 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (81719/12263428 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-572033/760332536 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (245157/5512410886 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-52003/49611697974 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (52003/12402924493500 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/70 : ℝ) * s^35 + (-46/517 : ℝ) * s^33 + (1771/7285 : ℝ) * s^31 + (-67298/175827 : ℝ) * s^29 + (572033/1491498 : ℝ) * s^27 + (-6864396/26929825 : ℝ) * s^25 + (348194/3065857 : ℝ) * s^23 + (-3595636/107304995 : ℝ) * s^21 + (38709/6131714 : ℝ) * s^19 + (-67298/95041567 : ℝ) * s^17 + (572033/13781027215 : ℝ) * s^15 + (-104006/107492012277 : ℝ) * s^13 + (52003/13643216942850 : ℝ) * s^11)
      (f := fun u => u ^ 10 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 35).const_mul (1/70 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-46/517 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (1771/7285 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-67298/175827 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (572033/1491498 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-6864396/26929825 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (348194/3065857 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-3595636/107304995 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (38709/6131714 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-67298/95041567 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (572033/13781027215 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-104006/107492012277 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (52003/13643216942850 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/72 : ℝ) * s^36 + (-69/799 : ℝ) * s^34 + (1771/7520 : ℝ) * s^32 + (-33649/90945 : ℝ) * s^30 + (245157/662888 : ℝ) * s^28 + (-3432198/14003509 : ℝ) * s^26 + (4004231/36790284 : ℝ) * s^24 + (-490314/15329285 : ℝ) * s^22 + (735471/122634280 : ℝ) * s^20 + (-572033/855374103 : ℝ) * s^18 + (1716099/44099287088 : ℝ) * s^16 + (-7429/8268616329 : ℝ) * s^14 + (52003/14883509392200 : ℝ) * s^12)
      (f := fun u => u ^ 11 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 36).const_mul (1/72 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-69/799 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (1771/7520 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-33649/90945 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (245157/662888 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-3432198/14003509 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (4004231/36790284 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-490314/15329285 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (735471/122634280 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-572033/855374103 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1716099/44099287088 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-7429/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (52003/14883509392200 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/74 : ℝ) * s^37 + (-138/1645 : ℝ) * s^35 + (161/705 : ℝ) * s^33 + (-67298/187953 : ℝ) * s^31 + (1716099/4805938 : ℝ) * s^29 + (-2288132/9694737 : ℝ) * s^27 + (8008462/76646425 : ℝ) * s^25 + (-468996/15329285 : ℝ) * s^23 + (245157/42921998 : ℝ) * s^21 + (-60214/95041567 : ℝ) * s^19 + (100947/2756205443 : ℝ) * s^17 + (-104006/124029244935 : ℝ) * s^15 + (52003/16123801841550 : ℝ) * s^13)
      (f := fun u => u ^ 12 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 37).const_mul (1/74 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-138/1645 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (161/705 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-67298/187953 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (1716099/4805938 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-2288132/9694737 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (8008462/76646425 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-468996/15329285 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (245157/42921998 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-60214/95041567 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (100947/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-104006/124029244935 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (52003/16123801841550 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/76 : ℝ) * s^38 + (-23/282 : ℝ) * s^36 + (1771/7990 : ℝ) * s^34 + (-33649/97008 : ℝ) * s^32 + (572033/1657220 : ℝ) * s^30 + (-245157/1077193 : ℝ) * s^28 + (4004231/39856141 : ℝ) * s^26 + (-898909/30658570 : ℝ) * s^24 + (66861/12263428 : ℝ) * s^22 + (-572033/950415670 : ℝ) * s^20 + (572033/16537232658 : ℝ) * s^18 + (-52003/66148930632 : ℝ) * s^16 + (7429/2480584898700 : ℝ) * s^14)
      (f := fun u => u ^ 13 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 38).const_mul (1/76 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-23/282 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (1771/7990 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-33649/97008 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (572033/1657220 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-245157/1077193 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (4004231/39856141 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-898909/30658570 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (66861/12263428 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-572033/950415670 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (572033/16537232658 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-52003/66148930632 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (7429/2480584898700 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/78 : ℝ) * s^39 + (-138/1739 : ℝ) * s^37 + (253/1175 : ℝ) * s^35 + (-6118/18189 : ℝ) * s^33 + (1716099/5137382 : ℝ) * s^31 + (-6864396/31238597 : ℝ) * s^29 + (8008462/82778139 : ℝ) * s^27 + (-10786908/383232125 : ℝ) * s^25 + (31977/6131714 : ℝ) * s^23 + (-163438/285124701 : ℝ) * s^21 + (90321/2756205443 : ℝ) * s^19 + (-6118/8268616329 : ℝ) * s^17 + (52003/18604386740250 : ℝ) * s^15)
      (f := fun u => u ^ 14 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 39).const_mul (1/78 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-138/1739 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (253/1175 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-6118/18189 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (1716099/5137382 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-6864396/31238597 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (8008462/82778139 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-10786908/383232125 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (31977/6131714 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-163438/285124701 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (90321/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-6118/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (52003/18604386740250 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/80 : ℝ) * s^40 + (-69/893 : ℝ) * s^38 + (1771/8460 : ℝ) * s^36 + (-33649/103071 : ℝ) * s^34 + (1716099/5303104 : ℝ) * s^32 + (-1144066/5385965 : ℝ) * s^30 + (572033/6131714 : ℝ) * s^28 + (-5393454/199280705 : ℝ) * s^26 + (245157/49053712 : ℝ) * s^24 + (-52003/95041567 : ℝ) * s^22 + (1716099/55124108860 : ℝ) * s^20 + (-52003/74417546961 : ℝ) * s^18 + (52003/19844679189600 : ℝ) * s^16)
      (f := fun u => u ^ 15 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 40).const_mul (1/80 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-69/893 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (1771/8460 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-33649/103071 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (1716099/5303104 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-1144066/5385965 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (572033/6131714 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-5393454/199280705 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (245157/49053712 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-52003/95041567 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (1716099/55124108860 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-52003/74417546961 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (52003/19844679189600 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/82 : ℝ) * s^41 + (-46/611 : ℝ) * s^39 + (1771/8695 : ℝ) * s^37 + (-9614/30315 : ℝ) * s^35 + (52003/165722 : ℝ) * s^33 + (-6864396/33392983 : ℝ) * s^31 + (8008462/88909853 : ℝ) * s^29 + (-3595636/137963565 : ℝ) * s^27 + (735471/153292850 : ℝ) * s^25 + (-49742/95041567 : ℝ) * s^23 + (81719/2756205443 : ℝ) * s^21 + (-5474/8268616329 : ℝ) * s^19 + (3059/1240292449350 : ℝ) * s^17)
      (f := fun u => u ^ 16 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 41).const_mul (1/82 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-46/611 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (1771/8695 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-9614/30315 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (52003/165722 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-6864396/33392983 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (8008462/88909853 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-3595636/137963565 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (735471/153292850 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-49742/95041567 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (81719/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-5474/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (3059/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/84 : ℝ) * s^42 + (-69/940 : ℝ) * s^40 + (1771/8930 : ℝ) * s^38 + (-33649/109134 : ℝ) * s^36 + (100947/331444 : ℝ) * s^34 + (-1716099/8617544 : ℝ) * s^32 + (4004231/45987855 : ℝ) * s^30 + (-2696727/107304995 : ℝ) * s^28 + (735471/159424564 : ℝ) * s^26 + (-572033/1140498804 : ℝ) * s^24 + (156009/5512410886 : ℝ) * s^22 + (-52003/82686163290 : ℝ) * s^20 + (52003/22325264088300 : ℝ) * s^18)
      (f := fun u => u ^ 17 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 42).const_mul (1/84 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-69/940 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (1771/8930 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-33649/109134 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (100947/331444 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-1716099/8617544 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (4004231/45987855 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-2696727/107304995 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (735471/159424564 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-572033/1140498804 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (156009/5512410886 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-52003/82686163290 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (52003/22325264088300 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/86 : ℝ) * s^43 + (-138/1927 : ℝ) * s^41 + (1771/9165 : ℝ) * s^39 + (-67298/224331 : ℝ) * s^37 + (245157/828610 : ℝ) * s^35 + (-208012/1077193 : ℝ) * s^33 + (8008462/95041567 : ℝ) * s^31 + (-10786908/444549265 : ℝ) * s^29 + (81719/18395142 : ℝ) * s^27 + (-1144066/2376039175 : ℝ) * s^25 + (74613/2756205443 : ℝ) * s^23 + (-14858/24805848987 : ℝ) * s^21 + (2737/1240292449350 : ℝ) * s^19)
      (f := fun u => u ^ 18 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 43).const_mul (1/86 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-138/1927 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (1771/9165 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-67298/224331 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (245157/828610 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-208012/1077193 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (8008462/95041567 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-10786908/444549265 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (81719/18395142 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-1144066/2376039175 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (74613/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-14858/24805848987 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (2737/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/88 : ℝ) * s^44 + (-23/329 : ℝ) * s^42 + (1771/9400 : ℝ) * s^40 + (-1771/6063 : ℝ) * s^38 + (572033/1988664 : ℝ) * s^36 + (-201894/1077193 : ℝ) * s^34 + (4004231/49053712 : ℝ) * s^32 + (-1797818/76646425 : ℝ) * s^30 + (735471/171687992 : ℝ) * s^28 + (-572033/1235540371 : ℝ) * s^26 + (572033/22049643544 : ℝ) * s^24 + (-52003/90954779619 : ℝ) * s^22 + (52003/24805848987000 : ℝ) * s^20)
      (f := fun u => u ^ 19 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/88 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-23/329 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (1771/9400 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-1771/6063 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (572033/1988664 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-201894/1077193 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (4004231/49053712 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-1797818/76646425 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (735471/171687992 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-572033/1235540371 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (572033/22049643544 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-52003/90954779619 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (52003/24805848987000 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/90 : ℝ) * s^45 + (-138/2021 : ℝ) * s^43 + (1771/9635 : ℝ) * s^41 + (-67298/236457 : ℝ) * s^39 + (1716099/6131714 : ℝ) * s^37 + (-980628/5385965 : ℝ) * s^35 + (728042/9197571 : ℝ) * s^33 + (-10786908/475207835 : ℝ) * s^31 + (735471/177819706 : ℝ) * s^29 + (-1144066/2566122309 : ℝ) * s^27 + (1716099/68905136075 : ℝ) * s^25 + (-4522/8268616329 : ℝ) * s^23 + (7429/3720877348050 : ℝ) * s^21)
      (f := fun u => u ^ 20 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/90 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-138/2021 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (1771/9635 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-67298/236457 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (1716099/6131714 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-980628/5385965 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (728042/9197571 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-10786908/475207835 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (735471/177819706 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-1144066/2566122309 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (1716099/68905136075 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-4522/8268616329 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (7429/3720877348050 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/92 : ℝ) * s^46 + (-69/1034 : ℝ) * s^44 + (253/1410 : ℝ) * s^42 + (-33649/121260 : ℝ) * s^40 + (90321/331444 : ℝ) * s^38 + (-572033/3231579 : ℝ) * s^36 + (235543/3065857 : ℝ) * s^34 + (-2696727/122634280 : ℝ) * s^32 + (245157/61317140 : ℝ) * s^30 + (-81719/190083134 : ℝ) * s^28 + (1716099/71661341518 : ℝ) * s^26 + (-52003/99223395948 : ℝ) * s^24 + (52003/27286433885700 : ℝ) * s^22)
      (f := fun u => u ^ 21 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 46).const_mul (1/92 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-69/1034 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (253/1410 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-33649/121260 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (90321/331444 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-572033/3231579 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (235543/3065857 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-2696727/122634280 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (245157/61317140 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-81719/190083134 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (1716099/71661341518 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-52003/99223395948 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (52003/27286433885700 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/94 : ℝ) * s^47 + (-46/705 : ℝ) * s^45 + (1771/10105 : ℝ) * s^43 + (-67298/248583 : ℝ) * s^41 + (572033/2154386 : ℝ) * s^39 + (-6864396/39856141 : ℝ) * s^37 + (1144066/15329285 : ℝ) * s^35 + (-326876/15329285 : ℝ) * s^33 + (735471/190083134 : ℝ) * s^31 + (-1144066/2756205443 : ℝ) * s^29 + (572033/24805848987 : ℝ) * s^27 + (-104006/206715408225 : ℝ) * s^25 + (2261/1240292449350 : ℝ) * s^23)
      (f := fun u => u ^ 22 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 47).const_mul (1/94 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-46/705 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (1771/10105 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-67298/248583 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (572033/2154386 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-6864396/39856141 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (1144066/15329285 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-326876/15329285 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (735471/190083134 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-1144066/2756205443 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (572033/24805848987 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-104006/206715408225 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (2261/1240292449350 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/96 : ℝ) * s^48 + (-3/47 : ℝ) * s^46 + (161/940 : ℝ) * s^44 + (-4807/18189 : ℝ) * s^42 + (1716099/6628880 : ℝ) * s^40 + (-180642/1077193 : ℝ) * s^38 + (4004231/55185426 : ℝ) * s^36 + (-317262/15329285 : ℝ) * s^34 + (735471/196214848 : ℝ) * s^32 + (-572033/1425623505 : ℝ) * s^30 + (245157/11024821772 : ℝ) * s^28 + (-52003/107492012277 : ℝ) * s^26 + (52003/29767018784400 : ℝ) * s^24)
      (f := fun u => u ^ 23 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 48).const_mul (1/96 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (-3/47 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (161/940 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-4807/18189 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (1716099/6628880 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-180642/1077193 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (4004231/55185426 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-317262/15329285 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (735471/196214848 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-572033/1425623505 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (245157/11024821772 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-52003/107492012277 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (52003/29767018784400 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
      (by unfold basis; fun_prop)]
    norm_num

set_option maxHeartbeats 0 in
theorem mono_moment_24 :
    ∫ u in (-1 : ℝ)..1, u ^ 24 * basis u / 2
      = 17592186044416 / 3184718076363246848503430625 := by
  rw [ftc (G := fun s : ℝ => (1/98 : ℝ) * s^49 + (-138/2209 : ℝ) * s^47 + (1771/10575 : ℝ) * s^45 + (-67298/260709 : ℝ) * s^43 + (1716099/6794602 : ℝ) * s^41 + (-2288132/14003509 : ℝ) * s^39 + (8008462/113436709 : ℝ) * s^37 + (-10786908/536524975 : ℝ) * s^35 + (22287/6131714 : ℝ) * s^33 + (-1144066/2946288577 : ℝ) * s^31 + (1716099/79929957847 : ℝ) * s^29 + (-104006/223252640883 : ℝ) * s^27 + (52003/31007311233750 : ℝ) * s^25)
    (f := fun u => u ^ 24 * basis u / 2)
    (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 49).const_mul (1/98 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (-138/2209 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (1771/10575 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-67298/260709 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (1716099/6794602 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-2288132/14003509 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (8008462/113436709 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-10786908/536524975 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (22287/6131714 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-1144066/2946288577 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (1716099/79929957847 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-104006/223252640883 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (52003/31007311233750 : ℝ))).congr_deriv (by simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring))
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

theorem moment_le (p : ℕ) (hp : p ≤ 23) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_24 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 24 * basis u / 2
      = 17592186044416 / 3184718076363246848503430625 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 24]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_24
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end QuattuorviginticLegendreCapLaw
