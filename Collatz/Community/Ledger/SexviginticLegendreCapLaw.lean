import Mathlib

/-!
# Sexvigintic Legendre cap law (abstract core)

Basis `B26` (a positive scalar multiple of the degree-26 Legendre
polynomial, leading coefficient 1): exact odd antiderivative `F` with
`F(1) = F(-1) = 0`, exact even second integral `R` with
`R(t) = (t^2-1)^2 * Q(t^2)`, `R(0) = 437/29171678408712`,
`R(1) = R(-1) = 0`, endpoint values
`B26(1) = B26(-1) = 8388608/61989816618513`, moment neutrality
`∫ (u-c)^p * B26 u / 2 = 0` for `p ≤ 25` and every centre `c`, and
the 26th moment `70368744177664/203665080313034137018039551957`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace SexviginticLegendreCapLaw
noncomputable def basis (u : ℝ) : ℝ := (1 : ℝ) * u^26 + (-325/51 : ℝ) * u^24 + (14950/833 : ℝ) * u^22 + (-164450/5593 : ℝ) * u^20 + (1562275/50337 : ℝ) * u^18 + (-312455/14147 : ℝ) * u^16 + (6249100/580027 : ℝ) * u^14 + (-6249100/1740081 : ℝ) * u^12 + (17185025/21460999 : ℝ) * u^10 + (-17185025/150226993 : ℝ) * u^8 + (624910/64382997 : ℝ) * u^6 + (-284050/665290969 : ℝ) * u^4 + (142025/19293438101 : ℝ) * u^2 + (-10925/520922828727 : ℝ)
noncomputable def F (t : ℝ) : ℝ := (1/54 : ℝ) * t^27 + (-13/102 : ℝ) * t^25 + (325/833 : ℝ) * t^23 + (-82225/117453 : ℝ) * t^21 + (82225/100674 : ℝ) * t^19 + (-312455/480998 : ℝ) * t^17 + (624910/1740081 : ℝ) * t^15 + (-240350/1740081 : ℝ) * t^13 + (1562275/42921998 : ℝ) * t^11 + (-17185025/2704085874 : ℝ) * t^9 + (312455/450680979 : ℝ) * t^7 + (-28405/665290969 : ℝ) * t^5 + (142025/115760628606 : ℝ) * t^3 + (-10925/1041845657454 : ℝ) * t^1
noncomputable def Rdef (t : ℝ) : ℝ := (1/1512 : ℝ) * t^28 + (-1/204 : ℝ) * t^26 + (325/19992 : ℝ) * t^24 + (-7475/234906 : ℝ) * t^22 + (16445/402696 : ℝ) * t^20 + (-312455/8657964 : ℝ) * t^18 + (312455/13920648 : ℝ) * t^16 + (-120175/12180567 : ℝ) * t^14 + (1562275/515063976 : ℝ) * t^12 + (-3437005/5408171748 : ℝ) * t^10 + (312455/3605447832 : ℝ) * t^8 + (-28405/3991745814 : ℝ) * t^6 + (142025/463042514424 : ℝ) * t^4 + (-10925/2083691314908 : ℝ) * t^2 + (437/29171678408712 : ℝ)
noncomputable def Qdef (s : ℝ) : ℝ := (1/1512 : ℝ) * s^12 + (-23/6426 : ℝ) * s^11 + (253/29988 : ℝ) * s^10 + (-24035/2114154 : ℝ) * s^9 + (4807/497448 : ℝ) * s^8 + (-4807/891261 : ℝ) * s^7 + (62491/31321458 : ℝ) * s^6 + (-52877/109625103 : ℝ) * s^5 + (264385/3605447832 : ℝ) * s^4 + (-52877/8112257622 : ℝ) * s^3 + (4807/16224515244 : ℝ) * s^2 + (-437/83826662094 : ℝ) * s^1 + (437/29171678408712 : ℝ) * s^0

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring
theorem basis_one : basis 1 = 8388608 / 61989816618513 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 8388608 / 61989816618513 := by unfold basis; norm_num
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_even (t : ℝ) : Rdef (-t) = Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 437 / 29171678408712 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t : ℝ) : Rdef t = (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring

theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-13/102 : ℝ) * s^25 + (325/833 : ℝ) * s^23 + (-82225/117453 : ℝ) * s^21 + (82225/100674 : ℝ) * s^19 + (-312455/480998 : ℝ) * s^17 + (624910/1740081 : ℝ) * s^15 + (-240350/1740081 : ℝ) * s^13 + (1562275/42921998 : ℝ) * s^11 + (-17185025/2704085874 : ℝ) * s^9 + (312455/450680979 : ℝ) * s^7 + (-28405/665290969 : ℝ) * s^5 + (142025/115760628606 : ℝ) * s^3 + (-10925/1041845657454 : ℝ) * s^1)
    (f := fun u => basis u / 2)
    (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-13/102 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (325/833 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-82225/117453 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (82225/100674 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-312455/480998 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (624910/1740081 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-240350/1740081 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (1562275/42921998 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-17185025/2704085874 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (312455/450680979 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-28405/665290969 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (142025/115760628606 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-10925/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold basis; fun_prop)]
  unfold F; ring

theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/1512 : ℝ) * s^28 + (-1/204 : ℝ) * s^26 + (325/19992 : ℝ) * s^24 + (-7475/234906 : ℝ) * s^22 + (16445/402696 : ℝ) * s^20 + (-312455/8657964 : ℝ) * s^18 + (312455/13920648 : ℝ) * s^16 + (-120175/12180567 : ℝ) * s^14 + (1562275/515063976 : ℝ) * s^12 + (-3437005/5408171748 : ℝ) * s^10 + (312455/3605447832 : ℝ) * s^8 + (-28405/3991745814 : ℝ) * s^6 + (142025/463042514424 : ℝ) * s^4 + (-10925/2083691314908 : ℝ) * s^2 + (437/29171678408712 : ℝ))
    (f := fun u => F u)
    (fun u => by unfold F; exact ((((((((((((((((((hasDerivAt_id u).pow 28).const_mul (1/1512 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-1/204 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (325/19992 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-7475/234906 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (16445/402696 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-312455/8657964 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (312455/13920648 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-120175/12180567 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (1562275/515063976 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-3437005/5408171748 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (312455/3605447832 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-28405/3991745814 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (142025/463042514424 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-10925/2083691314908 : ℝ))).add (hasDerivAt_const u (437/29171678408712 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring

set_option maxHeartbeats 0 in
theorem mono_moment_le (n : ℕ) (hn : n ≤ 25) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  interval_cases n
  · rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-13/102 : ℝ) * s^25 + (325/833 : ℝ) * s^23 + (-82225/117453 : ℝ) * s^21 + (82225/100674 : ℝ) * s^19 + (-312455/480998 : ℝ) * s^17 + (624910/1740081 : ℝ) * s^15 + (-240350/1740081 : ℝ) * s^13 + (1562275/42921998 : ℝ) * s^11 + (-17185025/2704085874 : ℝ) * s^9 + (312455/450680979 : ℝ) * s^7 + (-28405/665290969 : ℝ) * s^5 + (142025/115760628606 : ℝ) * s^3 + (-10925/1041845657454 : ℝ) * s^1)
      (f := fun u => u ^ 0 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-13/102 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (325/833 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-82225/117453 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (82225/100674 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-312455/480998 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (624910/1740081 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-240350/1740081 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (1562275/42921998 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-17185025/2704085874 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (312455/450680979 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-28405/665290969 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (142025/115760628606 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-10925/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/56 : ℝ) * s^28 + (-25/204 : ℝ) * s^26 + (7475/19992 : ℝ) * s^24 + (-7475/11186 : ℝ) * s^22 + (312455/402696 : ℝ) * s^20 + (-312455/509292 : ℝ) * s^18 + (1562275/4640216 : ℝ) * s^16 + (-1562275/12180567 : ℝ) * s^14 + (17185025/515063976 : ℝ) * s^12 + (-3437005/600907972 : ℝ) * s^10 + (312455/515063976 : ℝ) * s^8 + (-142025/3991745814 : ℝ) * s^6 + (142025/154347504808 : ℝ) * s^4 + (-10925/2083691314908 : ℝ) * s^2)
      (f := fun u => u ^ 1 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 28).const_mul (1/56 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-25/204 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (7475/19992 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-7475/11186 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (312455/402696 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-312455/509292 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1562275/4640216 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-1562275/12180567 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (17185025/515063976 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-3437005/600907972 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (312455/515063976 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-142025/3991745814 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (142025/154347504808 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (-10925/2083691314908 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/58 : ℝ) * s^29 + (-325/2754 : ℝ) * s^27 + (299/833 : ℝ) * s^25 + (-3575/5593 : ℝ) * s^23 + (1562275/2114154 : ℝ) * s^21 + (-16445/28294 : ℝ) * s^19 + (3124550/9860459 : ℝ) * s^17 + (-624910/5220243 : ℝ) * s^15 + (1321925/42921998 : ℝ) * s^13 + (-1562275/300453986 : ℝ) * s^11 + (312455/579446973 : ℝ) * s^9 + (-142025/4657036783 : ℝ) * s^7 + (28405/38586876202 : ℝ) * s^5 + (-10925/3125536972362 : ℝ) * s^3)
      (f := fun u => u ^ 2 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 29).const_mul (1/58 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-325/2754 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (299/833 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-3575/5593 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (1562275/2114154 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-16445/28294 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (3124550/9860459 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-624910/5220243 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (1321925/42921998 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-1562275/300453986 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (312455/579446973 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-142025/4657036783 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (28405/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (-10925/3125536972362 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/60 : ℝ) * s^30 + (-325/2856 : ℝ) * s^28 + (575/1666 : ℝ) * s^26 + (-82225/134232 : ℝ) * s^24 + (142025/201348 : ℝ) * s^22 + (-62491/113176 : ℝ) * s^20 + (1562275/5220243 : ℝ) * s^18 + (-1562275/13920648 : ℝ) * s^16 + (17185025/600907972 : ℝ) * s^14 + (-17185025/3605447832 : ℝ) * s^12 + (62491/128765994 : ℝ) * s^10 + (-142025/5322327752 : ℝ) * s^8 + (142025/231521257212 : ℝ) * s^6 + (-10925/4167382629816 : ℝ) * s^4)
      (f := fun u => u ^ 3 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 30).const_mul (1/60 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-325/2856 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (575/1666 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-82225/134232 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (142025/201348 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-62491/113176 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (1562275/5220243 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1562275/13920648 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (17185025/600907972 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-17185025/3605447832 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (62491/128765994 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-142025/5322327752 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (142025/231521257212 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-10925/4167382629816 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/62 : ℝ) * s^31 + (-325/2958 : ℝ) * s^29 + (7475/22491 : ℝ) * s^27 + (-3289/5593 : ℝ) * s^25 + (67925/100674 : ℝ) * s^23 + (-312455/594174 : ℝ) * s^21 + (164450/580027 : ℝ) * s^19 + (-3124550/29581377 : ℝ) * s^17 + (3437005/128765994 : ℝ) * s^15 + (-1321925/300453986 : ℝ) * s^13 + (28405/64382997 : ℝ) * s^11 + (-142025/5987618721 : ℝ) * s^9 + (142025/270108133414 : ℝ) * s^7 + (-2185/1041845657454 : ℝ) * s^5)
      (f := fun u => u ^ 4 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 31).const_mul (1/62 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-325/2958 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (7475/22491 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-3289/5593 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (67925/100674 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-312455/594174 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (164450/580027 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-3124550/29581377 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (3437005/128765994 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-1321925/300453986 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (28405/64382997 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-142025/5987618721 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (142025/270108133414 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-2185/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/64 : ℝ) * s^32 + (-65/612 : ℝ) * s^30 + (7475/23324 : ℝ) * s^28 + (-6325/11186 : ℝ) * s^26 + (1562275/2416176 : ℝ) * s^24 + (-28405/56588 : ℝ) * s^22 + (312455/1160054 : ℝ) * s^20 + (-1562275/15660729 : ℝ) * s^18 + (17185025/686751968 : ℝ) * s^16 + (-17185025/4206355804 : ℝ) * s^14 + (312455/772595964 : ℝ) * s^12 + (-28405/1330581938 : ℝ) * s^10 + (142025/308695009616 : ℝ) * s^8 + (-10925/6251073944724 : ℝ) * s^6)
      (f := fun u => u ^ 5 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 32).const_mul (1/64 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-65/612 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (7475/23324 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-6325/11186 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1562275/2416176 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-28405/56588 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (312455/1160054 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-1562275/15660729 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (17185025/686751968 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-17185025/4206355804 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (312455/772595964 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-28405/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (142025/308695009616 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-10925/6251073944724 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/66 : ℝ) * s^33 + (-325/3162 : ℝ) * s^31 + (7475/24157 : ℝ) * s^29 + (-82225/151011 : ℝ) * s^27 + (62491/100674 : ℝ) * s^25 + (-13585/28294 : ℝ) * s^23 + (3124550/12180567 : ℝ) * s^21 + (-164450/1740081 : ℝ) * s^19 + (17185025/729673966 : ℝ) * s^17 + (-3437005/901361958 : ℝ) * s^15 + (24035/64382997 : ℝ) * s^13 + (-142025/7318200659 : ℝ) * s^11 + (142025/347281885818 : ℝ) * s^9 + (-10925/7292919602178 : ℝ) * s^7)
      (f := fun u => u ^ 6 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 33).const_mul (1/66 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-325/3162 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (7475/24157 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-82225/151011 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (62491/100674 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-13585/28294 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (3124550/12180567 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-164450/1740081 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (17185025/729673966 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-3437005/901361958 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (24035/64382997 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-142025/7318200659 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (142025/347281885818 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-10925/7292919602178 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/68 : ℝ) * s^34 + (-325/3264 : ℝ) * s^32 + (1495/4998 : ℝ) * s^30 + (-82225/156604 : ℝ) * s^28 + (120175/201348 : ℝ) * s^26 + (-312455/679056 : ℝ) * s^24 + (142025/580027 : ℝ) * s^22 + (-312455/3480162 : ℝ) * s^20 + (17185025/772595964 : ℝ) * s^18 + (-17185025/4807263776 : ℝ) * s^16 + (312455/901361958 : ℝ) * s^14 + (-142025/7983491628 : ℝ) * s^12 + (28405/77173752404 : ℝ) * s^10 + (-10925/8334765259632 : ℝ) * s^8)
      (f := fun u => u ^ 7 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 34).const_mul (1/68 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-325/3264 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (1495/4998 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-82225/156604 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (120175/201348 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-312455/679056 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (142025/580027 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-312455/3480162 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (17185025/772595964 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-17185025/4807263776 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (312455/901361958 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-142025/7983491628 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (28405/77173752404 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-10925/8334765259632 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/70 : ℝ) * s^35 + (-325/3366 : ℝ) * s^33 + (7475/25823 : ℝ) * s^31 + (-82225/162197 : ℝ) * s^29 + (1562275/2718198 : ℝ) * s^27 + (-62491/141470 : ℝ) * s^25 + (135850/580027 : ℝ) * s^23 + (-3124550/36541701 : ℝ) * s^21 + (904475/42921998 : ℝ) * s^19 + (-17185025/5107717762 : ℝ) * s^17 + (62491/193148991 : ℝ) * s^15 + (-10925/665290969 : ℝ) * s^13 + (142025/424455638222 : ℝ) * s^11 + (-10925/9376610917086 : ℝ) * s^9)
      (f := fun u => u ^ 8 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 35).const_mul (1/70 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-325/3366 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (7475/25823 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-82225/162197 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (1562275/2718198 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-62491/141470 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (135850/580027 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-3124550/36541701 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (904475/42921998 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-17185025/5107717762 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (62491/193148991 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-10925/665290969 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (142025/424455638222 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-10925/9376610917086 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/72 : ℝ) * s^36 + (-325/3468 : ℝ) * s^34 + (7475/26656 : ℝ) * s^32 + (-16445/33558 : ℝ) * s^30 + (1562275/2818872 : ℝ) * s^28 + (-24035/56588 : ℝ) * s^26 + (1562275/6960324 : ℝ) * s^24 + (-142025/1740081 : ℝ) * s^22 + (3437005/171687992 : ℝ) * s^20 + (-17185025/5408171748 : ℝ) * s^18 + (312455/1030127952 : ℝ) * s^16 + (-142025/9314073566 : ℝ) * s^14 + (142025/463042514424 : ℝ) * s^12 + (-2185/2083691314908 : ℝ) * s^10)
      (f := fun u => u ^ 9 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 36).const_mul (1/72 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-325/3468 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (7475/26656 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-16445/33558 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (1562275/2818872 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-24035/56588 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (1562275/6960324 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-142025/1740081 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (3437005/171687992 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-17185025/5408171748 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (312455/1030127952 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-142025/9314073566 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (142025/463042514424 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-2185/2083691314908 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/74 : ℝ) * s^37 + (-65/714 : ℝ) * s^35 + (7475/27489 : ℝ) * s^33 + (-82225/173383 : ℝ) * s^31 + (1562275/2919546 : ℝ) * s^29 + (-312455/763938 : ℝ) * s^27 + (124982/580027 : ℝ) * s^25 + (-135850/1740081 : ℝ) * s^23 + (17185025/901361958 : ℝ) * s^21 + (-904475/300453986 : ℝ) * s^19 + (312455/1094510949 : ℝ) * s^17 + (-28405/1995872907 : ℝ) * s^15 + (10925/38586876202 : ℝ) * s^13 + (-10925/11460302231994 : ℝ) * s^11)
      (f := fun u => u ^ 10 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 37).const_mul (1/74 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-65/714 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (7475/27489 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-82225/173383 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (1562275/2919546 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-312455/763938 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (124982/580027 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-135850/1740081 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (17185025/901361958 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-904475/300453986 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (312455/1094510949 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-28405/1995872907 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (10925/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-10925/11460302231994 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/76 : ℝ) * s^38 + (-325/3672 : ℝ) * s^36 + (7475/28322 : ℝ) * s^34 + (-82225/178976 : ℝ) * s^32 + (312455/604044 : ℝ) * s^30 + (-312455/792232 : ℝ) * s^28 + (120175/580027 : ℝ) * s^26 + (-1562275/20880972 : ℝ) * s^24 + (1562275/85843996 : ℝ) * s^22 + (-3437005/1201815944 : ℝ) * s^20 + (312455/1158893946 : ℝ) * s^18 + (-142025/10644655504 : ℝ) * s^16 + (142025/540216266828 : ℝ) * s^14 + (-10925/12502147889448 : ℝ) * s^12)
      (f := fun u => u ^ 11 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 38).const_mul (1/76 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-325/3672 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (7475/28322 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-82225/178976 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (312455/604044 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-312455/792232 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (120175/580027 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-1562275/20880972 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (1562275/85843996 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-3437005/1201815944 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (312455/1158893946 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-142025/10644655504 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (142025/540216266828 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-10925/12502147889448 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/78 : ℝ) * s^39 + (-325/3774 : ℝ) * s^37 + (1495/5831 : ℝ) * s^35 + (-7475/16779 : ℝ) * s^33 + (1562275/3120894 : ℝ) * s^31 + (-312455/820526 : ℝ) * s^29 + (3124550/15660729 : ℝ) * s^27 + (-124982/1740081 : ℝ) * s^25 + (747175/42921998 : ℝ) * s^23 + (-17185025/6309533706 : ℝ) * s^21 + (16445/64382997 : ℝ) * s^19 + (-142025/11309946473 : ℝ) * s^17 + (28405/115760628606 : ℝ) * s^15 + (-10925/13543993546902 : ℝ) * s^13)
      (f := fun u => u ^ 12 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 39).const_mul (1/78 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-325/3774 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (1495/5831 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-7475/16779 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (1562275/3120894 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-312455/820526 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (3124550/15660729 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-124982/1740081 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (747175/42921998 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-17185025/6309533706 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (16445/64382997 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-142025/11309946473 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (28405/115760628606 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-10925/13543993546902 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/80 : ℝ) * s^40 + (-325/3876 : ℝ) * s^38 + (7475/29988 : ℝ) * s^36 + (-82225/190162 : ℝ) * s^34 + (1562275/3221568 : ℝ) * s^32 + (-62491/169764 : ℝ) * s^30 + (1562275/8120378 : ℝ) * s^28 + (-120175/1740081 : ℝ) * s^26 + (17185025/1030127952 : ℝ) * s^24 + (-1562275/600907972 : ℝ) * s^22 + (62491/257531988 : ℝ) * s^20 + (-142025/11975237442 : ℝ) * s^18 + (142025/617390019232 : ℝ) * s^16 + (-10925/14585839204356 : ℝ) * s^14)
      (f := fun u => u ^ 13 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 40).const_mul (1/80 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-325/3876 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (7475/29988 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-82225/190162 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (1562275/3221568 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-62491/169764 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (1562275/8120378 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-120175/1740081 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (17185025/1030127952 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-1562275/600907972 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (62491/257531988 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-142025/11975237442 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (142025/617390019232 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-10925/14585839204356 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/82 : ℝ) * s^41 + (-25/306 : ℝ) * s^39 + (7475/30821 : ℝ) * s^37 + (-16445/39151 : ℝ) * s^35 + (142025/302022 : ℝ) * s^33 + (-312455/877114 : ℝ) * s^31 + (3124550/16820783 : ℝ) * s^29 + (-3124550/46982187 : ℝ) * s^27 + (687401/42921998 : ℝ) * s^25 + (-747175/300453986 : ℝ) * s^23 + (312455/1352042937 : ℝ) * s^21 + (-7475/665290969 : ℝ) * s^19 + (142025/655976895434 : ℝ) * s^17 + (-2185/3125536972362 : ℝ) * s^15)
      (f := fun u => u ^ 14 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 41).const_mul (1/82 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-25/306 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (7475/30821 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-16445/39151 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (142025/302022 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-312455/877114 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (3124550/16820783 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-3124550/46982187 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (687401/42921998 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-747175/300453986 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (312455/1352042937 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-7475/665290969 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (142025/655976895434 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-2185/3125536972362 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/84 : ℝ) * s^42 + (-65/816 : ℝ) * s^40 + (7475/31654 : ℝ) * s^38 + (-82225/201348 : ℝ) * s^36 + (1562275/3422916 : ℝ) * s^34 + (-312455/905408 : ℝ) * s^32 + (312455/1740081 : ℝ) * s^30 + (-1562275/24361134 : ℝ) * s^28 + (1321925/85843996 : ℝ) * s^26 + (-17185025/7210895664 : ℝ) * s^24 + (28405/128765994 : ℝ) * s^22 + (-28405/2661163876 : ℝ) * s^20 + (142025/694563771636 : ℝ) * s^18 + (-10925/16669530519264 : ℝ) * s^16)
      (f := fun u => u ^ 15 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 42).const_mul (1/84 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-65/816 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (7475/31654 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-82225/201348 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (1562275/3422916 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-312455/905408 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (312455/1740081 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-1562275/24361134 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (1321925/85843996 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-17185025/7210895664 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (28405/128765994 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-28405/2661163876 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (142025/694563771636 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-10925/16669530519264 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/86 : ℝ) * s^43 + (-325/4182 : ℝ) * s^41 + (575/2499 : ℝ) * s^39 + (-82225/206941 : ℝ) * s^37 + (312455/704718 : ℝ) * s^35 + (-28405/84882 : ℝ) * s^33 + (3124550/17980837 : ℝ) * s^31 + (-3124550/50462349 : ℝ) * s^29 + (17185025/1158893946 : ℝ) * s^27 + (-687401/300453986 : ℝ) * s^25 + (13585/64382997 : ℝ) * s^23 + (-142025/13971110349 : ℝ) * s^21 + (7475/38586876202 : ℝ) * s^19 + (-10925/17711376176718 : ℝ) * s^17)
      (f := fun u => u ^ 16 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 43).const_mul (1/86 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-325/4182 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (575/2499 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-82225/206941 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (312455/704718 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-28405/84882 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (3124550/17980837 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-3124550/50462349 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (17185025/1158893946 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-687401/300453986 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (13585/64382997 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-142025/13971110349 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (7475/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-10925/17711376176718 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/88 : ℝ) * s^44 + (-325/4284 : ℝ) * s^42 + (1495/6664 : ℝ) * s^40 + (-82225/212534 : ℝ) * s^38 + (1562275/3624264 : ℝ) * s^36 + (-312455/961996 : ℝ) * s^34 + (1562275/9280432 : ℝ) * s^32 + (-312455/5220243 : ℝ) * s^30 + (17185025/1201815944 : ℝ) * s^28 + (-1321925/600907972 : ℝ) * s^26 + (312455/1545191928 : ℝ) * s^24 + (-142025/14636401318 : ℝ) * s^22 + (28405/154347504808 : ℝ) * s^20 + (-10925/18753221834172 : ℝ) * s^18)
      (f := fun u => u ^ 17 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/88 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-325/4284 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (1495/6664 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-82225/212534 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (1562275/3624264 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-312455/961996 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (1562275/9280432 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-312455/5220243 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (17185025/1201815944 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-1321925/600907972 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (312455/1545191928 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-142025/14636401318 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (28405/154347504808 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-10925/18753221834172 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/90 : ℝ) * s^45 + (-325/4386 : ℝ) * s^43 + (7475/34153 : ℝ) * s^41 + (-6325/16779 : ℝ) * s^39 + (1562275/3724938 : ℝ) * s^37 + (-62491/198058 : ℝ) * s^35 + (284050/1740081 : ℝ) * s^33 + (-3124550/53942511 : ℝ) * s^31 + (17185025/1244737942 : ℝ) * s^29 + (-17185025/8112257622 : ℝ) * s^27 + (62491/321914985 : ℝ) * s^25 + (-6175/665290969 : ℝ) * s^23 + (142025/810324400242 : ℝ) * s^21 + (-575/1041845657454 : ℝ) * s^19)
      (f := fun u => u ^ 18 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/90 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-325/4386 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (7475/34153 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-6325/16779 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (1562275/3724938 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-62491/198058 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (284050/1740081 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-3124550/53942511 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (17185025/1244737942 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-17185025/8112257622 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (62491/321914985 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-6175/665290969 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (142025/810324400242 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-575/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/92 : ℝ) * s^46 + (-325/4488 : ℝ) * s^44 + (7475/34986 : ℝ) * s^42 + (-16445/44744 : ℝ) * s^40 + (82225/201348 : ℝ) * s^38 + (-312455/1018584 : ℝ) * s^36 + (1562275/9860459 : ℝ) * s^34 + (-1562275/27841296 : ℝ) * s^32 + (3437005/257531988 : ℝ) * s^30 + (-17185025/8412711608 : ℝ) * s^28 + (24035/128765994 : ℝ) * s^26 + (-142025/15966983256 : ℝ) * s^24 + (142025/848911276444 : ℝ) * s^22 + (-2185/4167382629816 : ℝ) * s^20)
      (f := fun u => u ^ 19 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 46).const_mul (1/92 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-325/4488 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (7475/34986 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-16445/44744 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (82225/201348 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-312455/1018584 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (1562275/9860459 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-1562275/27841296 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (3437005/257531988 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-17185025/8412711608 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (24035/128765994 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-142025/15966983256 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (142025/848911276444 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-2185/4167382629816 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/94 : ℝ) * s^47 + (-65/918 : ℝ) * s^45 + (7475/35819 : ℝ) * s^43 + (-82225/229313 : ℝ) * s^41 + (120175/302022 : ℝ) * s^39 + (-312455/1046878 : ℝ) * s^37 + (624910/4060189 : ℝ) * s^35 + (-284050/5220243 : ℝ) * s^33 + (17185025/1330581938 : ℝ) * s^31 + (-17185025/8713165594 : ℝ) * s^29 + (312455/1738340919 : ℝ) * s^27 + (-5681/665290969 : ℝ) * s^25 + (6175/38586876202 : ℝ) * s^23 + (-10925/21878758806534 : ℝ) * s^21)
      (f := fun u => u ^ 20 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 47).const_mul (1/94 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-65/918 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (7475/35819 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-82225/229313 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (120175/302022 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-312455/1046878 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (624910/4060189 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-284050/5220243 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (17185025/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-17185025/8713165594 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (312455/1738340919 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-5681/665290969 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (6175/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-10925/21878758806534 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/96 : ℝ) * s^48 + (-325/4692 : ℝ) * s^46 + (7475/36652 : ℝ) * s^44 + (-82225/234906 : ℝ) * s^42 + (312455/805392 : ℝ) * s^40 + (-16445/56588 : ℝ) * s^38 + (1562275/10440486 : ℝ) * s^36 + (-1562275/29581377 : ℝ) * s^34 + (17185025/1373503936 : ℝ) * s^32 + (-3437005/1802723916 : ℝ) * s^30 + (312455/1802723916 : ℝ) * s^28 + (-10925/1330581938 : ℝ) * s^26 + (142025/926085028848 : ℝ) * s^24 + (-10925/22920604463988 : ℝ) * s^22)
      (f := fun u => u ^ 21 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 48).const_mul (1/96 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (-325/4692 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (7475/36652 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-82225/234906 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (312455/805392 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-16445/56588 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (1562275/10440486 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-1562275/29581377 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (17185025/1373503936 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-3437005/1802723916 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (312455/1802723916 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-10925/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (142025/926085028848 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-10925/22920604463988 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/98 : ℝ) * s^49 + (-325/4794 : ℝ) * s^47 + (1495/7497 : ℝ) * s^45 + (-82225/240499 : ℝ) * s^43 + (1562275/4127634 : ℝ) * s^41 + (-24035/84882 : ℝ) * s^39 + (3124550/21460999 : ℝ) * s^37 + (-624910/12180567 : ℝ) * s^35 + (1562275/128765994 : ℝ) * s^33 + (-17185025/9314073566 : ℝ) * s^31 + (312455/1867106913 : ℝ) * s^29 + (-142025/17962856163 : ℝ) * s^27 + (5681/38586876202 : ℝ) * s^25 + (-475/1041845657454 : ℝ) * s^23)
      (f := fun u => u ^ 22 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 49).const_mul (1/98 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (-325/4794 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (1495/7497 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-82225/240499 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (1562275/4127634 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-24035/84882 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (3124550/21460999 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-624910/12180567 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (1562275/128765994 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-17185025/9314073566 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (312455/1867106913 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-142025/17962856163 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (5681/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-475/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/100 : ℝ) * s^50 + (-325/4896 : ℝ) * s^48 + (325/1666 : ℝ) * s^46 + (-7475/22372 : ℝ) * s^44 + (1562275/4228308 : ℝ) * s^42 + (-62491/226352 : ℝ) * s^40 + (82225/580027 : ℝ) * s^38 + (-1562275/31321458 : ℝ) * s^36 + (17185025/1459347932 : ℝ) * s^34 + (-17185025/9614527552 : ℝ) * s^32 + (62491/386297982 : ℝ) * s^30 + (-142025/18628147132 : ℝ) * s^28 + (10925/77173752404 : ℝ) * s^26 + (-10925/25004295778896 : ℝ) * s^24)
      (f := fun u => u ^ 23 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 50).const_mul (1/100 : ℝ))).add (((hasDerivAt_id u).pow 48).const_mul (-325/4896 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (325/1666 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-7475/22372 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (1562275/4228308 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-62491/226352 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (82225/580027 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-1562275/31321458 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (17185025/1459347932 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-17185025/9614527552 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (62491/386297982 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-142025/18628147132 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (10925/77173752404 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-10925/25004295778896 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/102 : ℝ) * s^51 + (-325/4998 : ℝ) * s^49 + (7475/39151 : ℝ) * s^47 + (-16445/50337 : ℝ) * s^45 + (1562275/4328982 : ℝ) * s^43 + (-312455/1160054 : ℝ) * s^41 + (240350/1740081 : ℝ) * s^39 + (-3124550/64382997 : ℝ) * s^37 + (3437005/300453986 : ℝ) * s^35 + (-1562275/901361958 : ℝ) * s^33 + (312455/1995872907 : ℝ) * s^31 + (-142025/19293438101 : ℝ) * s^29 + (142025/1041845657454 : ℝ) * s^27 + (-437/1041845657454 : ℝ) * s^25)
      (f := fun u => u ^ 24 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 51).const_mul (1/102 : ℝ))).add (((hasDerivAt_id u).pow 49).const_mul (-325/4998 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (7475/39151 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-16445/50337 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (1562275/4328982 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-312455/1160054 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (240350/1740081 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-3124550/64382997 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (3437005/300453986 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-1562275/901361958 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (312455/1995872907 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-142025/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (142025/1041845657454 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-437/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/104 : ℝ) * s^52 + (-13/204 : ℝ) * s^50 + (7475/39984 : ℝ) * s^48 + (-3575/11186 : ℝ) * s^46 + (142025/402696 : ℝ) * s^44 + (-312455/1188348 : ℝ) * s^42 + (312455/2320108 : ℝ) * s^40 + (-82225/1740081 : ℝ) * s^38 + (17185025/1545191928 : ℝ) * s^36 + (-17185025/10215435524 : ℝ) * s^34 + (312455/2060255904 : ℝ) * s^32 + (-28405/3991745814 : ℝ) * s^30 + (142025/1080432533656 : ℝ) * s^28 + (-10925/27087987093804 : ℝ) * s^26)
      (f := fun u => u ^ 25 * basis u / 2)
      (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 52).const_mul (1/104 : ℝ))).add (((hasDerivAt_id u).pow 50).const_mul (-13/204 : ℝ))).add (((hasDerivAt_id u).pow 48).const_mul (7475/39984 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (-3575/11186 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (142025/402696 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-312455/1188348 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (312455/2320108 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-82225/1740081 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (17185025/1545191928 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-17185025/10215435524 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (312455/2060255904 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-28405/3991745814 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (142025/1080432533656 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-10925/27087987093804 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num

set_option maxHeartbeats 0 in
theorem mono_moment_26 :
    ∫ u in (-1 : ℝ)..1, u ^ 26 * basis u / 2
      = 70368744177664 / 203665080313034137018039551957 := by
  rw [ftc (G := fun s : ℝ => (1/106 : ℝ) * s^53 + (-325/5202 : ℝ) * s^51 + (7475/40817 : ℝ) * s^49 + (-82225/262871 : ℝ) * s^47 + (312455/906066 : ℝ) * s^45 + (-312455/1216642 : ℝ) * s^43 + (3124550/23781107 : ℝ) * s^41 + (-240350/5220243 : ℝ) * s^39 + (17185025/1588113926 : ℝ) * s^37 + (-3437005/2103177902 : ℝ) * s^35 + (28405/193148991 : ℝ) * s^33 + (-142025/20624020039 : ℝ) * s^31 + (142025/1119019409858 : ℝ) * s^29 + (-10925/28129832751258 : ℝ) * s^27)
    (f := fun u => u ^ 26 * basis u / 2)
    (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 53).const_mul (1/106 : ℝ))).add (((hasDerivAt_id u).pow 51).const_mul (-325/5202 : ℝ))).add (((hasDerivAt_id u).pow 49).const_mul (7475/40817 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (-82225/262871 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (312455/906066 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-312455/1216642 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (3124550/23781107 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-240350/5220243 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (17185025/1588113926 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-3437005/2103177902 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (28405/193148991 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-142025/20624020039 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (142025/1119019409858 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-10925/28129832751258 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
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

theorem moment_le (p : ℕ) (hp : p ≤ 25) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_26 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 26 * basis u / 2
      = 70368744177664 / 203665080313034137018039551957 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 26]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_26
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end SexviginticLegendreCapLaw
