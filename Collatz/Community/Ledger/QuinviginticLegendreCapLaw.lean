import Mathlib

/-!
# Quinvigintic Legendre cap law (abstract core)

Basis `B25` (a positive scalar multiple of the degree-25 Legendre
polynomial): exact even antiderivative `F` with `F(1) = F(-1) = 0`,
exact odd second integral `R` with `R(t) = t * (t^2-1)^2 * Q(t^2)`,
`R(0) = R(1) = R(-1) = 0`, endpoint value
`B25(1) = 4194304/15801325804719`, moment neutrality
`∫ (u-c)^p * B25 u / 2 = 0` for `p ≤ 24` and every centre `c`, and
the 25th moment `17592186044416/12733776756530806199056117011`.
Exact algebra only, per the part's stated scope: no sign-region/root
claim, no endpoint-max bound claim, no census identification, no
gamma/persistence claim.
-/

open intervalIntegral

namespace QuinviginticLegendreCapLaw
noncomputable def basis (u : ℝ) : ℝ := (1 : ℝ) * u^25 + (-300/49 : ℝ) * u^23 + (37950/2303 : ℝ) * u^21 + (-25300/987 : ℝ) * u^19 + (360525/14147 : ℝ) * u^17 + (-9806280/580027 : ℝ) * u^15 + (8171900/1077193 : ℝ) * u^13 + (-49031400/21460999 : ℝ) * u^11 + (67418175/150226993 : ℝ) * u^9 + (-8171900/150226993 : ℝ) * u^7 + (2451570/665290969 : ℝ) * u^5 + (-2228700/19293438101 : ℝ) * u^3 + (185725/173640942909 : ℝ) * u^1
noncomputable def F (t : ℝ) : ℝ := (1/52 : ℝ) * t^26 + (-25/196 : ℝ) * t^24 + (1725/4606 : ℝ) * t^22 + (-1265/1974 : ℝ) * t^20 + (120175/169764 : ℝ) * t^18 + (-1225785/2320108 : ℝ) * t^16 + (2042975/7540351 : ℝ) * t^14 + (-2042975/21460999 : ℝ) * t^12 + (13483635/600907972 : ℝ) * t^10 + (-2042975/600907972 : ℝ) * t^8 + (408595/1330581938 : ℝ) * t^6 + (-557175/38586876202 : ℝ) * t^4 + (185725/694563771636 : ℝ) * t^2 + (-7429/9029329031268 : ℝ)
noncomputable def Rdef (t : ℝ) : ℝ := (1/1404 : ℝ) * t^27 + (-1/196 : ℝ) * t^25 + (75/4606 : ℝ) * t^23 + (-1265/41454 : ℝ) * t^21 + (6325/169764 : ℝ) * t^19 + (-72105/2320108 : ℝ) * t^17 + (408595/22621053 : ℝ) * t^15 + (-2042975/278992987 : ℝ) * t^13 + (1225785/600907972 : ℝ) * t^11 + (-2042975/5408171748 : ℝ) * t^9 + (408595/9314073566 : ℝ) * t^7 + (-111435/38586876202 : ℝ) * t^5 + (185725/2083691314908 : ℝ) * t^3 + (-7429/9029329031268 : ℝ) * t^1
noncomputable def Qdef (s : ℝ) : ℝ := (1/1404 : ℝ) * s^11 + (-253/68796 : ℝ) * s^10 + (1265/153972 : ℝ) * s^9 + (-4807/461916 : ℝ) * s^8 + (81719/9931194 : ℝ) * s^7 + (-81719/19389474 : ℝ) * s^6 + (81719/58168422 : ℝ) * s^5 + (-4494545/15065621298 : ℝ) * s^4 + (898909/23435410908 : ℝ) * s^3 + (-81719/30131242596 : ℝ) * s^2 + (81719/934068520476 : ℝ) * s^1 + (-7429/9029329031268 : ℝ) * s^0

theorem ftc {G f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u, HasDerivAt G (f u) u) (hc : Continuous f) :
    ∫ u in a..b, f u = G b - G a :=
  integral_eq_sub_of_hasDerivAt (fun u _ => h u) (hc.intervalIntegrable a b)

theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring
theorem basis_one : basis 1 = 4194304 / 15801325804719 := by unfold basis; norm_num
theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem Rdef_odd (t : ℝ) : Rdef (-t) = -Rdef t := by unfold Rdef; ring
theorem Rdef_zero : Rdef 0 = 0 := by unfold Rdef; norm_num
theorem Rdef_one : Rdef 1 = 0 := by unfold Rdef; norm_num
theorem Rdef_neg_one : Rdef (-1) = 0 := by unfold Rdef; norm_num
theorem Rdef_factor (t : ℝ) : Rdef t = t * (t ^ 2 - 1) ^ 2 * Qdef (t ^ 2) := by
  unfold Rdef Qdef; ring

theorem integral_basis_half (t : ℝ) : ∫ u in (-1 : ℝ)..t, basis u / 2 = F t := by
  rw [ftc (G := fun s : ℝ => (1/52 : ℝ) * s^26 + (-25/196 : ℝ) * s^24 + (1725/4606 : ℝ) * s^22 + (-1265/1974 : ℝ) * s^20 + (120175/169764 : ℝ) * s^18 + (-1225785/2320108 : ℝ) * s^16 + (2042975/7540351 : ℝ) * s^14 + (-2042975/21460999 : ℝ) * s^12 + (13483635/600907972 : ℝ) * s^10 + (-2042975/600907972 : ℝ) * s^8 + (408595/1330581938 : ℝ) * s^6 + (-557175/38586876202 : ℝ) * s^4 + (185725/694563771636 : ℝ) * s^2 + (-7429/9029329031268 : ℝ))
    (f := fun u => basis u / 2)
    (fun u => by unfold basis; exact (((((((((((((((((hasDerivAt_id u).pow 26).const_mul (1/52 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-25/196 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (1725/4606 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1265/1974 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (120175/169764 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1225785/2320108 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (2042975/7540351 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-2042975/21460999 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (13483635/600907972 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-2042975/600907972 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (408595/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-557175/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (185725/694563771636 : ℝ))).add (hasDerivAt_const u (-7429/9029329031268 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold basis; fun_prop)]
  unfold F; ring

theorem integral_F (t : ℝ) : ∫ u in (-1 : ℝ)..t, F u = Rdef t := by
  rw [ftc (G := fun s : ℝ => (1/1404 : ℝ) * s^27 + (-1/196 : ℝ) * s^25 + (75/4606 : ℝ) * s^23 + (-1265/41454 : ℝ) * s^21 + (6325/169764 : ℝ) * s^19 + (-72105/2320108 : ℝ) * s^17 + (408595/22621053 : ℝ) * s^15 + (-2042975/278992987 : ℝ) * s^13 + (1225785/600907972 : ℝ) * s^11 + (-2042975/5408171748 : ℝ) * s^9 + (408595/9314073566 : ℝ) * s^7 + (-111435/38586876202 : ℝ) * s^5 + (185725/2083691314908 : ℝ) * s^3 + (-7429/9029329031268 : ℝ) * s^1)
    (f := fun u => F u)
    (fun u => by unfold F; exact (((((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/1404 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-1/196 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (75/4606 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-1265/41454 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (6325/169764 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-72105/2320108 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (408595/22621053 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-2042975/278992987 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (1225785/600907972 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-2042975/5408171748 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (408595/9314073566 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-111435/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (185725/2083691314908 : ℝ))).add (((hasDerivAt_id u).pow 1).const_mul (-7429/9029329031268 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
    (by unfold F; fun_prop)]
  unfold Rdef; ring

set_option maxHeartbeats 0 in
theorem mono_moment_le (n : ℕ) (hn : n ≤ 24) :
    ∫ u in (-1 : ℝ)..1, u ^ n * basis u / 2 = 0 := by
  interval_cases n
  · rw [ftc (G := fun s : ℝ => (1/52 : ℝ) * s^26 + (-25/196 : ℝ) * s^24 + (1725/4606 : ℝ) * s^22 + (-1265/1974 : ℝ) * s^20 + (120175/169764 : ℝ) * s^18 + (-1225785/2320108 : ℝ) * s^16 + (2042975/7540351 : ℝ) * s^14 + (-2042975/21460999 : ℝ) * s^12 + (13483635/600907972 : ℝ) * s^10 + (-2042975/600907972 : ℝ) * s^8 + (408595/1330581938 : ℝ) * s^6 + (-557175/38586876202 : ℝ) * s^4 + (185725/694563771636 : ℝ) * s^2)
      (f := fun u => u ^ 0 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 26).const_mul (1/52 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-25/196 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (1725/4606 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1265/1974 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (120175/169764 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-1225785/2320108 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (2042975/7540351 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-2042975/21460999 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (13483635/600907972 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-2042975/600907972 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (408595/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (-557175/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 2).const_mul (185725/694563771636 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/54 : ℝ) * s^27 + (-6/49 : ℝ) * s^25 + (825/2303 : ℝ) * s^23 + (-12650/20727 : ℝ) * s^21 + (18975/28294 : ℝ) * s^19 + (-288420/580027 : ℝ) * s^17 + (817190/3231579 : ℝ) * s^15 + (-24515700/278992987 : ℝ) * s^13 + (6128925/300453986 : ℝ) * s^11 + (-4085950/1352042937 : ℝ) * s^9 + (1225785/4657036783 : ℝ) * s^7 + (-222870/19293438101 : ℝ) * s^5 + (185725/1041845657454 : ℝ) * s^3)
      (f := fun u => u ^ 1 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 27).const_mul (1/54 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-6/49 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (825/2303 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-12650/20727 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (18975/28294 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-288420/580027 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (817190/3231579 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-24515700/278992987 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (6128925/300453986 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-4085950/1352042937 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (1225785/4657036783 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (-222870/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 3).const_mul (185725/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/56 : ℝ) * s^28 + (-75/637 : ℝ) * s^26 + (6325/18424 : ℝ) * s^24 + (-575/987 : ℝ) * s^22 + (72105/113176 : ℝ) * s^20 + (-817190/1740081 : ℝ) * s^18 + (2042975/8617544 : ℝ) * s^16 + (-12257850/150226993 : ℝ) * s^14 + (22472725/1201815944 : ℝ) * s^12 + (-408595/150226993 : ℝ) * s^10 + (1225785/5322327752 : ℝ) * s^8 + (-185725/19293438101 : ℝ) * s^6 + (185725/1389127543272 : ℝ) * s^4)
      (f := fun u => u ^ 2 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 28).const_mul (1/56 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-75/637 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (6325/18424 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-575/987 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (72105/113176 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-817190/1740081 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (2042975/8617544 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-12257850/150226993 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (22472725/1201815944 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-408595/150226993 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (1225785/5322327752 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (-185725/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 4).const_mul (185725/1389127543272 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/58 : ℝ) * s^29 + (-50/441 : ℝ) * s^27 + (759/2303 : ℝ) * s^25 + (-550/987 : ℝ) * s^23 + (120175/198058 : ℝ) * s^21 + (-258060/580027 : ℝ) * s^19 + (240350/1077193 : ℝ) * s^17 + (-1634380/21460999 : ℝ) * s^15 + (67418175/3905901818 : ℝ) * s^13 + (-371450/150226993 : ℝ) * s^11 + (408595/1995872907 : ℝ) * s^9 + (-1114350/135054066707 : ℝ) * s^7 + (37145/347281885818 : ℝ) * s^5)
      (f := fun u => u ^ 3 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 29).const_mul (1/58 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-50/441 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (759/2303 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-550/987 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (120175/198058 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-258060/580027 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (240350/1077193 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-1634380/21460999 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (67418175/3905901818 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-371450/150226993 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (408595/1995872907 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (-1114350/135054066707 : ℝ))).add (((hasDerivAt_id u).pow 5).const_mul (37145/347281885818 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/60 : ℝ) * s^30 + (-75/686 : ℝ) * s^28 + (18975/59878 : ℝ) * s^26 + (-6325/11844 : ℝ) * s^24 + (32775/56588 : ℝ) * s^22 + (-245157/580027 : ℝ) * s^20 + (2042975/9694737 : ℝ) * s^18 + (-6128925/85843996 : ℝ) * s^16 + (67418175/4206355804 : ℝ) * s^14 + (-2042975/901361958 : ℝ) * s^12 + (245157/1330581938 : ℝ) * s^10 + (-557175/77173752404 : ℝ) * s^8 + (185725/2083691314908 : ℝ) * s^6)
      (f := fun u => u ^ 4 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 30).const_mul (1/60 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-75/686 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (18975/59878 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-6325/11844 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (32775/56588 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-245157/580027 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (2042975/9694737 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-6128925/85843996 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (67418175/4206355804 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-2042975/901361958 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (245157/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (-557175/77173752404 : ℝ))).add (((hasDerivAt_id u).pow 6).const_mul (185725/2083691314908 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/62 : ℝ) * s^31 + (-150/1421 : ℝ) * s^29 + (6325/20727 : ℝ) * s^27 + (-506/987 : ℝ) * s^25 + (15675/28294 : ℝ) * s^23 + (-1634380/4060189 : ℝ) * s^21 + (215050/1077193 : ℝ) * s^19 + (-1442100/21460999 : ℝ) * s^17 + (4494545/300453986 : ℝ) * s^15 + (-4085950/1952950909 : ℝ) * s^13 + (111435/665290969 : ℝ) * s^11 + (-371450/57880314303 : ℝ) * s^9 + (185725/2430973200726 : ℝ) * s^7)
      (f := fun u => u ^ 5 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 31).const_mul (1/62 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-150/1421 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (6325/20727 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-506/987 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (15675/28294 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-1634380/4060189 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (215050/1077193 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-1442100/21460999 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (4494545/300453986 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-4085950/1952950909 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (111435/665290969 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (-371450/57880314303 : ℝ))).add (((hasDerivAt_id u).pow 7).const_mul (185725/2430973200726 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/64 : ℝ) * s^32 + (-5/49 : ℝ) * s^30 + (18975/64484 : ℝ) * s^28 + (-6325/12831 : ℝ) * s^26 + (120175/226352 : ℝ) * s^24 + (-222870/580027 : ℝ) * s^22 + (408595/2154386 : ℝ) * s^20 + (-4085950/64382997 : ℝ) * s^18 + (67418175/4807263776 : ℝ) * s^16 + (-2042975/1051588951 : ℝ) * s^14 + (408595/2661163876 : ℝ) * s^12 + (-111435/19293438101 : ℝ) * s^10 + (185725/2778255086544 : ℝ) * s^8)
      (f := fun u => u ^ 6 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 32).const_mul (1/64 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-5/49 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (18975/64484 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-6325/12831 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (120175/226352 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-222870/580027 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (408595/2154386 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-4085950/64382997 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (67418175/4807263776 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-2042975/1051588951 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (408595/2661163876 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (-111435/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 8).const_mul (185725/2778255086544 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/66 : ℝ) * s^33 + (-150/1519 : ℝ) * s^31 + (18975/66787 : ℝ) * s^29 + (-12650/26649 : ℝ) * s^27 + (14421/28294 : ℝ) * s^25 + (-213180/580027 : ℝ) * s^23 + (4085950/22621053 : ℝ) * s^21 + (-1290300/21460999 : ℝ) * s^19 + (3965775/300453986 : ℝ) * s^17 + (-817190/450680979 : ℝ) * s^15 + (1225785/8648782597 : ℝ) * s^13 + (-1114350/212227819111 : ℝ) * s^11 + (185725/3125536972362 : ℝ) * s^9)
      (f := fun u => u ^ 7 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 33).const_mul (1/66 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-150/1519 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (18975/66787 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-12650/26649 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (14421/28294 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-213180/580027 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (4085950/22621053 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-1290300/21460999 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (3965775/300453986 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-817190/450680979 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (1225785/8648782597 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (-1114350/212227819111 : ℝ))).add (((hasDerivAt_id u).pow 9).const_mul (185725/3125536972362 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/68 : ℝ) * s^34 + (-75/784 : ℝ) * s^32 + (1265/4606 : ℝ) * s^30 + (-6325/13818 : ℝ) * s^28 + (360525/735644 : ℝ) * s^26 + (-408595/1160054 : ℝ) * s^24 + (185725/1077193 : ℝ) * s^22 + (-1225785/21460999 : ℝ) * s^20 + (22472725/1802723916 : ℝ) * s^18 + (-2042975/1201815944 : ℝ) * s^16 + (1225785/9314073566 : ℝ) * s^14 + (-185725/38586876202 : ℝ) * s^12 + (37145/694563771636 : ℝ) * s^10)
      (f := fun u => u ^ 8 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 34).const_mul (1/68 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-75/784 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (1265/4606 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-6325/13818 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (360525/735644 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-408595/1160054 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (185725/1077193 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-1225785/21460999 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (22472725/1802723916 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-2042975/1201815944 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (1225785/9314073566 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (-185725/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 10).const_mul (37145/694563771636 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/70 : ℝ) * s^35 + (-50/539 : ℝ) * s^33 + (18975/71393 : ℝ) * s^31 + (-12650/28623 : ℝ) * s^29 + (120175/254646 : ℝ) * s^27 + (-980628/2900135 : ℝ) * s^25 + (177650/1077193 : ℝ) * s^23 + (-8171900/150226993 : ℝ) * s^21 + (3548325/300453986 : ℝ) * s^19 + (-240350/150226993 : ℝ) * s^17 + (81719/665290969 : ℝ) * s^15 + (-1114350/250814695313 : ℝ) * s^13 + (185725/3820100743998 : ℝ) * s^11)
      (f := fun u => u ^ 9 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 35).const_mul (1/70 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-50/539 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (18975/71393 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-12650/28623 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (120175/254646 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-980628/2900135 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (177650/1077193 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-8171900/150226993 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (3548325/300453986 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-240350/150226993 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (81719/665290969 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (-1114350/250814695313 : ℝ))).add (((hasDerivAt_id u).pow 11).const_mul (185725/3820100743998 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/72 : ℝ) * s^36 + (-75/833 : ℝ) * s^34 + (18975/73696 : ℝ) * s^32 + (-1265/2961 : ℝ) * s^30 + (360525/792232 : ℝ) * s^28 + (-2451570/7540351 : ℝ) * s^26 + (2042975/12926316 : ℝ) * s^24 + (-1114350/21460999 : ℝ) * s^22 + (13483635/1201815944 : ℝ) * s^20 + (-2042975/1352042937 : ℝ) * s^18 + (1225785/10644655504 : ℝ) * s^16 + (-557175/135054066707 : ℝ) * s^14 + (185725/4167382629816 : ℝ) * s^12)
      (f := fun u => u ^ 10 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 36).const_mul (1/72 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-75/833 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (18975/73696 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-1265/2961 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (360525/792232 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-2451570/7540351 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (2042975/12926316 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-1114350/21460999 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (13483635/1201815944 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-2042975/1352042937 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (1225785/10644655504 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (-557175/135054066707 : ℝ))).add (((hasDerivAt_id u).pow 12).const_mul (185725/4167382629816 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/74 : ℝ) * s^37 + (-30/343 : ℝ) * s^35 + (575/2303 : ℝ) * s^33 + (-12650/30597 : ℝ) * s^31 + (360525/820526 : ℝ) * s^29 + (-1634380/5220243 : ℝ) * s^27 + (163438/1077193 : ℝ) * s^25 + (-1065900/21460999 : ℝ) * s^23 + (22472725/2103177902 : ℝ) * s^21 + (-215050/150226993 : ℝ) * s^19 + (72105/665290969 : ℝ) * s^17 + (-74290/19293438101 : ℝ) * s^15 + (185725/4514664515634 : ℝ) * s^13)
      (f := fun u => u ^ 11 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 37).const_mul (1/74 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-30/343 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (575/2303 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-12650/30597 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (360525/820526 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-1634380/5220243 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (163438/1077193 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-1065900/21460999 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (22472725/2103177902 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-215050/150226993 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (72105/665290969 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (-74290/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 13).const_mul (185725/4514664515634 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/76 : ℝ) * s^38 + (-25/294 : ℝ) * s^36 + (18975/78302 : ℝ) * s^34 + (-6325/15792 : ℝ) * s^32 + (24035/56588 : ℝ) * s^30 + (-1225785/4060189 : ℝ) * s^28 + (2042975/14003509 : ℝ) * s^26 + (-2042975/42921998 : ℝ) * s^24 + (6128925/600907972 : ℝ) * s^22 + (-408595/300453986 : ℝ) * s^20 + (408595/3991745814 : ℝ) * s^18 + (-557175/154347504808 : ℝ) * s^16 + (185725/4861946401452 : ℝ) * s^14)
      (f := fun u => u ^ 12 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 38).const_mul (1/76 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-25/294 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (18975/78302 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-6325/15792 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (24035/56588 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-1225785/4060189 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (2042975/14003509 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-2042975/42921998 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (6128925/600907972 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-408595/300453986 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (408595/3991745814 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (-557175/154347504808 : ℝ))).add (((hasDerivAt_id u).pow 14).const_mul (185725/4861946401452 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/78 : ℝ) * s^39 + (-150/1813 : ℝ) * s^37 + (3795/16121 : ℝ) * s^35 + (-1150/2961 : ℝ) * s^33 + (360525/877114 : ℝ) * s^31 + (-4903140/16820783 : ℝ) * s^29 + (4085950/29084211 : ℝ) * s^27 + (-980628/21460999 : ℝ) * s^25 + (2931225/300453986 : ℝ) * s^23 + (-4085950/3154766853 : ℝ) * s^21 + (64515/665290969 : ℝ) * s^19 + (-65550/19293438101 : ℝ) * s^17 + (37145/1041845657454 : ℝ) * s^15)
      (f := fun u => u ^ 13 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 39).const_mul (1/78 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-150/1813 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (3795/16121 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-1150/2961 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (360525/877114 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-4903140/16820783 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (4085950/29084211 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-980628/21460999 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (2931225/300453986 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-4085950/3154766853 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (64515/665290969 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (-65550/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 15).const_mul (37145/1041845657454 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/80 : ℝ) * s^40 + (-75/931 : ℝ) * s^38 + (6325/27636 : ℝ) * s^36 + (-6325/16779 : ℝ) * s^34 + (360525/905408 : ℝ) * s^32 + (-163438/580027 : ℝ) * s^30 + (2042975/15080702 : ℝ) * s^28 + (-12257850/278992987 : ℝ) * s^26 + (22472725/2403631888 : ℝ) * s^24 + (-185725/150226993 : ℝ) * s^22 + (245157/2661163876 : ℝ) * s^20 + (-185725/57880314303 : ℝ) * s^18 + (185725/5556510173088 : ℝ) * s^16)
      (f := fun u => u ^ 14 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 40).const_mul (1/80 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-75/931 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (6325/27636 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-6325/16779 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (360525/905408 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-163438/580027 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (2042975/15080702 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-12257850/278992987 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (22472725/2403631888 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-185725/150226993 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (245157/2661163876 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (-185725/57880314303 : ℝ))).add (((hasDerivAt_id u).pow 16).const_mul (185725/5556510173088 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/82 : ℝ) * s^41 + (-50/637 : ℝ) * s^39 + (18975/85211 : ℝ) * s^37 + (-2530/6909 : ℝ) * s^35 + (10925/28294 : ℝ) * s^33 + (-4903140/17980837 : ℝ) * s^31 + (4085950/31238597 : ℝ) * s^29 + (-8171900/193148991 : ℝ) * s^27 + (2696727/300453986 : ℝ) * s^25 + (-177650/150226993 : ℝ) * s^23 + (408595/4657036783 : ℝ) * s^21 + (-58650/19293438101 : ℝ) * s^19 + (10925/347281885818 : ℝ) * s^17)
      (f := fun u => u ^ 15 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 41).const_mul (1/82 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-50/637 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (18975/85211 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-2530/6909 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (10925/28294 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-4903140/17980837 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (4085950/31238597 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-8171900/193148991 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (2696727/300453986 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-177650/150226993 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (408595/4657036783 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (-58650/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 17).const_mul (10925/347281885818 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/84 : ℝ) * s^42 + (-15/196 : ℝ) * s^40 + (18975/87514 : ℝ) * s^38 + (-6325/17766 : ℝ) * s^36 + (360525/961996 : ℝ) * s^34 + (-1225785/4640216 : ℝ) * s^32 + (408595/3231579 : ℝ) * s^30 + (-6128925/150226993 : ℝ) * s^28 + (67418175/7811803636 : ℝ) * s^26 + (-2042975/1802723916 : ℝ) * s^24 + (111435/1330581938 : ℝ) * s^22 + (-111435/38586876202 : ℝ) * s^20 + (185725/6251073944724 : ℝ) * s^18)
      (f := fun u => u ^ 16 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 42).const_mul (1/84 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-15/196 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (18975/87514 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-6325/17766 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (360525/961996 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-1225785/4640216 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (408595/3231579 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-6128925/150226993 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (67418175/7811803636 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-2042975/1802723916 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (111435/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (-111435/38586876202 : ℝ))).add (((hasDerivAt_id u).pow 18).const_mul (185725/6251073944724 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/86 : ℝ) * s^43 + (-150/2009 : ℝ) * s^41 + (6325/29939 : ℝ) * s^39 + (-12650/36519 : ℝ) * s^37 + (72105/198058 : ℝ) * s^35 + (-148580/580027 : ℝ) * s^33 + (4085950/33392983 : ℝ) * s^31 + (-24515700/622368971 : ℝ) * s^29 + (22472725/2704085874 : ℝ) * s^27 + (-163438/150226993 : ℝ) * s^25 + (53295/665290969 : ℝ) * s^23 + (-371450/135054066707 : ℝ) * s^21 + (9775/347281885818 : ℝ) * s^19)
      (f := fun u => u ^ 17 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 43).const_mul (1/86 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-150/2009 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (6325/29939 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-12650/36519 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (72105/198058 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-148580/580027 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (4085950/33392983 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-24515700/622368971 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (22472725/2704085874 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-163438/150226993 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (53295/665290969 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (-371450/135054066707 : ℝ))).add (((hasDerivAt_id u).pow 19).const_mul (9775/347281885818 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/88 : ℝ) * s^44 + (-25/343 : ℝ) * s^42 + (3795/18424 : ℝ) * s^40 + (-6325/18753 : ℝ) * s^38 + (120175/339528 : ℝ) * s^36 + (-144210/580027 : ℝ) * s^34 + (2042975/17235088 : ℝ) * s^32 + (-817190/21460999 : ℝ) * s^30 + (67418175/8412711608 : ℝ) * s^28 + (-2042975/1952950909 : ℝ) * s^26 + (408595/5322327752 : ℝ) * s^24 + (-557175/212227819111 : ℝ) * s^22 + (37145/1389127543272 : ℝ) * s^20)
      (f := fun u => u ^ 18 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 44).const_mul (1/88 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-25/343 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (3795/18424 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-6325/18753 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (120175/339528 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-144210/580027 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (2042975/17235088 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-817190/21460999 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (67418175/8412711608 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-2042975/1952950909 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (408595/5322327752 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (-557175/212227819111 : ℝ))).add (((hasDerivAt_id u).pow 20).const_mul (37145/1389127543272 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/90 : ℝ) * s^45 + (-150/2107 : ℝ) * s^43 + (18975/94423 : ℝ) * s^41 + (-12650/38493 : ℝ) * s^39 + (360525/1046878 : ℝ) * s^37 + (-980628/4060189 : ℝ) * s^35 + (371450/3231579 : ℝ) * s^33 + (-24515700/665290969 : ℝ) * s^31 + (67418175/8713165594 : ℝ) * s^29 + (-4085950/4056128811 : ℝ) * s^27 + (245157/3326454845 : ℝ) * s^25 + (-48450/19293438101 : ℝ) * s^23 + (185725/7292919602178 : ℝ) * s^21)
      (f := fun u => u ^ 19 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 45).const_mul (1/90 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-150/2107 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (18975/94423 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-12650/38493 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (360525/1046878 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-980628/4060189 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (371450/3231579 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-24515700/665290969 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (67418175/8713165594 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-4085950/4056128811 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (245157/3326454845 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (-48450/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 21).const_mul (185725/7292919602178 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/92 : ℝ) * s^46 + (-75/1078 : ℝ) * s^44 + (6325/32242 : ℝ) * s^42 + (-1265/3948 : ℝ) * s^40 + (18975/56588 : ℝ) * s^38 + (-408595/1740081 : ℝ) * s^36 + (120175/1077193 : ℝ) * s^34 + (-6128925/171687992 : ℝ) * s^32 + (4494545/600907972 : ℝ) * s^30 + (-2042975/2103177902 : ℝ) * s^28 + (1225785/17297565194 : ℝ) * s^26 + (-185725/77173752404 : ℝ) * s^24 + (185725/7640201487996 : ℝ) * s^22)
      (f := fun u => u ^ 20 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 46).const_mul (1/92 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-75/1078 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (6325/32242 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-1265/3948 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (18975/56588 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-408595/1740081 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (120175/1077193 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-6128925/171687992 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (4494545/600907972 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-2042975/2103177902 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (1225785/17297565194 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (-185725/77173752404 : ℝ))).add (((hasDerivAt_id u).pow 22).const_mul (185725/7640201487996 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/94 : ℝ) * s^47 + (-10/147 : ℝ) * s^45 + (18975/99029 : ℝ) * s^43 + (-12650/40467 : ℝ) * s^41 + (120175/367822 : ℝ) * s^39 + (-4903140/21460999 : ℝ) * s^37 + (817190/7540351 : ℝ) * s^35 + (-742900/21460999 : ℝ) * s^33 + (67418175/9314073566 : ℝ) * s^31 + (-4085950/4356582797 : ℝ) * s^29 + (408595/5987618721 : ℝ) * s^27 + (-44574/19293438101 : ℝ) * s^25 + (8075/347281885818 : ℝ) * s^23)
      (f := fun u => u ^ 21 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 47).const_mul (1/94 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-10/147 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (18975/99029 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-12650/40467 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (120175/367822 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-4903140/21460999 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (817190/7540351 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-742900/21460999 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (67418175/9314073566 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-4085950/4356582797 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (408595/5987618721 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (-44574/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 23).const_mul (8075/347281885818 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/96 : ℝ) * s^48 + (-75/1127 : ℝ) * s^46 + (1725/9212 : ℝ) * s^44 + (-6325/20727 : ℝ) * s^42 + (72105/226352 : ℝ) * s^40 + (-129030/580027 : ℝ) * s^38 + (2042975/19389474 : ℝ) * s^36 + (-721050/21460999 : ℝ) * s^34 + (67418175/9614527552 : ℝ) * s^32 + (-408595/450680979 : ℝ) * s^30 + (1225785/18628147132 : ℝ) * s^28 + (-557175/250814695313 : ℝ) * s^26 + (185725/8334765259632 : ℝ) * s^24)
      (f := fun u => u ^ 22 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 48).const_mul (1/96 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (-75/1127 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (1725/9212 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (-6325/20727 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (72105/226352 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (-129030/580027 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (2042975/19389474 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (-721050/21460999 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (67418175/9614527552 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (-408595/450680979 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (1225785/18628147132 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (-557175/250814695313 : ℝ))).add (((hasDerivAt_id u).pow 24).const_mul (185725/8334765259632 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/98 : ℝ) * s^49 + (-150/2303 : ℝ) * s^47 + (1265/6909 : ℝ) * s^45 + (-12650/42441 : ℝ) * s^43 + (360525/1160054 : ℝ) * s^41 + (-1634380/7540351 : ℝ) * s^39 + (4085950/39856141 : ℝ) * s^37 + (-4903140/150226993 : ℝ) * s^35 + (2042975/300453986 : ℝ) * s^33 + (-4085950/4657036783 : ℝ) * s^31 + (1225785/19293438101 : ℝ) * s^29 + (-371450/173640942909 : ℝ) * s^27 + (7429/347281885818 : ℝ) * s^25)
      (f := fun u => u ^ 23 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 49).const_mul (1/98 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (-150/2303 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (1265/6909 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (-12650/42441 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (360525/1160054 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (-1634380/7540351 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (4085950/39856141 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (-4903140/150226993 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (2042975/300453986 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (-4085950/4657036783 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (1225785/19293438101 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (-371450/173640942909 : ℝ))).add (((hasDerivAt_id u).pow 25).const_mul (7429/347281885818 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num
  · rw [ftc (G := fun s : ℝ => (1/100 : ℝ) * s^50 + (-25/392 : ℝ) * s^48 + (825/4606 : ℝ) * s^46 + (-575/1974 : ℝ) * s^44 + (120175/396116 : ℝ) * s^42 + (-245157/1160054 : ℝ) * s^40 + (107525/1077193 : ℝ) * s^38 + (-2042975/64382997 : ℝ) * s^36 + (3965775/600907972 : ℝ) * s^34 + (-2042975/2403631888 : ℝ) * s^32 + (81719/1330581938 : ℝ) * s^30 + (-557175/270108133414 : ℝ) * s^28 + (185725/9029329031268 : ℝ) * s^26)
      (f := fun u => u ^ 24 * basis u / 2)
      (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 50).const_mul (1/100 : ℝ))).add (((hasDerivAt_id u).pow 48).const_mul (-25/392 : ℝ))).add (((hasDerivAt_id u).pow 46).const_mul (825/4606 : ℝ))).add (((hasDerivAt_id u).pow 44).const_mul (-575/1974 : ℝ))).add (((hasDerivAt_id u).pow 42).const_mul (120175/396116 : ℝ))).add (((hasDerivAt_id u).pow 40).const_mul (-245157/1160054 : ℝ))).add (((hasDerivAt_id u).pow 38).const_mul (107525/1077193 : ℝ))).add (((hasDerivAt_id u).pow 36).const_mul (-2042975/64382997 : ℝ))).add (((hasDerivAt_id u).pow 34).const_mul (3965775/600907972 : ℝ))).add (((hasDerivAt_id u).pow 32).const_mul (-2042975/2403631888 : ℝ))).add (((hasDerivAt_id u).pow 30).const_mul (81719/1330581938 : ℝ))).add (((hasDerivAt_id u).pow 28).const_mul (-557175/270108133414 : ℝ))).add (((hasDerivAt_id u).pow 26).const_mul (185725/9029329031268 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
      (by unfold basis; fun_prop)]
    norm_num

set_option maxHeartbeats 0 in
theorem mono_moment_25 :
    ∫ u in (-1 : ℝ)..1, u ^ 25 * basis u / 2
      = 17592186044416 / 12733776756530806199056117011 := by
  rw [ftc (G := fun s : ℝ => (1/102 : ℝ) * s^51 + (-150/2401 : ℝ) * s^49 + (18975/108241 : ℝ) * s^47 + (-2530/8883 : ℝ) * s^45 + (360525/1216642 : ℝ) * s^43 + (-4903140/23781107 : ℝ) * s^41 + (4085950/42010527 : ℝ) * s^39 + (-24515700/794056963 : ℝ) * s^37 + (13483635/2103177902 : ℝ) * s^35 + (-371450/450680979 : ℝ) * s^33 + (1225785/20624020039 : ℝ) * s^31 + (-1114350/559509704929 : ℝ) * s^29 + (185725/9376610917086 : ℝ) * s^27)
    (f := fun u => u ^ 25 * basis u / 2)
    (fun u => by unfold basis; exact ((((((((((((((((hasDerivAt_id u).pow 51).const_mul (1/102 : ℝ))).add (((hasDerivAt_id u).pow 49).const_mul (-150/2401 : ℝ))).add (((hasDerivAt_id u).pow 47).const_mul (18975/108241 : ℝ))).add (((hasDerivAt_id u).pow 45).const_mul (-2530/8883 : ℝ))).add (((hasDerivAt_id u).pow 43).const_mul (360525/1216642 : ℝ))).add (((hasDerivAt_id u).pow 41).const_mul (-4903140/23781107 : ℝ))).add (((hasDerivAt_id u).pow 39).const_mul (4085950/42010527 : ℝ))).add (((hasDerivAt_id u).pow 37).const_mul (-24515700/794056963 : ℝ))).add (((hasDerivAt_id u).pow 35).const_mul (13483635/2103177902 : ℝ))).add (((hasDerivAt_id u).pow 33).const_mul (-371450/450680979 : ℝ))).add (((hasDerivAt_id u).pow 31).const_mul (1225785/20624020039 : ℝ))).add (((hasDerivAt_id u).pow 29).const_mul (-1114350/559509704929 : ℝ))).add (((hasDerivAt_id u).pow 27).const_mul (185725/9376610917086 : ℝ))).congr_deriv (by simp only [id_eq]; ring))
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

theorem moment_le (p : ℕ) (hp : p ≤ 24) (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ p * basis u / 2 = 0 := by
  rw [moment_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [mono_moment_le i (by omega), mul_zero]

theorem moment_25 (c : ℝ) :
    ∫ u in (-1 : ℝ)..1, (u - c) ^ 25 * basis u / 2
      = 17592186044416 / 12733776756530806199056117011 := by
  rw [moment_sum]
  rw [Finset.sum_eq_single 25]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    exact mono_moment_25
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [mono_moment_le i (by omega), mul_zero]
  · simp

end QuinviginticLegendreCapLaw
