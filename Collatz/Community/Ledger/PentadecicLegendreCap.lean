import Mathlib

/-!
Pentadecic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace PentadecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441

def F (t : ℝ) : ℝ :=
  1/32*t^16 - 15/116*t^14 + 455/2088*t^12 - 1001/5220*t^10 + 1001/10672*t^8 - 1001/40020*t^6 + 1001/304152*t^4 - 143/861764*t^2 + 143/103411680

def R (t : ℝ) : ℝ :=
  1/544*t^17 - 1/116*t^15 + 35/2088*t^13 - 91/5220*t^11 + 1001/96048*t^9 - 143/40020*t^7 + 1001/1520760*t^5 - 143/2585292*t^3 + 143/103411680*t

def D (y : ℝ) : ℝ := 570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429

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
theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem basis_one : basis 1 = 2048 / 9694845 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -2048 / 9694845 := by unfold basis; norm_num
theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-15)).div_const (116))).add ((((hasDerivAt_id x).pow 12).const_mul (455)).div_const (2088))).add ((((hasDerivAt_id x).pow 10).const_mul (-1001)).div_const (5220))).add ((((hasDerivAt_id x).pow 8).const_mul (1001)).div_const (10672))).add ((((hasDerivAt_id x).pow 6).const_mul (-1001)).div_const (40020))).add ((((hasDerivAt_id x).pow 4).const_mul (1001)).div_const (304152))).add ((((hasDerivAt_id x).pow 2).const_mul (-143)).div_const (861764))).add (hasDerivAt_const x (143/103411680)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := (((((((((((hasDerivAt_id x).pow 17).div_const (544)).add ((((hasDerivAt_id x).pow 15).const_mul (-1)).div_const (116))).add ((((hasDerivAt_id x).pow 13).const_mul (35)).div_const (2088))).add ((((hasDerivAt_id x).pow 11).const_mul (-91)).div_const (5220))).add ((((hasDerivAt_id x).pow 9).const_mul (1001)).div_const (96048))).add ((((hasDerivAt_id x).pow 7).const_mul (-143)).div_const (40020))).add ((((hasDerivAt_id x).pow 5).const_mul (1001)).div_const (1520760))).add ((((hasDerivAt_id x).pow 3).const_mul (-143)).div_const (2585292))).add ((((hasDerivAt_id x).pow 1).const_mul (143)).div_const (103411680)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

theorem integral_basis_half (t : ℝ) :
    ∫ u in (-1)..t, basis u / 2 = F t := by
  rw [integral_eq_of_deriv hasDerivAt_F (by unfold basis; fun_prop), F_neg_one, sub_zero]

theorem integral_F (t : ℝ) : ∫ u in (-1)..t, F u = R t := by
  rw [integral_eq_of_deriv hasDerivAt_R (by unfold F; fun_prop), R_neg_one, sub_zero]

set_option maxHeartbeats 1600000 in
theorem R_factor (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 *
      (570285 * (t^2)^6 - 1533870 * (t^2)^5 + 1562275 * (t^2)^4
        - 749892 * (t^2)^3 + 171171 * (t^2)^2 - 16302 * (t^2) + 429) / 310235040 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 310235040 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.041162, 0.157979, 0.331519, 0.533666, 0.731688, 0.893641. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    0 < D (411/10000 : ℝ) ∧ D (412/10000 : ℝ) < 0 ∧
    D (1579/10000 : ℝ) < 0 ∧ 0 < D (1580/10000 : ℝ) ∧
    0 < D (3315/10000 : ℝ) ∧ D (3316/10000 : ℝ) < 0 ∧
    D (5336/10000 : ℝ) < 0 ∧ 0 < D (5337/10000 : ℝ) ∧
    0 < D (7316/10000 : ℝ) ∧ D (7317/10000 : ℝ) < 0 ∧
    D (8936/10000 : ℝ) < 0 ∧ 0 < D (8937/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_pos_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (411/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (411/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by
    have ha := ha'
    have hb := hb'
    have hid : (143000000000000000000000000 * (y - (0))^0 * ((411/10000) - y)^6 + 634662600000000000000000000 * (y - (0))^1 * ((411/10000) - y)^5 + 1124694254970000000000000000 * (y - (0))^2 * ((411/10000) - y)^4 + 994796886485116000000000000 * (y - (0))^3 * ((411/10000) - y)^3 + 439337077307284942500000000 * (y - (0))^4 * ((411/10000) - y)^2 + 77687552998074669542100000 * (y - (0))^5 * ((411/10000) - y)^1 + 116623472019103530616295 * (y - (0))^6 * ((411/10000) - y)^0) / 1606681068897987 = 570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval2 {y : ℝ} (ha : (103/2500 : ℝ) < y) (hb : y < (1579/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (103/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1579/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429)) := by
    have ha := ha'
    have hb := hb'
    have hid : (211149906557004735426560 * (y - (103/2500))^0 * ((1579/10000) - y)^6 + 654887646339995322079365120 * (y - (103/2500))^1 * ((1579/10000) - y)^5 + 1999981649292822065715897600 * (y - (103/2500))^2 * ((1579/10000) - y)^4 + 2278015469632440013029625600 * (y - (103/2500))^3 * ((1579/10000) - y)^3 + 1146016534833407105958296400 * (y - (103/2500))^4 * ((1579/10000) - y)^2 + 214890920038855838756216520 * (y - (103/2500))^5 * ((1579/10000) - y)^1 + 144189300360684867321515 * (y - (103/2500))^6 * ((1579/10000) - y)^0) / 2525952248690238369 = -(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval3 {y : ℝ} (ha : (79/500 : ℝ) < y) (hb : y < (663/2000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (79/500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (663/2000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by
    have ha := ha'
    have hb := hb'
    have hid : (2505903200167874560 * (y - (79/500))^0 * ((663/2000) - y)^6 + 20367523979860985108480 * (y - (79/500))^1 * ((663/2000) - y)^5 + 91312710673800833401600 * (y - (79/500))^2 * ((663/2000) - y)^4 + 128045800888232842118400 * (y - (79/500))^3 * ((663/2000) - y)^3 + 72610879796483339828400 * (y - (79/500))^4 * ((663/2000) - y)^2 + 14518795854023787195480 * (y - (79/500))^5 * ((663/2000) - y)^1 + 1587462483222557565 * (y - (79/500))^6 * ((663/2000) - y)^0) / 1745729089577929 = 570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval4 {y : ℝ} (ha : (829/2500 : ℝ) < y) (hb : y < (667/1250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (829/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (667/1250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429)) := by
    have ha := ha'
    have hb := hb'
    have hid : (5169077267224675303 * (y - (829/2500))^0 * ((667/1250) - y)^6 + 12919017798585683763028 * (y - (829/2500))^1 * ((667/1250) - y)^5 + 64444622603235586429220 * (y - (829/2500))^2 * ((667/1250) - y)^4 + 107938462691759603160160 * (y - (829/2500))^3 * ((667/1250) - y)^3 + 69533782408275259621520 * (y - (829/2500))^4 * ((667/1250) - y)^2 + 15022776304187598722368 * (y - (829/2500))^5 * ((667/1250) - y)^1 + 4904521112654653888 * (y - (829/2500))^6 * ((667/1250) - y)^0) / 3317250470628125 = -(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval5 {y : ℝ} (ha : (5337/10000 : ℝ) < y) (hb : y < (1829/2500 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (5337/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1829/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by
    have ha := ha'
    have hb := hb'
    have hid : (51594773460518708297565 * (y - (5337/10000))^0 * ((1829/2500) - y)^6 + 301249971688611872325974520 * (y - (5337/10000))^1 * ((1829/2500) - y)^5 + 1613132161364159066816228400 * (y - (5337/10000))^2 * ((1829/2500) - y)^4 + 3054316265653908055751481600 * (y - (5337/10000))^3 * ((1829/2500) - y)^3 + 2351248258236258223707001600 * (y - (5337/10000))^4 * ((1829/2500) - y)^2 + 574862457610589181336811520 * (y - (5337/10000))^5 * ((1829/2500) - y)^1 + 255052024805217949634560 * (y - (5337/10000))^6 * ((1829/2500) - y)^0) / 60072369859936554121 = 570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval6 {y : ℝ} (ha : (7317/10000 : ℝ) < y) (hb : y < (1117/1250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (7317/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1117/1250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429)) := by
    have ha := ha'
    have hb := hb'
    have hid : (34788482714919950681835 * (y - (7317/10000))^0 * ((1117/1250) - y)^6 + 469674904236071665100740080 * (y - (7317/10000))^1 * ((1117/1250) - y)^5 + 2694747051122992371811041600 * (y - (7317/10000))^2 * ((1117/1250) - y)^4 + 5749603970238185466061670400 * (y - (7317/10000))^3 * ((1117/1250) - y)^3 + 5412117999310283795937382400 * (y - (7317/10000))^4 * ((1117/1250) - y)^2 + 1898373124488992320667975680 * (y - (7317/10000))^5 * ((1117/1250) - y)^1 + 482098620965780412170240 * (y - (7317/10000))^6 * ((1117/1250) - y)^0) / 18008647301423996281 = -(570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval7 {y : ℝ} (ha : (8937/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (8937/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429) := by
    have ha := ha'
    have hb := hb'
    have hid : (690228221432791909589565 * (y - (8937/10000))^0 * ((1) - y)^6 + 1251977934442667094628800000 * (y - (8937/10000))^1 * ((1) - y)^5 + 8007634555148647920000000000 * (y - (8937/10000))^2 * ((1) - y)^4 + 20395736930932224000000000000 * (y - (8937/10000))^3 * ((1) - y)^3 + 25847521676800000000000000000 * (y - (8937/10000))^4 * ((1) - y)^2 + 16303308800000000000000000000 * (y - (8937/10000))^5 * ((1) - y)^1 + 4096000000000000000000000000 * (y - (8937/10000))^6 * ((1) - y)^0) / 1442778251557760209 = 570285*y^6 - 1533870*y^5 + 1562275*y^4 - 749892*y^3 + 171171*y^2 - 16302*y + 429 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 6), mul_pos (pow_pos ha 1) (pow_pos hb 5), mul_pos (pow_pos ha 2) (pow_pos hb 4), mul_pos (pow_pos ha 3) (pow_pos hb 3), mul_pos (pow_pos ha 4) (pow_pos hb 2), mul_pos (pow_pos ha 5) (pow_pos hb 1), mul_pos (pow_pos ha 6) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_pos_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (411/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval1 {t : ℝ}
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (411/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval2 {t : ℝ}
    (ht : 0 < t) (h1 : (103/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1579/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval2 {t : ℝ}
    (ht : t < 0) (h1 : (103/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1579/10000 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval3 {t : ℝ}
    (ht : 0 < t) (h1 : (79/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (663/2000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval3 {t : ℝ}
    (ht : t < 0) (h1 : (79/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (663/2000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval4 {t : ℝ}
    (ht : 0 < t) (h1 : (829/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (667/1250 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval4 {t : ℝ}
    (ht : t < 0) (h1 : (829/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (667/1250 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval5 {t : ℝ}
    (ht : 0 < t) (h1 : (5337/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1829/2500 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval5 {t : ℝ}
    (ht : t < 0) (h1 : (5337/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1829/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval6 {t : ℝ}
    (ht : 0 < t) (h1 : (7317/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1117/1250 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval6 {t : ℝ}
    (ht : t < 0) (h1 : (7317/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1117/1250 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval7 {t : ℝ}
    (ht : 0 < t) (h1 : (8937/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval7 {t : ℝ}
    (ht : t < 0) (h1 : (8937/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval1 {u : ℝ} (ha : (-1 : ℝ) ≤ u) (hb : u ≤ (-3/4 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (4398046511104 * (u - (-1))^0 * ((-3/4) - u)^15 + 0 * (u - (-1))^1 * ((-3/4) - u)^14 + 28862180229120 * (u - (-1))^2 * ((-3/4) - u)^13 + 781684047872000 * (u - (-1))^3 * ((-3/4) - u)^12 + 3966069437890560 * (u - (-1))^4 * ((-3/4) - u)^11 + 10373045025767424 * (u - (-1))^5 * ((-3/4) - u)^10 + 17196713173319680 * (u - (-1))^6 * ((-3/4) - u)^9 + 19747540807188480 * (u - (-1))^7 * ((-3/4) - u)^8 + 16539530668277760 * (u - (-1))^8 * ((-3/4) - u)^7 + 10510549518909440 * (u - (-1))^9 * ((-3/4) - u)^6 + 5253754263453696 * (u - (-1))^10 * ((-3/4) - u)^5 + 2119053176647680 * (u - (-1))^11 * ((-3/4) - u)^4 + 683460477132160 * (u - (-1))^12 * ((-3/4) - u)^3 + 164712875194560 * (u - (-1))^13 * ((-3/4) - u)^2 + 25692597845580 * (u - (-1))^14 * ((-3/4) - u)^1 + 1895383385231 * (u - (-1))^15 * ((-3/4) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (1895383385231 * (u - (-3/4))^0 * ((-1/2) - u)^15 + 31168903711350 * (u - (-3/4))^1 * ((-1/2) - u)^14 + 241381157315340 * (u - (-3/4))^2 * ((-1/2) - u)^13 + 1146164184376120 * (u - (-3/4))^3 * ((-1/2) - u)^12 + 3684746993294640 * (u - (-3/4))^4 * ((-1/2) - u)^11 + 8441022797407200 * (u - (-3/4))^5 * ((-1/2) - u)^10 + 14210633163446720 * (u - (-3/4))^6 * ((-1/2) - u)^9 + 17930481160775040 * (u - (-3/4))^7 * ((-1/2) - u)^8 + 17158643874028800 * (u - (-3/4))^8 * ((-1/2) - u)^7 + 12519960496243200 * (u - (-3/4))^9 * ((-1/2) - u)^6 + 6956001584243712 * (u - (-3/4))^10 * ((-1/2) - u)^5 + 2913645035857920 * (u - (-3/4))^11 * ((-1/2) - u)^4 + 898767982694400 * (u - (-3/4))^12 * ((-1/2) - u)^3 + 194474136084480 * (u - (-3/4))^13 * ((-1/2) - u)^2 + 26583773429760 * (u - (-3/4))^14 * ((-1/2) - u)^1 + 1737187688448 * (u - (-3/4))^15 * ((-1/2) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (1737187688448 * (u - (-1/2))^0 * ((-1/4) - u)^15 + 25531857223680 * (u - (-1/2))^1 * ((-1/4) - u)^14 + 179747309199360 * (u - (-1/2))^2 * ((-1/4) - u)^13 + 804429213020160 * (u - (-1/2))^3 * ((-1/4) - u)^12 + 2547374797793280 * (u - (-1/2))^4 * ((-1/4) - u)^11 + 5997337992662016 * (u - (-1/2))^5 * ((-1/4) - u)^10 + 10747403323937280 * (u - (-1/2))^6 * ((-1/4) - u)^9 + 14810376998926080 * (u - (-1/2))^7 * ((-1/4) - u)^8 + 15730704868095360 * (u - (-1/2))^8 * ((-1/4) - u)^7 + 12829298663621440 * (u - (-1/2))^9 * ((-1/4) - u)^6 + 7952385931377888 * (u - (-1/2))^10 * ((-1/4) - u)^5 + 3676942050272400 * (u - (-1/2))^11 * ((-1/4) - u)^4 + 1228054740468920 * (u - (-1/2))^12 * ((-1/4) - u)^3 + 280025657832900 * (u - (-1/2))^13 * ((-1/4) - u)^2 + 39050783687910 * (u - (-1/2))^14 * ((-1/4) - u)^1 + 2516498994925 * (u - (-1/2))^15 * ((-1/4) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (2516498994925 * (u - (-1/4))^0 * ((0) - u)^15 + 36444186159840 * (u - (-1/4))^1 * ((0) - u)^14 + 243533292439920 * (u - (-1/4))^2 * ((0) - u)^13 + 998183442314240 * (u - (-1/4))^3 * ((0) - u)^12 + 2816089472851200 * (u - (-1/4))^4 * ((0) - u)^11 + 5820728683241472 * (u - (-1/4))^5 * ((0) - u)^10 + 9161565351178240 * (u - (-1/4))^6 * ((0) - u)^9 + 11255531057971200 * (u - (-1/4))^7 * ((0) - u)^8 + 10946854698024960 * (u - (-1/4))^8 * ((0) - u)^7 + 8459522743992320 * (u - (-1/4))^9 * ((0) - u)^6 + 5154148942086144 * (u - (-1/4))^10 * ((0) - u)^5 + 2424289257062400 * (u - (-1/4))^11 * ((0) - u)^4 + 847646273044480 * (u - (-1/4))^12 * ((0) - u)^3 + 206714091601920 * (u - (-1/4))^13 * ((0) - u)^2 + 31257966673920 * (u - (-1/4))^14 * ((0) - u)^1 + 2199023255552 * (u - (-1/4))^15 * ((0) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (2199023255552 * (u - (0))^0 * ((1/4) - u)^15 + 34712730992640 * (u - (0))^1 * ((1/4) - u)^14 + 255080792064000 * (u - (0))^2 * ((1/4) - u)^13 + 1153464889507840 * (u - (0))^3 * ((1/4) - u)^12 + 3579044230594560 * (u - (0))^4 * ((1/4) - u)^11 + 8053184730759168 * (u - (0))^5 * ((1/4) - u)^10 + 13552700044083200 * (u - (0))^6 * ((1/4) - u)^9 + 17354574600929280 * (u - (0))^7 * ((1/4) - u)^8 + 17045898240983040 * (u - (0))^8 * ((1/4) - u)^7 + 12850657436897280 * (u - (0))^9 * ((1/4) - u)^6 + 7386604989603840 * (u - (0))^10 * ((1/4) - u)^5 + 3187244014805760 * (u - (0))^11 * ((1/4) - u)^4 + 1002927720238080 * (u - (0))^12 * ((1/4) - u)^3 + 218261591226000 * (u - (0))^13 * ((1/4) - u)^2 + 29526511506720 * (u - (0))^14 * ((1/4) - u)^1 + 1881547516179 * (u - (0))^15 * ((1/4) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (1881547516179 * (u - (1/4))^0 * ((1/2) - u)^15 + 26919913978650 * (u - (1/4))^1 * ((1/2) - u)^14 + 181769225833020 * (u - (1/4))^2 * ((1/2) - u)^13 + 773056422083400 * (u - (1/4))^3 * ((1/2) - u)^12 + 2326391437384560 * (u - (1/4))^4 * ((1/2) - u)^11 + 5254947741467424 * (u - (1/4))^5 * ((1/2) - u)^10 + 9182924124454080 * (u - (1/4))^6 * ((1/2) - u)^9 + 12570724430858880 * (u - (1/4))^7 * ((1/2) - u)^8 + 13491052300028160 * (u - (1/4))^8 * ((1/2) - u)^7 + 11264819464138240 * (u - (1/4))^9 * ((1/2) - u)^6 + 7209995680183296 * (u - (1/4))^10 * ((1/2) - u)^5 + 3455958689863680 * (u - (1/4))^11 * ((1/2) - u)^4 + 1196681949532160 * (u - (1/4))^12 * ((1/2) - u)^3 + 282047574466560 * (u - (1/4))^13 * ((1/2) - u)^2 + 40438840442880 * (u - (1/4))^14 * ((1/2) - u)^1 + 2660858822656 * (u - (1/4))^15 * ((1/2) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (2660858822656 * (u - (1/2))^0 * ((3/4) - u)^15 + 39386924236800 * (u - (1/2))^1 * ((3/4) - u)^14 + 267320747581440 * (u - (1/2))^2 * ((3/4) - u)^13 + 1102343179857920 * (u - (1/2))^3 * ((3/4) - u)^12 + 3089688451799040 * (u - (1/2))^4 * ((3/4) - u)^11 + 6251332088601600 * (u - (1/2))^5 * ((3/4) - u)^10 + 9492262291832320 * (u - (1/2))^6 * ((3/4) - u)^9 + 11142785424925440 * (u - (1/2))^7 * ((3/4) - u)^8 + 10370948138179200 * (u - (1/2))^8 * ((3/4) - u)^7 + 7801589624628800 * (u - (1/2))^9 * ((3/4) - u)^6 + 4766310875438112 * (u - (1/2))^10 * ((3/4) - u)^5 + 2318586494362320 * (u - (1/2))^11 * ((3/4) - u)^4 + 854946978176200 * (u - (1/2))^12 * ((3/4) - u)^3 + 220413726350580 * (u - (1/2))^13 * ((3/4) - u)^2 + 34801793955210 * (u - (1/2))^14 * ((3/4) - u)^1 + 2502663125873 * (u - (1/2))^15 * ((3/4) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 2048 / 9694845 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 2048 / 9694845 - basis u := by
    have hid : (2502663125873 * (u - (3/4))^0 * ((1) - u)^15 + 40278099820980 * (u - (3/4))^1 * ((1) - u)^14 + 297082008471360 * (u - (3/4))^2 * ((1) - u)^13 + 1317650685420160 * (u - (3/4))^3 * ((1) - u)^12 + 3884280311009280 * (u - (3/4))^4 * ((1) - u)^11 + 7953579409391616 * (u - (3/4))^5 * ((1) - u)^10 + 11501673269166080 * (u - (3/4))^6 * ((1) - u)^9 + 11761898630676480 * (u - (3/4))^7 * ((1) - u)^8 + 8553888491765760 * (u - (3/4))^8 * ((1) - u)^7 + 4815509614755840 * (u - (3/4))^9 * ((1) - u)^6 + 2834288647077888 * (u - (3/4))^10 * ((1) - u)^5 + 2037264049766400 * (u - (3/4))^11 * ((1) - u)^4 + 1219427114680320 * (u - (3/4))^12 * ((1) - u)^3 + 432932703436800 * (u - (3/4))^13 * ((1) - u)^2 + 65970697666560 * (u - (3/4))^14 * ((1) - u)^1 + 0 * (u - (3/4))^15 * ((1) - u)^0) / 9694845 = 2048/9694845 - (u^15 - 105*u^13/29 + 455*u^11/87 - 1001*u^9/261 + 1001*u^7/667 - 1001*u^5/3335 + 1001*u^3/38019 - 143*u/215441) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 2048 / 9694845 := by
  rw [abs_le] at hu
  by_cases h1 : u ≤ (-3/4 : ℝ)
  · exact basis_le_interval1 hu.1 h1
  · by_cases h2 : u ≤ (-1/2 : ℝ)
    · exact basis_le_interval2 (by linarith) h2
    · by_cases h3 : u ≤ (-1/4 : ℝ)
      · exact basis_le_interval3 (by linarith) h3
      · by_cases h4 : u ≤ (0 : ℝ)
        · exact basis_le_interval4 (by linarith) h4
        · by_cases h5 : u ≤ (1/4 : ℝ)
          · exact basis_le_interval5 (by linarith) h5
          · by_cases h6 : u ≤ (1/2 : ℝ)
            · exact basis_le_interval6 (by linarith) h6
            · by_cases h7 : u ≤ (3/4 : ℝ)
              · exact basis_le_interval7 (by linarith) h7
              · exact basis_le_interval8 (by linarith) hu.2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -2048 / 9694845 ≤ basis u := by
  have h := basis_le (u := -u) (by rwa [abs_neg])
  rw [basis_odd] at h
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 2048 / 9694845 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/32*y^16 - 15/116*y^14 + 455/2088*y^12 - 1001/5220*y^10 + 1001/10672*y^8 - 1001/40020*y^6 + 1001/304152*y^4 - 143/861764*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 16).div_const (32)).add ((((hasDerivAt_id x).pow 14).const_mul (-15)).div_const (116))).add ((((hasDerivAt_id x).pow 12).const_mul (455)).div_const (2088))).add ((((hasDerivAt_id x).pow 10).const_mul (-1001)).div_const (5220))).add ((((hasDerivAt_id x).pow 8).const_mul (1001)).div_const (10672))).add ((((hasDerivAt_id x).pow 6).const_mul (-1001)).div_const (40020))).add ((((hasDerivAt_id x).pow 4).const_mul (1001)).div_const (304152))).add ((((hasDerivAt_id x).pow 2).const_mul (-143)).div_const (861764)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment1 :
    ∫ u in (-1)..(1 : ℝ), u ^ 1 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/34*y^17 - 7/58*y^15 + 35/174*y^13 - 91/522*y^11 + 1001/12006*y^9 - 143/6670*y^7 + 1001/380190*y^5 - 143/1292646*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 17).div_const (34)).add ((((hasDerivAt_id x).pow 15).const_mul (-7)).div_const (58))).add ((((hasDerivAt_id x).pow 13).const_mul (35)).div_const (174))).add ((((hasDerivAt_id x).pow 11).const_mul (-91)).div_const (522))).add ((((hasDerivAt_id x).pow 9).const_mul (1001)).div_const (12006))).add ((((hasDerivAt_id x).pow 7).const_mul (-143)).div_const (6670))).add ((((hasDerivAt_id x).pow 5).const_mul (1001)).div_const (380190))).add ((((hasDerivAt_id x).pow 3).const_mul (-143)).div_const (1292646)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment2 :
    ∫ u in (-1)..(1 : ℝ), u ^ 2 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/36*y^18 - 105/928*y^16 + 65/348*y^14 - 1001/6264*y^12 + 1001/13340*y^10 - 1001/53360*y^8 + 1001/456228*y^6 - 143/1723528*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-105)).div_const (928))).add ((((hasDerivAt_id x).pow 14).const_mul (65)).div_const (348))).add ((((hasDerivAt_id x).pow 12).const_mul (-1001)).div_const (6264))).add ((((hasDerivAt_id x).pow 10).const_mul (1001)).div_const (13340))).add ((((hasDerivAt_id x).pow 8).const_mul (-1001)).div_const (53360))).add ((((hasDerivAt_id x).pow 6).const_mul (1001)).div_const (456228))).add ((((hasDerivAt_id x).pow 4).const_mul (-143)).div_const (1723528)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment3 :
    ∫ u in (-1)..(1 : ℝ), u ^ 3 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/38*y^19 - 105/986*y^17 + 91/522*y^15 - 77/522*y^13 + 91/1334*y^11 - 1001/60030*y^9 + 143/76038*y^7 - 143/2154410*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-105)).div_const (986))).add ((((hasDerivAt_id x).pow 15).const_mul (91)).div_const (522))).add ((((hasDerivAt_id x).pow 13).const_mul (-77)).div_const (522))).add ((((hasDerivAt_id x).pow 11).const_mul (91)).div_const (1334))).add ((((hasDerivAt_id x).pow 9).const_mul (-1001)).div_const (60030))).add ((((hasDerivAt_id x).pow 7).const_mul (143)).div_const (76038))).add ((((hasDerivAt_id x).pow 5).const_mul (-143)).div_const (2154410)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment4 :
    ∫ u in (-1)..(1 : ℝ), u ^ 4 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 - 35/348*y^18 + 455/2784*y^16 - 143/1044*y^14 + 1001/16008*y^12 - 1001/66700*y^10 + 1001/608304*y^8 - 143/2585292*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-35)).div_const (348))).add ((((hasDerivAt_id x).pow 16).const_mul (455)).div_const (2784))).add ((((hasDerivAt_id x).pow 14).const_mul (-143)).div_const (1044))).add ((((hasDerivAt_id x).pow 12).const_mul (1001)).div_const (16008))).add ((((hasDerivAt_id x).pow 10).const_mul (-1001)).div_const (66700))).add ((((hasDerivAt_id x).pow 8).const_mul (1001)).div_const (608304))).add ((((hasDerivAt_id x).pow 6).const_mul (-143)).div_const (2585292)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment5 :
    ∫ u in (-1)..(1 : ℝ), u ^ 5 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 - 105/1102*y^19 + 455/2958*y^17 - 1001/7830*y^15 + 77/1334*y^13 - 91/6670*y^11 + 1001/684342*y^9 - 143/3016174*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-105)).div_const (1102))).add ((((hasDerivAt_id x).pow 17).const_mul (455)).div_const (2958))).add ((((hasDerivAt_id x).pow 15).const_mul (-1001)).div_const (7830))).add ((((hasDerivAt_id x).pow 13).const_mul (77)).div_const (1334))).add ((((hasDerivAt_id x).pow 11).const_mul (-91)).div_const (6670))).add ((((hasDerivAt_id x).pow 9).const_mul (1001)).div_const (684342))).add ((((hasDerivAt_id x).pow 7).const_mul (-143)).div_const (3016174)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment6 :
    ∫ u in (-1)..(1 : ℝ), u ^ 6 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 - 21/232*y^20 + 455/3132*y^18 - 1001/8352*y^16 + 143/2668*y^14 - 1001/80040*y^12 + 1001/760380*y^10 - 143/3447056*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-21)).div_const (232))).add ((((hasDerivAt_id x).pow 18).const_mul (455)).div_const (3132))).add ((((hasDerivAt_id x).pow 16).const_mul (-1001)).div_const (8352))).add ((((hasDerivAt_id x).pow 14).const_mul (143)).div_const (2668))).add ((((hasDerivAt_id x).pow 12).const_mul (-1001)).div_const (80040))).add ((((hasDerivAt_id x).pow 10).const_mul (1001)).div_const (760380))).add ((((hasDerivAt_id x).pow 8).const_mul (-143)).div_const (3447056)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment7 :
    ∫ u in (-1)..(1 : ℝ), u ^ 7 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 - 5/58*y^21 + 455/3306*y^19 - 1001/8874*y^17 + 1001/20010*y^15 - 77/6670*y^13 + 91/76038*y^11 - 143/3877938*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-5)).div_const (58))).add ((((hasDerivAt_id x).pow 19).const_mul (455)).div_const (3306))).add ((((hasDerivAt_id x).pow 17).const_mul (-1001)).div_const (8874))).add ((((hasDerivAt_id x).pow 15).const_mul (1001)).div_const (20010))).add ((((hasDerivAt_id x).pow 13).const_mul (-77)).div_const (6670))).add ((((hasDerivAt_id x).pow 11).const_mul (91)).div_const (76038))).add ((((hasDerivAt_id x).pow 9).const_mul (-143)).div_const (3877938)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment8 :
    ∫ u in (-1)..(1 : ℝ), u ^ 8 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 105/1276*y^22 + 91/696*y^20 - 1001/9396*y^18 + 1001/21344*y^16 - 143/13340*y^14 + 1001/912456*y^12 - 143/4308820*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-105)).div_const (1276))).add ((((hasDerivAt_id x).pow 20).const_mul (91)).div_const (696))).add ((((hasDerivAt_id x).pow 18).const_mul (-1001)).div_const (9396))).add ((((hasDerivAt_id x).pow 16).const_mul (1001)).div_const (21344))).add ((((hasDerivAt_id x).pow 14).const_mul (-143)).div_const (13340))).add ((((hasDerivAt_id x).pow 12).const_mul (1001)).div_const (912456))).add ((((hasDerivAt_id x).pow 10).const_mul (-143)).div_const (4308820)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment9 :
    ∫ u in (-1)..(1 : ℝ), u ^ 9 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 105/1334*y^23 + 65/522*y^21 - 1001/9918*y^19 + 1001/22678*y^17 - 1001/100050*y^15 + 77/76038*y^13 - 13/430882*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-105)).div_const (1334))).add ((((hasDerivAt_id x).pow 21).const_mul (65)).div_const (522))).add ((((hasDerivAt_id x).pow 19).const_mul (-1001)).div_const (9918))).add ((((hasDerivAt_id x).pow 17).const_mul (1001)).div_const (22678))).add ((((hasDerivAt_id x).pow 15).const_mul (-1001)).div_const (100050))).add ((((hasDerivAt_id x).pow 13).const_mul (77)).div_const (76038))).add ((((hasDerivAt_id x).pow 11).const_mul (-13)).div_const (430882)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment10 :
    ∫ u in (-1)..(1 : ℝ), u ^ 10 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 35/464*y^24 + 455/3828*y^22 - 1001/10440*y^20 + 1001/24012*y^18 - 1001/106720*y^16 + 143/152076*y^14 - 143/5170584*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-35)).div_const (464))).add ((((hasDerivAt_id x).pow 22).const_mul (455)).div_const (3828))).add ((((hasDerivAt_id x).pow 20).const_mul (-1001)).div_const (10440))).add ((((hasDerivAt_id x).pow 18).const_mul (1001)).div_const (24012))).add ((((hasDerivAt_id x).pow 16).const_mul (-1001)).div_const (106720))).add ((((hasDerivAt_id x).pow 14).const_mul (143)).div_const (152076))).add ((((hasDerivAt_id x).pow 12).const_mul (-143)).div_const (5170584)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment11 :
    ∫ u in (-1)..(1 : ℝ), u ^ 11 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 21/290*y^25 + 455/4002*y^23 - 143/1566*y^21 + 1001/25346*y^19 - 1001/113390*y^17 + 1001/1140570*y^15 - 11/430882*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-21)).div_const (290))).add ((((hasDerivAt_id x).pow 23).const_mul (455)).div_const (4002))).add ((((hasDerivAt_id x).pow 21).const_mul (-143)).div_const (1566))).add ((((hasDerivAt_id x).pow 19).const_mul (1001)).div_const (25346))).add ((((hasDerivAt_id x).pow 17).const_mul (-1001)).div_const (113390))).add ((((hasDerivAt_id x).pow 15).const_mul (1001)).div_const (1140570))).add ((((hasDerivAt_id x).pow 13).const_mul (-11)).div_const (430882)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment12 :
    ∫ u in (-1)..(1 : ℝ), u ^ 12 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 105/1508*y^26 + 455/4176*y^24 - 91/1044*y^22 + 1001/26680*y^20 - 1001/120060*y^18 + 1001/1216608*y^16 - 143/6032348*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-105)).div_const (1508))).add ((((hasDerivAt_id x).pow 24).const_mul (455)).div_const (4176))).add ((((hasDerivAt_id x).pow 22).const_mul (-91)).div_const (1044))).add ((((hasDerivAt_id x).pow 20).const_mul (1001)).div_const (26680))).add ((((hasDerivAt_id x).pow 18).const_mul (-1001)).div_const (120060))).add ((((hasDerivAt_id x).pow 16).const_mul (1001)).div_const (1216608))).add ((((hasDerivAt_id x).pow 14).const_mul (-143)).div_const (6032348)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment13 :
    ∫ u in (-1)..(1 : ℝ), u ^ 13 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 35/522*y^27 + 91/870*y^25 - 1001/12006*y^23 + 143/4002*y^21 - 1001/126730*y^19 + 1001/1292646*y^17 - 143/6463230*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-35)).div_const (522))).add ((((hasDerivAt_id x).pow 25).const_mul (91)).div_const (870))).add ((((hasDerivAt_id x).pow 23).const_mul (-1001)).div_const (12006))).add ((((hasDerivAt_id x).pow 21).const_mul (143)).div_const (4002))).add ((((hasDerivAt_id x).pow 19).const_mul (-1001)).div_const (126730))).add ((((hasDerivAt_id x).pow 17).const_mul (1001)).div_const (1292646))).add ((((hasDerivAt_id x).pow 15).const_mul (-143)).div_const (6463230)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment14 :
    ∫ u in (-1)..(1 : ℝ), u ^ 14 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 15/232*y^28 + 35/348*y^26 - 1001/12528*y^24 + 91/2668*y^22 - 1001/133400*y^20 + 1001/1368684*y^18 - 143/6894112*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-15)).div_const (232))).add ((((hasDerivAt_id x).pow 26).const_mul (35)).div_const (348))).add ((((hasDerivAt_id x).pow 24).const_mul (-1001)).div_const (12528))).add ((((hasDerivAt_id x).pow 22).const_mul (91)).div_const (2668))).add ((((hasDerivAt_id x).pow 20).const_mul (-1001)).div_const (133400))).add ((((hasDerivAt_id x).pow 18).const_mul (1001)).div_const (1368684))).add ((((hasDerivAt_id x).pow 16).const_mul (-143)).div_const (6894112)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment15 :
    ∫ u in (-1)..(1 : ℝ), u ^ 15 * (basis u / 2) = 4194304/2913690606794775 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 105/1682*y^29 + 455/4698*y^27 - 1001/13050*y^25 + 1001/30682*y^23 - 143/20010*y^21 + 1001/1444722*y^19 - 143/7324994*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-105)).div_const (1682))).add ((((hasDerivAt_id x).pow 27).const_mul (455)).div_const (4698))).add ((((hasDerivAt_id x).pow 25).const_mul (-1001)).div_const (13050))).add ((((hasDerivAt_id x).pow 23).const_mul (1001)).div_const (30682))).add ((((hasDerivAt_id x).pow 21).const_mul (-143)).div_const (20010))).add ((((hasDerivAt_id x).pow 19).const_mul (1001)).div_const (1444722))).add ((((hasDerivAt_id x).pow 17).const_mul (-143)).div_const (7324994)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment16 :
    ∫ u in (-1)..(1 : ℝ), u ^ 16 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 7/116*y^30 + 65/696*y^28 - 77/1044*y^26 + 1001/32016*y^24 - 91/13340*y^22 + 1001/1520760*y^20 - 143/7755876*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-7)).div_const (116))).add ((((hasDerivAt_id x).pow 28).const_mul (65)).div_const (696))).add ((((hasDerivAt_id x).pow 26).const_mul (-77)).div_const (1044))).add ((((hasDerivAt_id x).pow 24).const_mul (1001)).div_const (32016))).add ((((hasDerivAt_id x).pow 22).const_mul (-91)).div_const (13340))).add ((((hasDerivAt_id x).pow 20).const_mul (1001)).div_const (1520760))).add ((((hasDerivAt_id x).pow 18).const_mul (-143)).div_const (7755876)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 3200000 in
theorem moment0 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 0 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 0 * (basis u / 2))
      = fun u : ℝ => (1) * (u ^ 0 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  
  rw [intervalIntegral.integral_const_mul, basis_moment0]
  ring


set_option maxHeartbeats 3200000 in
theorem moment1 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 1 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 1 * (basis u / 2))
      = fun u : ℝ => (-1/3*k) * (u ^ 0 * (basis u / 2)) + (1) * (u ^ 1 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1]
  ring


set_option maxHeartbeats 3200000 in
theorem moment2 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 2 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 2 * (basis u / 2))
      = fun u : ℝ => (1/9*k^2) * (u ^ 0 * (basis u / 2)) + (-2/3*k) * (u ^ 1 * (basis u / 2)) + (1) * (u ^ 2 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2]
  ring


set_option maxHeartbeats 3200000 in
theorem moment3 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 3 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 3 * (basis u / 2))
      = fun u : ℝ => (-1/27*k^3) * (u ^ 0 * (basis u / 2)) + (1/3*k^2) * (u ^ 1 * (basis u / 2)) + (-1*k) * (u ^ 2 * (basis u / 2)) + (1) * (u ^ 3 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3]
  ring


set_option maxHeartbeats 3200000 in
theorem moment4 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 4 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 4 * (basis u / 2))
      = fun u : ℝ => (1/81*k^4) * (u ^ 0 * (basis u / 2)) + (-4/27*k^3) * (u ^ 1 * (basis u / 2)) + (2/3*k^2) * (u ^ 2 * (basis u / 2)) + (-4/3*k) * (u ^ 3 * (basis u / 2)) + (1) * (u ^ 4 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4]
  ring


set_option maxHeartbeats 3200000 in
theorem moment5 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 5 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 5 * (basis u / 2))
      = fun u : ℝ => (-1/243*k^5) * (u ^ 0 * (basis u / 2)) + (5/81*k^4) * (u ^ 1 * (basis u / 2)) + (-10/27*k^3) * (u ^ 2 * (basis u / 2)) + (10/9*k^2) * (u ^ 3 * (basis u / 2)) + (-5/3*k) * (u ^ 4 * (basis u / 2)) + (1) * (u ^ 5 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5]
  ring


set_option maxHeartbeats 3200000 in
theorem moment6 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 6 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 6 * (basis u / 2))
      = fun u : ℝ => (1/729*k^6) * (u ^ 0 * (basis u / 2)) + (-2/81*k^5) * (u ^ 1 * (basis u / 2)) + (5/27*k^4) * (u ^ 2 * (basis u / 2)) + (-20/27*k^3) * (u ^ 3 * (basis u / 2)) + (5/3*k^2) * (u ^ 4 * (basis u / 2)) + (-2*k) * (u ^ 5 * (basis u / 2)) + (1) * (u ^ 6 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6]
  ring


set_option maxHeartbeats 3200000 in
theorem moment7 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 7 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 7 * (basis u / 2))
      = fun u : ℝ => (-1/2187*k^7) * (u ^ 0 * (basis u / 2)) + (7/729*k^6) * (u ^ 1 * (basis u / 2)) + (-7/81*k^5) * (u ^ 2 * (basis u / 2)) + (35/81*k^4) * (u ^ 3 * (basis u / 2)) + (-35/27*k^3) * (u ^ 4 * (basis u / 2)) + (7/3*k^2) * (u ^ 5 * (basis u / 2)) + (-7/3*k) * (u ^ 6 * (basis u / 2)) + (1) * (u ^ 7 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7]
  ring


set_option maxHeartbeats 3200000 in
theorem moment8 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 8 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 8 * (basis u / 2))
      = fun u : ℝ => (1/6561*k^8) * (u ^ 0 * (basis u / 2)) + (-8/2187*k^7) * (u ^ 1 * (basis u / 2)) + (28/729*k^6) * (u ^ 2 * (basis u / 2)) + (-56/243*k^5) * (u ^ 3 * (basis u / 2)) + (70/81*k^4) * (u ^ 4 * (basis u / 2)) + (-56/27*k^3) * (u ^ 5 * (basis u / 2)) + (28/9*k^2) * (u ^ 6 * (basis u / 2)) + (-8/3*k) * (u ^ 7 * (basis u / 2)) + (1) * (u ^ 8 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8]
  ring


set_option maxHeartbeats 3200000 in
theorem moment9 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 9 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 9 * (basis u / 2))
      = fun u : ℝ => (-1/19683*k^9) * (u ^ 0 * (basis u / 2)) + (1/729*k^8) * (u ^ 1 * (basis u / 2)) + (-4/243*k^7) * (u ^ 2 * (basis u / 2)) + (28/243*k^6) * (u ^ 3 * (basis u / 2)) + (-14/27*k^5) * (u ^ 4 * (basis u / 2)) + (14/9*k^4) * (u ^ 5 * (basis u / 2)) + (-28/9*k^3) * (u ^ 6 * (basis u / 2)) + (4*k^2) * (u ^ 7 * (basis u / 2)) + (-3*k) * (u ^ 8 * (basis u / 2)) + (1) * (u ^ 9 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9]
  ring


set_option maxHeartbeats 3200000 in
theorem moment10 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 10 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 10 * (basis u / 2))
      = fun u : ℝ => (1/59049*k^10) * (u ^ 0 * (basis u / 2)) + (-10/19683*k^9) * (u ^ 1 * (basis u / 2)) + (5/729*k^8) * (u ^ 2 * (basis u / 2)) + (-40/729*k^7) * (u ^ 3 * (basis u / 2)) + (70/243*k^6) * (u ^ 4 * (basis u / 2)) + (-28/27*k^5) * (u ^ 5 * (basis u / 2)) + (70/27*k^4) * (u ^ 6 * (basis u / 2)) + (-40/9*k^3) * (u ^ 7 * (basis u / 2)) + (5*k^2) * (u ^ 8 * (basis u / 2)) + (-10/3*k) * (u ^ 9 * (basis u / 2)) + (1) * (u ^ 10 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10]
  ring


set_option maxHeartbeats 3200000 in
theorem moment11 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 11 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 11 * (basis u / 2))
      = fun u : ℝ => (-1/177147*k^11) * (u ^ 0 * (basis u / 2)) + (11/59049*k^10) * (u ^ 1 * (basis u / 2)) + (-55/19683*k^9) * (u ^ 2 * (basis u / 2)) + (55/2187*k^8) * (u ^ 3 * (basis u / 2)) + (-110/729*k^7) * (u ^ 4 * (basis u / 2)) + (154/243*k^6) * (u ^ 5 * (basis u / 2)) + (-154/81*k^5) * (u ^ 6 * (basis u / 2)) + (110/27*k^4) * (u ^ 7 * (basis u / 2)) + (-55/9*k^3) * (u ^ 8 * (basis u / 2)) + (55/9*k^2) * (u ^ 9 * (basis u / 2)) + (-11/3*k) * (u ^ 10 * (basis u / 2)) + (1) * (u ^ 11 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11]
  ring


set_option maxHeartbeats 3200000 in
theorem moment12 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 12 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 12 * (basis u / 2))
      = fun u : ℝ => (1/531441*k^12) * (u ^ 0 * (basis u / 2)) + (-4/59049*k^11) * (u ^ 1 * (basis u / 2)) + (22/19683*k^10) * (u ^ 2 * (basis u / 2)) + (-220/19683*k^9) * (u ^ 3 * (basis u / 2)) + (55/729*k^8) * (u ^ 4 * (basis u / 2)) + (-88/243*k^7) * (u ^ 5 * (basis u / 2)) + (308/243*k^6) * (u ^ 6 * (basis u / 2)) + (-88/27*k^5) * (u ^ 7 * (basis u / 2)) + (55/9*k^4) * (u ^ 8 * (basis u / 2)) + (-220/27*k^3) * (u ^ 9 * (basis u / 2)) + (22/3*k^2) * (u ^ 10 * (basis u / 2)) + (-4*k) * (u ^ 11 * (basis u / 2)) + (1) * (u ^ 12 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12]
  ring


set_option maxHeartbeats 3200000 in
theorem moment13 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 13 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 13 * (basis u / 2))
      = fun u : ℝ => (-1/1594323*k^13) * (u ^ 0 * (basis u / 2)) + (13/531441*k^12) * (u ^ 1 * (basis u / 2)) + (-26/59049*k^11) * (u ^ 2 * (basis u / 2)) + (286/59049*k^10) * (u ^ 3 * (basis u / 2)) + (-715/19683*k^9) * (u ^ 4 * (basis u / 2)) + (143/729*k^8) * (u ^ 5 * (basis u / 2)) + (-572/729*k^7) * (u ^ 6 * (basis u / 2)) + (572/243*k^6) * (u ^ 7 * (basis u / 2)) + (-143/27*k^5) * (u ^ 8 * (basis u / 2)) + (715/81*k^4) * (u ^ 9 * (basis u / 2)) + (-286/27*k^3) * (u ^ 10 * (basis u / 2)) + (26/3*k^2) * (u ^ 11 * (basis u / 2)) + (-13/3*k) * (u ^ 12 * (basis u / 2)) + (1) * (u ^ 13 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13]
  ring


set_option maxHeartbeats 3200000 in
theorem moment14 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 14 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 14 * (basis u / 2))
      = fun u : ℝ => (1/4782969*k^14) * (u ^ 0 * (basis u / 2)) + (-14/1594323*k^13) * (u ^ 1 * (basis u / 2)) + (91/531441*k^12) * (u ^ 2 * (basis u / 2)) + (-364/177147*k^11) * (u ^ 3 * (basis u / 2)) + (1001/59049*k^10) * (u ^ 4 * (basis u / 2)) + (-2002/19683*k^9) * (u ^ 5 * (basis u / 2)) + (1001/2187*k^8) * (u ^ 6 * (basis u / 2)) + (-1144/729*k^7) * (u ^ 7 * (basis u / 2)) + (1001/243*k^6) * (u ^ 8 * (basis u / 2)) + (-2002/243*k^5) * (u ^ 9 * (basis u / 2)) + (1001/81*k^4) * (u ^ 10 * (basis u / 2)) + (-364/27*k^3) * (u ^ 11 * (basis u / 2)) + (91/9*k^2) * (u ^ 12 * (basis u / 2)) + (-14/3*k) * (u ^ 13 * (basis u / 2)) + (1) * (u ^ 14 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14]
  ring


set_option maxHeartbeats 3200000 in
theorem moment15 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 15 * (basis u / 2) = 4194304/2913690606794775 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 15 * (basis u / 2))
      = fun u : ℝ => (-1/14348907*k^15) * (u ^ 0 * (basis u / 2)) + (5/1594323*k^14) * (u ^ 1 * (basis u / 2)) + (-35/531441*k^13) * (u ^ 2 * (basis u / 2)) + (455/531441*k^12) * (u ^ 3 * (basis u / 2)) + (-455/59049*k^11) * (u ^ 4 * (basis u / 2)) + (1001/19683*k^10) * (u ^ 5 * (basis u / 2)) + (-5005/19683*k^9) * (u ^ 6 * (basis u / 2)) + (715/729*k^8) * (u ^ 7 * (basis u / 2)) + (-715/243*k^7) * (u ^ 8 * (basis u / 2)) + (5005/729*k^6) * (u ^ 9 * (basis u / 2)) + (-1001/81*k^5) * (u ^ 10 * (basis u / 2)) + (455/27*k^4) * (u ^ 11 * (basis u / 2)) + (-455/27*k^3) * (u ^ 12 * (basis u / 2)) + (35/3*k^2) * (u ^ 13 * (basis u / 2)) + (-5*k) * (u ^ 14 * (basis u / 2)) + (1) * (u ^ 15 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15]
  ring


set_option maxHeartbeats 3200000 in
theorem moment16 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 16 * (basis u / 2) = -67108864*k/8741071820384325 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 16 * (basis u / 2))
      = fun u : ℝ => (1/43046721*k^16) * (u ^ 0 * (basis u / 2)) + (-16/14348907*k^15) * (u ^ 1 * (basis u / 2)) + (40/1594323*k^14) * (u ^ 2 * (basis u / 2)) + (-560/1594323*k^13) * (u ^ 3 * (basis u / 2)) + (1820/531441*k^12) * (u ^ 4 * (basis u / 2)) + (-1456/59049*k^11) * (u ^ 5 * (basis u / 2)) + (8008/59049*k^10) * (u ^ 6 * (basis u / 2)) + (-11440/19683*k^9) * (u ^ 7 * (basis u / 2)) + (1430/729*k^8) * (u ^ 8 * (basis u / 2)) + (-11440/2187*k^7) * (u ^ 9 * (basis u / 2)) + (8008/729*k^6) * (u ^ 10 * (basis u / 2)) + (-1456/81*k^5) * (u ^ 11 * (basis u / 2)) + (1820/81*k^4) * (u ^ 12 * (basis u / 2)) + (-560/27*k^3) * (u ^ 13 * (basis u / 2)) + (40/3*k^2) * (u ^ 14 * (basis u / 2)) + (-16/3*k) * (u ^ 15 * (basis u / 2)) + (1) * (u ^ 16 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16]
  ring


end

end PentadecicLegendreCap

#print axioms PentadecicLegendreCap.integral_basis_half
#print axioms PentadecicLegendreCap.integral_F
#print axioms PentadecicLegendreCap.R_pos_of_pos_sq_interval1
#print axioms PentadecicLegendreCap.R_pos_of_pos_sq_interval7
#print axioms PentadecicLegendreCap.basis_abs_le
#print axioms PentadecicLegendreCap.moment14
#print axioms PentadecicLegendreCap.moment15
#print axioms PentadecicLegendreCap.moment16
