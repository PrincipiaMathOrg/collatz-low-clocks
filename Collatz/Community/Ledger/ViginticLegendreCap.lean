import Mathlib

/-!
Vigintic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace ViginticLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435

def F (t : ℝ) : ℝ :=
  1/42*t^21 - 5/39*t^19 + 285/962*t^17 - 1292/3367*t^15 + 1615/5291*t^13 - 1938/12617*t^11 + 1615/33263*t^9 - 6460/698523*t^7 + 323/332630*t^5 - 323/6885441*t^3 + 323/481980870*t

def R (t : ℝ) : ℝ :=
  1/924*t^22 - 1/156*t^20 + 95/5772*t^18 - 323/13468*t^16 + 1615/74074*t^14 - 323/25234*t^12 + 323/66526*t^10 - 1615/1397046*t^8 + 323/1995780*t^6 - 323/27541764*t^4 + 323/963961740*t^2 - 17/10603579140

def D (y : ℝ) : ℝ := 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = -17 / 10603579140 := by unfold R; norm_num
theorem R_even (t : ℝ) : R (-t) = R t := by unfold R; ring
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem basis_one : basis 1 = 262144 / 34461632205 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 262144 / 34461632205 := by unfold basis; norm_num
theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-5)).div_const (39))).add ((((hasDerivAt_id x).pow 17).const_mul (285)).div_const (962))).add ((((hasDerivAt_id x).pow 15).const_mul (-1292)).div_const (3367))).add ((((hasDerivAt_id x).pow 13).const_mul (1615)).div_const (5291))).add ((((hasDerivAt_id x).pow 11).const_mul (-1938)).div_const (12617))).add ((((hasDerivAt_id x).pow 9).const_mul (1615)).div_const (33263))).add ((((hasDerivAt_id x).pow 7).const_mul (-6460)).div_const (698523))).add ((((hasDerivAt_id x).pow 5).const_mul (323)).div_const (332630))).add ((((hasDerivAt_id x).pow 3).const_mul (-323)).div_const (6885441))).add ((((hasDerivAt_id x).pow 1).const_mul (323)).div_const (481980870)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := ((((((((((((((hasDerivAt_id x).pow 22).div_const (924)).add ((((hasDerivAt_id x).pow 20).const_mul (-1)).div_const (156))).add ((((hasDerivAt_id x).pow 18).const_mul (95)).div_const (5772))).add ((((hasDerivAt_id x).pow 16).const_mul (-323)).div_const (13468))).add ((((hasDerivAt_id x).pow 14).const_mul (1615)).div_const (74074))).add ((((hasDerivAt_id x).pow 12).const_mul (-323)).div_const (25234))).add ((((hasDerivAt_id x).pow 10).const_mul (323)).div_const (66526))).add ((((hasDerivAt_id x).pow 8).const_mul (-1615)).div_const (1397046))).add ((((hasDerivAt_id x).pow 6).const_mul (323)).div_const (1995780))).add ((((hasDerivAt_id x).pow 4).const_mul (-323)).div_const (27541764))).add ((((hasDerivAt_id x).pow 2).const_mul (323)).div_const (963961740))).add (hasDerivAt_const x (-17/10603579140)))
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
    R t = (t ^ 2 - 1) ^ 2 *
      (149184555 * (t^2)^9 - 585262485 * (t^2)^8 + 949074300 * (t^2)^7
        - 822531060 * (t^2)^6 + 411265530 * (t^2)^5 - 119399670 * (t^2)^4
        + 19213740 * (t^2)^3 - 1524900 * (t^2)^2 + 45747 * (t^2) - 221) / 137846528820 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 137846528820 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.005912, 0.052384, 0.140996, 0.263490, 0.408449, 0.562365, 0.710898,
0.840220, 0.938362. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    D (59/10000 : ℝ) < 0 ∧ 0 < D (60/10000 : ℝ) ∧
    0 < D (523/10000 : ℝ) ∧ D (524/10000 : ℝ) < 0 ∧
    D (1409/10000 : ℝ) < 0 ∧ 0 < D (1410/10000 : ℝ) ∧
    0 < D (2634/10000 : ℝ) ∧ D (2635/10000 : ℝ) < 0 ∧
    D (4084/10000 : ℝ) < 0 ∧ 0 < D (4085/10000 : ℝ) ∧
    0 < D (5623/10000 : ℝ) ∧ D (5624/10000 : ℝ) < 0 ∧
    D (7108/10000 : ℝ) < 0 ∧ 0 < D (7109/10000 : ℝ) ∧
    0 < D (8402/10000 : ℝ) ∧ D (8403/10000 : ℝ) < 0 ∧
    D (9383/10000 : ℝ) < 0 ∧ 0 < D (9384/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_neg_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (59/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (59/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221)) := by
    have ha := ha'
    have hb := hb'
    have hid : (221000000000000000000000000000000000000 * (y - (0))^0 * ((59/10000) - y)^9 + 1719092700000000000000000000000000000000 * (y - (0))^1 * ((59/10000) - y)^8 + 5849823369000000000000000000000000000000 * (y - (0))^2 * ((59/10000) - y)^7 + 11374221884292540000000000000000000000000 * (y - (0))^3 * ((59/10000) - y)^6 + 13822376437645707087000000000000000000000 * (y - (0))^4 * ((59/10000) - y)^5 + 10751879898603228053865300000000000000000 * (y - (0))^5 * ((59/10000) - y)^4 + 5229566223501440392558589460000000000000 * (y - (0))^6 * ((59/10000) - y)^3 + 1455550539717732207894113074830000000000 * (y - (0))^7 * ((59/10000) - y)^2 + 178349137871619362041517193211976850000 * (y - (0))^8 * ((59/10000) - y)^1 + 370145405265287455517405484203582855 * (y - (0))^9 * ((59/10000) - y)^0) / 8662995818654939 = -(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval2 {y : ℝ} (ha : (3/500 : ℝ) < y) (hb : y < (523/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (3/500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (523/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by
    have ha := ha'
    have hb := hb'
    have hid : (2584185757130695087387425280000000000 * (y - (3/500))^0 * ((523/10000) - y)^9 + 1385530975441952969717207961216000000000 * (y - (3/500))^1 * ((523/10000) - y)^8 + 8410277571634715527611410001331200000000 * (y - (3/500))^2 * ((523/10000) - y)^7 + 21931094024870892205451718948906240000000 * (y - (3/500))^3 * ((523/10000) - y)^6 + 31740861881199702832116748624613088000000 * (y - (3/500))^4 * ((523/10000) - y)^5 + 27517407916465205385009685746681950400000 * (y - (3/500))^5 * ((523/10000) - y)^4 + 14288125398791507989619179990978862880000 * (y - (3/500))^6 * ((523/10000) - y)^3 + 4116549670306832196458904235348328616000 * (y - (3/500))^7 * ((523/10000) - y)^2 + 509644494294303998562794502617263625700 * (y - (3/500))^8 * ((523/10000) - y)^1 + 911090458044557104536067921962751465 * (y - (3/500))^9 * ((523/10000) - y)^0) / 977752464192721105849423 = 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval3 {y : ℝ} (ha : (131/2500 : ℝ) < y) (hb : y < (1409/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (131/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1409/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221)) := by
    have ha := ha'
    have hb := hb'
    have hid : (34320655128884178208223993349799936 * (y - (131/2500))^0 * ((1409/10000) - y)^9 + 191884878712583358429446589723559133184 * (y - (131/2500))^1 * ((1409/10000) - y)^8 + 1479511685616563794491184493886189797376 * (y - (131/2500))^2 * ((1409/10000) - y)^7 + 4522164002649476679451851762921579823104 * (y - (131/2500))^3 * ((1409/10000) - y)^6 + 7308070436560142706982501889375081220096 * (y - (131/2500))^4 * ((1409/10000) - y)^5 + 6842972027808283627156668670286693531136 * (y - (131/2500))^5 * ((1409/10000) - y)^4 + 3743962887540073759180496253774167741184 * (y - (131/2500))^6 * ((1409/10000) - y)^3 + 1114395080176572607258378123575544704576 * (y - (131/2500))^7 * ((1409/10000) - y)^2 + 139997316256375201094089754663352870204 * (y - (131/2500))^8 * ((1409/10000) - y)^1 + 150720555812366150888899960141189921 * (y - (131/2500))^9 * ((1409/10000) - y)^0) / 66606932304134829819140625 = -(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval4 {y : ℝ} (ha : (141/1000 : ℝ) < y) (hb : y < (1317/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (141/1000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1317/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by
    have ha := ha'
    have hb := hb'
    have hid : (57966173064440531797122763671875 * (y - (141/1000))^0 * ((1317/5000) - y)^9 + 1873051183770727352742780360240234375 * (y - (141/1000))^1 * ((1317/5000) - y)^8 + 14975801549577170517161189816704687500 * (y - (141/1000))^2 * ((1317/5000) - y)^7 + 48531276882970901324281126275694687500 * (y - (141/1000))^3 * ((1317/5000) - y)^6 + 82992030193663125728538874724864156250 * (y - (141/1000))^4 * ((1317/5000) - y)^5 + 81497209059456790644359645136740381250 * (y - (141/1000))^5 * ((1317/5000) - y)^4 + 46268044493064930320694895706239297500 * (y - (141/1000))^6 * ((1317/5000) - y)^3 + 14138593192564228620814866637331893500 * (y - (141/1000))^7 * ((1317/5000) - y)^2 + 1803716418570796128610814516409620475 * (y - (141/1000))^8 * ((1317/5000) - y)^1 + 1317048186349765911591821556012335 * (y - (141/1000))^9 * ((1317/5000) - y)^0) / 12043779598434788188618752 = 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval5 {y : ℝ} (ha : (527/2000 : ℝ) < y) (hb : y < (1021/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (527/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1021/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221)) := by
    have ha := ha'
    have hb := hb'
    have hid : (75291434286205061367092767021484375 * (y - (527/2000))^0 * ((1021/2500) - y)^9 + 1086995978969029487699458783323445312500 * (y - (527/2000))^1 * ((1021/2500) - y)^8 + 8864078392599521527488688227910575000000 * (y - (527/2000))^2 * ((1021/2500) - y)^7 + 29658031948161395771140643823922020000000 * (y - (527/2000))^3 * ((1021/2500) - y)^6 + 52711006633526686998771388153500552000000 * (y - (527/2000))^4 * ((1021/2500) - y)^5 + 53763062243269891178047382937189676800000 * (y - (527/2000))^5 * ((1021/2500) - y)^4 + 31545090119409971085088005235325614080000 * (y - (527/2000))^6 * ((1021/2500) - y)^3 + 9890614082505191829703609539658457088000 * (y - (527/2000))^7 * ((1021/2500) - y)^2 + 1283089331232427282429818368655109324800 * (y - (527/2000))^8 * ((1021/2500) - y)^1 + 434644423545423291338243509071380480 * (y - (527/2000))^9 * ((1021/2500) - y)^0) / 28158885977435190639096323049 = -(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval6 {y : ℝ} (ha : (817/2000 : ℝ) < y) (hb : y < (5623/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (817/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (5623/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by
    have ha := ha'
    have hb := hb'
    have hid : (448325938209794276246896034833984375 * (y - (817/2000))^0 * ((5623/10000) - y)^9 + 1362304104582133507145854654004408203125 * (y - (817/2000))^1 * ((5623/10000) - y)^8 + 11281934369515530796690640945220285937500 * (y - (817/2000))^2 * ((5623/10000) - y)^7 + 38713847361247539244523759965251254062500 * (y - (817/2000))^3 * ((5623/10000) - y)^6 + 71093777758449309716293925743758857531250 * (y - (817/2000))^4 * ((5623/10000) - y)^5 + 75216570985335171882063261426252091743750 * (y - (817/2000))^5 * ((5623/10000) - y)^4 + 45734603376575181507172240817329404667500 * (y - (817/2000))^6 * ((5623/10000) - y)^3 + 14789595501701050556094097682893567408500 * (y - (817/2000))^7 * ((5623/10000) - y)^2 + 1965200835451601272573862482971110890575 * (y - (817/2000))^8 * ((5623/10000) - y)^1 + 830126826141251196823422083193785965 * (y - (817/2000))^9 * ((5623/10000) - y)^0) / 48151189392248775463922958848 = 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval7 {y : ℝ} (ha : (703/1250 : ℝ) < y) (hb : y < (1777/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (703/1250 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1777/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221)) := by
    have ha := ha'
    have hb := hb'
    have hid : (1690521027099599357022783326720 * (y - (703/1250))^0 * ((1777/2500) - y)^9 + 7225454922126886872698021571068160 * (y - (703/1250))^1 * ((1777/2500) - y)^8 + 60927044097479942539268775654074880 * (y - (703/1250))^2 * ((1777/2500) - y)^7 + 214584920319151941282876713922090240 * (y - (703/1250))^3 * ((1777/2500) - y)^6 + 407689289981091542267608437084861120 * (y - (703/1250))^4 * ((1777/2500) - y)^5 + 449280308200768432932397733106659040 * (y - (703/1250))^5 * ((1777/2500) - y)^4 + 285604951120191321077880484493529120 * (y - (703/1250))^6 * ((1777/2500) - y)^3 + 96380095327167447088819145223542160 * (y - (703/1250))^7 * ((1777/2500) - y)^2 + 13276353893796219329842553385987930 * (y - (703/1250))^8 * ((1777/2500) - y)^1 + 8685822400958336910832664645465 * (y - (703/1250))^9 * ((1777/2500) - y)^0) / 133157363176491696843731 = -(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval8 {y : ℝ} (ha : (7109/10000 : ℝ) < y) (hb : y < (4201/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (7109/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (4201/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by
    have ha := ha'
    have hb := hb'
    have hid : (55613147727733264549326665913201895 * (y - (7109/10000))^0 * ((4201/5000) - y)^9 + 3017948048652124905371820505725868370790 * (y - (7109/10000))^1 * ((4201/5000) - y)^8 + 26028473765328699213332830712164141722480 * (y - (7109/10000))^2 * ((4201/5000) - y)^7 + 94564068340962448621278751326509656443360 * (y - (7109/10000))^3 * ((4201/5000) - y)^6 + 187178447033243111079488223807360888057120 * (y - (7109/10000))^4 * ((4201/5000) - y)^5 + 217221731396091629440599924740884581207360 * (y - (7109/10000))^5 * ((4201/5000) - y)^4 + 146952005460042739067482784225782258686720 * (y - (7109/10000))^6 * ((4201/5000) - y)^3 + 53148756742340409110324761515450915632640 * (y - (7109/10000))^7 * ((4201/5000) - y)^2 + 7793211461703725904891738246656832372480 * (y - (7109/10000))^8 * ((4201/5000) - y)^1 + 1195796171149359987414279884870940160 * (y - (7109/10000))^9 * ((4201/5000) - y)^0) / 10101519904379103470503698093 = 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval9 {y : ℝ} (ha : (8403/10000 : ℝ) < y) (hb : y < (9383/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (8403/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (9383/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221)) := by
    have ha := ha'
    have hb := hb'
    have hid : (965716973953568820102962791830963187 * (y - (8403/10000))^0 * ((9383/10000) - y)^9 + 1190542027983490173312856828174748054463 * (y - (8403/10000))^1 * ((9383/10000) - y)^8 + 10539400417975454694773539573940813420172 * (y - (8403/10000))^2 * ((9383/10000) - y)^7 + 39909808030272275330568141857620192491948 * (y - (8403/10000))^3 * ((9383/10000) - y)^6 + 83663647895325690594227408193429919136442 * (y - (8403/10000))^4 * ((9383/10000) - y)^5 + 104858855150286671674533583443933886758162 * (y - (8403/10000))^5 * ((9383/10000) - y)^4 + 78594718779415947964405862732515153943388 * (y - (8403/10000))^6 * ((9383/10000) - y)^3 + 32633371245884966949330955866118416239772 * (y - (8403/10000))^7 * ((9383/10000) - y)^2 + 5797533417909454030375049231121088777323 * (y - (8403/10000))^8 * ((9383/10000) - y)^1 + 3664896715321598403799781983562696167 * (y - (8403/10000))^9 * ((9383/10000) - y)^0) / 166749552426029977600000000 = -(149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval10 {y : ℝ} (ha : (1173/1250 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (1173/1250 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221) := by
    have ha := ha'
    have hb := hb'
    have hid : (83129323682506705719496581965 * (y - (1173/1250))^0 * ((1) - y)^9 + 136383011318083759241806694137500 * (y - (1173/1250))^1 * ((1) - y)^8 + 1289015419226204736853601250000000 * (y - (1173/1250))^2 * ((1) - y)^7 + 5324303673760992909463125000000000 * (y - (1173/1250))^3 * ((1) - y)^6 + 12536133829483760606250000000000000 * (y - (1173/1250))^4 * ((1) - y)^5 + 18400760714805984375000000000000000 * (y - (1173/1250))^5 * ((1) - y)^4 + 17243248210781250000000000000000000 * (y - (1173/1250))^6 * ((1) - y)^3 + 10075587890625000000000000000000000 * (y - (1173/1250))^7 * ((1) - y)^2 + 3356835937500000000000000000000000 * (y - (1173/1250))^8 * ((1) - y)^1 + 488281250000000000000000000000000 * (y - (1173/1250))^9 * ((1) - y)^0) / 95151694449171437 = 149184555*y^9 - 585262485*y^8 + 949074300*y^7 - 822531060*y^6 + 411265530*y^5 - 119399670*y^4 + 19213740*y^3 - 1524900*y^2 + 45747*y - 221 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 9), mul_pos (pow_pos ha 1) (pow_pos hb 8), mul_pos (pow_pos ha 2) (pow_pos hb 7), mul_pos (pow_pos ha 3) (pow_pos hb 6), mul_pos (pow_pos ha 4) (pow_pos hb 5), mul_pos (pow_pos ha 5) (pow_pos hb 4), mul_pos (pow_pos ha 6) (pow_pos hb 3), mul_pos (pow_pos ha 7) (pow_pos hb 2), mul_pos (pow_pos ha 8) (pow_pos hb 1), mul_pos (pow_pos ha 9) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_neg_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (59/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval1 {t : ℝ}
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (59/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval2 {t : ℝ}
    (ht : 0 < t) (h1 : (3/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (523/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval2 {t : ℝ}
    (ht : t < 0) (h1 : (3/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (523/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval3 {t : ℝ}
    (ht : 0 < t) (h1 : (131/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1409/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval3 {t : ℝ}
    (ht : t < 0) (h1 : (131/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1409/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval4 {t : ℝ}
    (ht : 0 < t) (h1 : (141/1000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1317/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval4 {t : ℝ}
    (ht : t < 0) (h1 : (141/1000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1317/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval5 {t : ℝ}
    (ht : 0 < t) (h1 : (527/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1021/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval5 {t : ℝ}
    (ht : t < 0) (h1 : (527/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1021/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval6 {t : ℝ}
    (ht : 0 < t) (h1 : (817/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (5623/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval6 {t : ℝ}
    (ht : t < 0) (h1 : (817/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (5623/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval7 {t : ℝ}
    (ht : 0 < t) (h1 : (703/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1777/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval7 {t : ℝ}
    (ht : t < 0) (h1 : (703/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1777/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval8 {t : ℝ}
    (ht : 0 < t) (h1 : (7109/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4201/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval8 {t : ℝ}
    (ht : t < 0) (h1 : (7109/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4201/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval9 {t : ℝ}
    (ht : 0 < t) (h1 : (8403/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9383/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval9 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval9 {t : ℝ}
    (ht : t < 0) (h1 : (8403/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9383/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval9 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval10 {t : ℝ}
    (ht : 0 < t) (h1 : (1173/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval10 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval10 {t : ℝ}
    (ht : t < 0) (h1 : (1173/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval10 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval1 {u : ℝ} (ha : (-1 : ℝ) ≤ u) (hb : u ≤ (-3/4 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (0 * (u - (-1))^0 * ((-3/4) - u)^20 + 1008806316530991104 * (u - (-1))^1 * ((-3/4) - u)^19 + 5989787504402759680 * (u - (-1))^2 * ((-3/4) - u)^18 + 11081106883145105408 * (u - (-1))^3 * ((-3/4) - u)^17 + 7955186529284915200 * (u - (-1))^4 * ((-3/4) - u)^16 + 80824695137534738432 * (u - (-1))^5 * ((-3/4) - u)^15 + 540435596866970714112 * (u - (-1))^6 * ((-3/4) - u)^14 + 1741695753600431554560 * (u - (-1))^7 * ((-3/4) - u)^13 + 3517982484993172045824 * (u - (-1))^8 * ((-3/4) - u)^12 + 4977065648036920688640 * (u - (-1))^9 * ((-3/4) - u)^11 + 5217672953499819704320 * (u - (-1))^10 * ((-3/4) - u)^10 + 4195664748527193423872 * (u - (-1))^11 * ((-3/4) - u)^9 + 2658434207820032245760 * (u - (-1))^12 * ((-3/4) - u)^8 + 1363688557550862598144 * (u - (-1))^13 * ((-3/4) - u)^7 + 583036018300572139520 * (u - (-1))^14 * ((-3/4) - u)^6 + 212259631389056434176 * (u - (-1))^15 * ((-3/4) - u)^5 + 65350933443492501504 * (u - (-1))^16 * ((-3/4) - u)^4 + 16194881374555161600 * (u - (-1))^17 * ((-3/4) - u)^3 + 2950637542317929408 * (u - (-1))^18 * ((-3/4) - u)^2 + 342722035710806640 * (u - (-1))^19 * ((-3/4) - u)^1 + 18744349579105101 * (u - (-1))^20 * ((-3/4) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (18744349579105101 * (u - (-3/4))^0 * ((-1/2) - u)^20 + 407051947453397400 * (u - (-3/4))^1 * ((-1/2) - u)^19 + 4172905865427153848 * (u - (-3/4))^2 * ((-1/2) - u)^18 + 26554665884137076448 * (u - (-3/4))^3 * ((-1/2) - u)^17 + 116795901149244161040 * (u - (-3/4))^4 * ((-1/2) - u)^16 + 376063548637009841664 * (u - (-3/4))^5 * ((-1/2) - u)^15 + 919239263873994775040 * (u - (-3/4))^6 * ((-1/2) - u)^14 + 1750312551494263896064 * (u - (-3/4))^7 * ((-1/2) - u)^13 + 2648604893232479128064 * (u - (-3/4))^8 * ((-1/2) - u)^12 + 3239586685219216117760 * (u - (-3/4))^9 * ((-1/2) - u)^11 + 3252165023344767422464 * (u - (-3/4))^10 * ((-1/2) - u)^10 + 2716848672199942225920 * (u - (-3/4))^11 * ((-1/2) - u)^9 + 1909251234837272961024 * (u - (-3/4))^12 * ((-1/2) - u)^8 + 1133762986087324975104 * (u - (-3/4))^13 * ((-1/2) - u)^7 + 565676715530828513280 * (u - (-3/4))^14 * ((-1/2) - u)^6 + 232801265540033675264 * (u - (-3/4))^15 * ((-1/2) - u)^5 + 76539584375356456960 * (u - (-3/4))^16 * ((-1/2) - u)^4 + 19178421070127955968 * (u - (-3/4))^17 * ((-1/2) - u)^3 + 3413582856024752128 * (u - (-3/4))^18 * ((-1/2) - u)^2 + 382145919797166080 * (u - (-3/4))^19 * ((-1/2) - u)^1 + 20144582034456576 * (u - (-3/4))^20 * ((-1/2) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (20144582034456576 * (u - (-1/2))^0 * ((-1/4) - u)^20 + 423637361581096960 * (u - (-1/2))^1 * ((-1/4) - u)^19 + 4201920249919438848 * (u - (-1/2))^2 * ((-1/4) - u)^18 + 26041340759745495040 * (u - (-1/2))^3 * ((-1/4) - u)^17 + 112798804921596575744 * (u - (-1/2))^4 * ((-1/4) - u)^16 + 362403089901167312896 * (u - (-1/2))^5 * ((-1/4) - u)^15 + 895533064084752302080 * (u - (-1/2))^6 * ((-1/4) - u)^14 + 1743516078396530622464 * (u - (-1/2))^7 * ((-1/4) - u)^13 + 2719884834309747220480 * (u - (-1/2))^8 * ((-1/4) - u)^12 + 3441770640683358011392 * (u - (-1/2))^9 * ((-1/4) - u)^11 + 3564999882381750292480 * (u - (-1/2))^10 * ((-1/4) - u)^10 + 3042428590813117542400 * (u - (-1/2))^11 * ((-1/4) - u)^9 + 2147809001573105887744 * (u - (-1/2))^12 * ((-1/4) - u)^8 + 1255116942034211809280 * (u - (-1/2))^13 * ((-1/4) - u)^7 + 604587148283325164032 * (u - (-1/2))^14 * ((-1/4) - u)^6 + 237296815851195976192 * (u - (-1/2))^15 * ((-1/4) - u)^5 + 74209845573392533520 * (u - (-1/2))^16 * ((-1/4) - u)^4 + 17794597708362463648 * (u - (-1/2))^17 * ((-1/4) - u)^3 + 3066321865608547320 * (u - (-1/2))^18 * ((-1/4) - u)^2 + 336894093601055944 * (u - (-1/2))^19 * ((-1/4) - u)^1 + 17659775341525245 * (u - (-1/2))^20 * ((-1/4) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (17659775341525245 * (u - (-1/4))^0 * ((0) - u)^20 + 369496920059953856 * (u - (-1/4))^1 * ((0) - u)^19 + 3685775568327607648 * (u - (-1/4))^2 * ((0) - u)^18 + 23214580545133208576 * (u - (-1/4))^3 * ((0) - u)^17 + 103165276121151043840 * (u - (-1/4))^4 * ((0) - u)^16 + 342791139717933105152 * (u - (-1/4))^5 * ((0) - u)^15 + 881516005301207728128 * (u - (-1/4))^6 * ((0) - u)^14 + 1793457179279930425344 * (u - (-1/4))^7 * ((0) - u)^13 + 2928846335856721133568 * (u - (-1/4))^8 * ((0) - u)^12 + 3875658921037308887040 * (u - (-1/4))^9 * ((0) - u)^11 + 4179513163422650859520 * (u - (-1/4))^10 * ((0) - u)^10 + 3683048767104229572608 * (u - (-1/4))^11 * ((0) - u)^9 + 2651839452931596222464 * (u - (-1/4))^12 * ((0) - u)^8 + 1555313630972653600768 * (u - (-1/4))^13 * ((0) - u)^7 + 738117450587753676800 * (u - (-1/4))^14 * ((0) - u)^6 + 280150838774335537152 * (u - (-1/4))^15 * ((0) - u)^5 + 83397815924378566656 * (u - (-1/4))^16 * ((0) - u)^4 + 18845691697365516288 * (u - (-1/4))^17 * ((0) - u)^3 + 3052074266720731136 * (u - (-1/4))^18 * ((0) - u)^2 + 316593378101821440 * (u - (-1/4))^19 * ((0) - u)^1 + 15829668905091072 * (u - (-1/4))^20 * ((0) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (15829668905091072 * (u - (0))^0 * ((1/4) - u)^20 + 316593378101821440 * (u - (0))^1 * ((1/4) - u)^19 + 3052074266720731136 * (u - (0))^2 * ((1/4) - u)^18 + 18845691697365516288 * (u - (0))^3 * ((1/4) - u)^17 + 83397815924378566656 * (u - (0))^4 * ((1/4) - u)^16 + 280150838774335537152 * (u - (0))^5 * ((1/4) - u)^15 + 738117450587753676800 * (u - (0))^6 * ((1/4) - u)^14 + 1555313630972653600768 * (u - (0))^7 * ((1/4) - u)^13 + 2651839452931596222464 * (u - (0))^8 * ((1/4) - u)^12 + 3683048767104229572608 * (u - (0))^9 * ((1/4) - u)^11 + 4179513163422650859520 * (u - (0))^10 * ((1/4) - u)^10 + 3875658921037308887040 * (u - (0))^11 * ((1/4) - u)^9 + 2928846335856721133568 * (u - (0))^12 * ((1/4) - u)^8 + 1793457179279930425344 * (u - (0))^13 * ((1/4) - u)^7 + 881516005301207728128 * (u - (0))^14 * ((1/4) - u)^6 + 342791139717933105152 * (u - (0))^15 * ((1/4) - u)^5 + 103165276121151043840 * (u - (0))^16 * ((1/4) - u)^4 + 23214580545133208576 * (u - (0))^17 * ((1/4) - u)^3 + 3685775568327607648 * (u - (0))^18 * ((1/4) - u)^2 + 369496920059953856 * (u - (0))^19 * ((1/4) - u)^1 + 17659775341525245 * (u - (0))^20 * ((1/4) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (17659775341525245 * (u - (1/4))^0 * ((1/2) - u)^20 + 336894093601055944 * (u - (1/4))^1 * ((1/2) - u)^19 + 3066321865608547320 * (u - (1/4))^2 * ((1/2) - u)^18 + 17794597708362463648 * (u - (1/4))^3 * ((1/2) - u)^17 + 74209845573392533520 * (u - (1/4))^4 * ((1/2) - u)^16 + 237296815851195976192 * (u - (1/4))^5 * ((1/2) - u)^15 + 604587148283325164032 * (u - (1/4))^6 * ((1/2) - u)^14 + 1255116942034211809280 * (u - (1/4))^7 * ((1/2) - u)^13 + 2147809001573105887744 * (u - (1/4))^8 * ((1/2) - u)^12 + 3042428590813117542400 * (u - (1/4))^9 * ((1/2) - u)^11 + 3564999882381750292480 * (u - (1/4))^10 * ((1/2) - u)^10 + 3441770640683358011392 * (u - (1/4))^11 * ((1/2) - u)^9 + 2719884834309747220480 * (u - (1/4))^12 * ((1/2) - u)^8 + 1743516078396530622464 * (u - (1/4))^13 * ((1/2) - u)^7 + 895533064084752302080 * (u - (1/4))^14 * ((1/2) - u)^6 + 362403089901167312896 * (u - (1/4))^15 * ((1/2) - u)^5 + 112798804921596575744 * (u - (1/4))^16 * ((1/2) - u)^4 + 26041340759745495040 * (u - (1/4))^17 * ((1/2) - u)^3 + 4201920249919438848 * (u - (1/4))^18 * ((1/2) - u)^2 + 423637361581096960 * (u - (1/4))^19 * ((1/2) - u)^1 + 20144582034456576 * (u - (1/4))^20 * ((1/2) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (20144582034456576 * (u - (1/2))^0 * ((3/4) - u)^20 + 382145919797166080 * (u - (1/2))^1 * ((3/4) - u)^19 + 3413582856024752128 * (u - (1/2))^2 * ((3/4) - u)^18 + 19178421070127955968 * (u - (1/2))^3 * ((3/4) - u)^17 + 76539584375356456960 * (u - (1/2))^4 * ((3/4) - u)^16 + 232801265540033675264 * (u - (1/2))^5 * ((3/4) - u)^15 + 565676715530828513280 * (u - (1/2))^6 * ((3/4) - u)^14 + 1133762986087324975104 * (u - (1/2))^7 * ((3/4) - u)^13 + 1909251234837272961024 * (u - (1/2))^8 * ((3/4) - u)^12 + 2716848672199942225920 * (u - (1/2))^9 * ((3/4) - u)^11 + 3252165023344767422464 * (u - (1/2))^10 * ((3/4) - u)^10 + 3239586685219216117760 * (u - (1/2))^11 * ((3/4) - u)^9 + 2648604893232479128064 * (u - (1/2))^12 * ((3/4) - u)^8 + 1750312551494263896064 * (u - (1/2))^13 * ((3/4) - u)^7 + 919239263873994775040 * (u - (1/2))^14 * ((3/4) - u)^6 + 376063548637009841664 * (u - (1/2))^15 * ((3/4) - u)^5 + 116795901149244161040 * (u - (1/2))^16 * ((3/4) - u)^4 + 26554665884137076448 * (u - (1/2))^17 * ((3/4) - u)^3 + 4172905865427153848 * (u - (1/2))^18 * ((3/4) - u)^2 + 407051947453397400 * (u - (1/2))^19 * ((3/4) - u)^1 + 18744349579105101 * (u - (1/2))^20 * ((3/4) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 262144 / 34461632205 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 262144 / 34461632205 - basis u := by
    have hid : (18744349579105101 * (u - (3/4))^0 * ((1) - u)^20 + 342722035710806640 * (u - (3/4))^1 * ((1) - u)^19 + 2950637542317929408 * (u - (3/4))^2 * ((1) - u)^18 + 16194881374555161600 * (u - (3/4))^3 * ((1) - u)^17 + 65350933443492501504 * (u - (3/4))^4 * ((1) - u)^16 + 212259631389056434176 * (u - (3/4))^5 * ((1) - u)^15 + 583036018300572139520 * (u - (3/4))^6 * ((1) - u)^14 + 1363688557550862598144 * (u - (3/4))^7 * ((1) - u)^13 + 2658434207820032245760 * (u - (3/4))^8 * ((1) - u)^12 + 4195664748527193423872 * (u - (3/4))^9 * ((1) - u)^11 + 5217672953499819704320 * (u - (3/4))^10 * ((1) - u)^10 + 4977065648036920688640 * (u - (3/4))^11 * ((1) - u)^9 + 3517982484993172045824 * (u - (3/4))^12 * ((1) - u)^8 + 1741695753600431554560 * (u - (3/4))^13 * ((1) - u)^7 + 540435596866970714112 * (u - (3/4))^14 * ((1) - u)^6 + 80824695137534738432 * (u - (3/4))^15 * ((1) - u)^5 + 7955186529284915200 * (u - (3/4))^16 * ((1) - u)^4 + 11081106883145105408 * (u - (3/4))^17 * ((1) - u)^3 + 5989787504402759680 * (u - (3/4))^18 * ((1) - u)^2 + 1008806316530991104 * (u - (3/4))^19 * ((1) - u)^1 + 0 * (u - (3/4))^20 * ((1) - u)^0) / 2297442147 = 262144/34461632205 - (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval1 {u : ℝ} (ha : (-1 : ℝ) ≤ u) (hb : u ≤ (-3/4 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (37778931862957161709568 * (u - (-1))^0 * ((-3/4) - u)^28 + 66113130760175032991744 * (u - (-1))^1 * ((-3/4) - u)^27 + 458659844648714291380224 * (u - (-1))^2 * ((-3/4) - u)^26 + 37997488886742472477114368 * (u - (-1))^3 * ((-3/4) - u)^25 + 458153343173310411366727680 * (u - (-1))^4 * ((-3/4) - u)^24 + 2866730559001489993786982400 * (u - (-1))^5 * ((-3/4) - u)^23 + 11769239577797102955889950720 * (u - (-1))^6 * ((-3/4) - u)^22 + 34986778309623478598825410560 * (u - (-1))^7 * ((-3/4) - u)^21 + 79610103797121147550102978560 * (u - (-1))^8 * ((-3/4) - u)^20 + 144331801311257332039569899520 * (u - (-1))^9 * ((-3/4) - u)^19 + 216842694542325561281803714560 * (u - (-1))^10 * ((-3/4) - u)^18 + 283553282070166807199990415360 * (u - (-1))^11 * ((-3/4) - u)^17 + 342604278776671067710811013120 * (u - (-1))^12 * ((-3/4) - u)^16 + 401135549575718645667358310400 * (u - (-1))^13 * ((-3/4) - u)^15 + 456025838650630990139259617280 * (u - (-1))^14 * ((-3/4) - u)^14 + 483525224201319969574071828480 * (u - (-1))^15 * ((-3/4) - u)^13 + 456325088897269910685572136960 * (u - (-1))^16 * ((-3/4) - u)^12 + 371204028405528831133011148800 * (u - (-1))^17 * ((-3/4) - u)^11 + 255672404964207806863732899840 * (u - (-1))^18 * ((-3/4) - u)^10 + 147598985121653790562839429120 * (u - (-1))^19 * ((-3/4) - u)^9 + 70877533465082880678457835520 * (u - (-1))^20 * ((-3/4) - u)^8 + 28079538553900140830132797440 * (u - (-1))^21 * ((-3/4) - u)^7 + 9077660504847096001403289600 * (u - (-1))^22 * ((-3/4) - u)^6 + 2357498160632462696510914560 * (u - (-1))^23 * ((-3/4) - u)^5 + 480545884863523764124385280 * (u - (-1))^24 * ((-3/4) - u)^4 + 74173460657245344241287168 * (u - (-1))^25 * ((-3/4) - u)^3 + 8168625283229561528254464 * (u - (-1))^26 * ((-3/4) - u)^2 + 573489058895701340585984 * (u - (-1))^27 * ((-3/4) - u)^1 + 19352486452713683222528 * (u - (-1))^28 * ((-3/4) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (295295508616846973 * (u - (-3/4))^0 * ((-1/2) - u)^20 + 5423435834267508760 * (u - (-3/4))^1 * ((-1/2) - u)^19 + 46933954956243155000 * (u - (-3/4))^2 * ((-1/2) - u)^18 + 258845269363846629600 * (u - (-3/4))^3 * ((-1/2) - u)^17 + 1041013827671424383760 * (u - (-3/4))^4 * ((-1/2) - u)^16 + 3296494274157130132992 * (u - (-3/4))^5 * ((-1/2) - u)^15 + 8555029801170772769280 * (u - (-3/4))^6 * ((-1/2) - u)^14 + 18432549246147430348800 * (u - (-3/4))^7 * ((-1/2) - u)^13 + 32887687569175069862400 * (u - (-3/4))^8 * ((-1/2) - u)^12 + 48228547678594767278080 * (u - (-3/4))^9 * ((-1/2) - u)^11 + 57722107402399798611968 * (u - (-3/4))^10 * ((-1/2) - u)^10 + 56069617873883875655680 * (u - (-3/4))^11 * ((-1/2) - u)^9 + 43977992445103162368000 * (u - (-3/4))^12 * ((-1/2) - u)^8 + 27680792727251514163200 * (u - (-3/4))^13 * ((-1/2) - u)^7 + 13858468026318266695680 * (u - (-3/4))^14 * ((-1/2) - u)^6 + 5445428520611772628992 * (u - (-3/4))^15 * ((-1/2) - u)^5 + 1644858579279739944960 * (u - (-3/4))^16 * ((-1/2) - u)^4 + 369488941573983436800 * (u - (-3/4))^17 * ((-1/2) - u)^3 + 58323800097279180800 * (u - (-3/4))^18 * ((-1/2) - u)^2 + 5797026249110978560 * (u - (-3/4))^19 * ((-1/2) - u)^1 + 274292021786574848 * (u - (-3/4))^20 * ((-1/2) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (274292021786574848 * (u - (-1/2))^0 * ((-1/4) - u)^20 + 5174654622352015360 * (u - (-1/2))^1 * ((-1/4) - u)^19 + 46498739188858880000 * (u - (-1/2))^2 * ((-1/4) - u)^18 + 266545146229720350720 * (u - (-1/2))^3 * ((-1/4) - u)^17 + 1100970271086138163200 * (u - (-1/2))^4 * ((-1/4) - u)^16 + 3501401155194768064512 * (u - (-1/2))^5 * ((-1/4) - u)^15 + 8910622798009409863680 * (u - (-1/2))^6 * ((-1/4) - u)^14 + 18534496342613429452800 * (u - (-1/2))^7 * ((-1/4) - u)^13 + 31818488453016048476160 * (u - (-1/2))^8 * ((-1/4) - u)^12 + 45195788346632638873600 * (u - (-1/2))^9 * ((-1/4) - u)^11 + 53029584516845055561728 * (u - (-1/2))^10 * ((-1/4) - u)^10 + 51185919094686245908480 * (u - (-1/2))^11 * ((-1/4) - u)^9 + 40399625944065668467200 * (u - (-1/2))^12 * ((-1/4) - u)^8 + 25860483388048211650560 * (u - (-1/2))^13 * ((-1/4) - u)^7 + 13274811535030816934400 * (u - (-1/2))^14 * ((-1/4) - u)^6 + 5377995265944338115072 * (u - (-1/2))^15 * ((-1/4) - u)^5 + 1679804661309198796560 * (u - (-1/2))^16 * ((-1/4) - u)^4 + 390246292000465821600 * (u - (-1/2))^17 * ((-1/4) - u)^3 + 63532714953522252920 * (u - (-1/2))^18 * ((-1/4) - u)^2 + 6475803642052630600 * (u - (-1/2))^19 * ((-1/4) - u)^1 + 311564122180544813 * (u - (-1/2))^20 * ((-1/4) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (311564122180544813 * (u - (-1/4))^0 * ((0) - u)^20 + 5986761245169161920 * (u - (-1/4))^1 * ((0) - u)^19 + 54240909412736348000 * (u - (-1/4))^2 * ((0) - u)^18 + 308946549448904647680 * (u - (-1/4))^3 * ((0) - u)^17 + 1245473203092821141760 * (u - (-1/4))^4 * ((0) - u)^16 + 3795580407943281180672 * (u - (-1/4))^5 * ((0) - u)^15 + 9120878679762578472960 * (u - (-1/4))^6 * ((0) - u)^14 + 17785379829362432409600 * (u - (-1/4))^7 * ((0) - u)^13 + 28684065929811439779840 * (u - (-1/4))^8 * ((0) - u)^12 + 38687464141323375738880 * (u - (-1/4))^9 * ((0) - u)^11 + 43811885301231547056128 * (u - (-1/4))^10 * ((0) - u)^10 + 41576616450319565455360 * (u - (-1/4))^11 * ((0) - u)^9 + 32839169173688313446400 * (u - (-1/4))^12 * ((0) - u)^8 + 21357533053971584778240 * (u - (-1/4))^13 * ((0) - u)^7 + 11271857000464389242880 * (u - (-1/4))^14 * ((0) - u)^6 + 4735184922097244700672 * (u - (-1/4))^15 * ((0) - u)^5 + 1541985106044408299520 * (u - (-1/4))^16 * ((0) - u)^4 + 374479882165420032000 * (u - (-1/4))^17 * ((0) - u)^3 + 63746428936839495680 * (u - (-1/4))^18 * ((0) - u)^2 + 6780314374541148160 * (u - (-1/4))^19 * ((0) - u)^1 + 339015718727057408 * (u - (-1/4))^20 * ((0) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (339015718727057408 * (u - (0))^0 * ((1/4) - u)^20 + 6780314374541148160 * (u - (0))^1 * ((1/4) - u)^19 + 63746428936839495680 * (u - (0))^2 * ((1/4) - u)^18 + 374479882165420032000 * (u - (0))^3 * ((1/4) - u)^17 + 1541985106044408299520 * (u - (0))^4 * ((1/4) - u)^16 + 4735184922097244700672 * (u - (0))^5 * ((1/4) - u)^15 + 11271857000464389242880 * (u - (0))^6 * ((1/4) - u)^14 + 21357533053971584778240 * (u - (0))^7 * ((1/4) - u)^13 + 32839169173688313446400 * (u - (0))^8 * ((1/4) - u)^12 + 41576616450319565455360 * (u - (0))^9 * ((1/4) - u)^11 + 43811885301231547056128 * (u - (0))^10 * ((1/4) - u)^10 + 38687464141323375738880 * (u - (0))^11 * ((1/4) - u)^9 + 28684065929811439779840 * (u - (0))^12 * ((1/4) - u)^8 + 17785379829362432409600 * (u - (0))^13 * ((1/4) - u)^7 + 9120878679762578472960 * (u - (0))^14 * ((1/4) - u)^6 + 3795580407943281180672 * (u - (0))^15 * ((1/4) - u)^5 + 1245473203092821141760 * (u - (0))^16 * ((1/4) - u)^4 + 308946549448904647680 * (u - (0))^17 * ((1/4) - u)^3 + 54240909412736348000 * (u - (0))^18 * ((1/4) - u)^2 + 5986761245169161920 * (u - (0))^19 * ((1/4) - u)^1 + 311564122180544813 * (u - (0))^20 * ((1/4) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (311564122180544813 * (u - (1/4))^0 * ((1/2) - u)^20 + 6475803642052630600 * (u - (1/4))^1 * ((1/2) - u)^19 + 63532714953522252920 * (u - (1/4))^2 * ((1/2) - u)^18 + 390246292000465821600 * (u - (1/4))^3 * ((1/2) - u)^17 + 1679804661309198796560 * (u - (1/4))^4 * ((1/2) - u)^16 + 5377995265944338115072 * (u - (1/4))^5 * ((1/2) - u)^15 + 13274811535030816934400 * (u - (1/4))^6 * ((1/2) - u)^14 + 25860483388048211650560 * (u - (1/4))^7 * ((1/2) - u)^13 + 40399625944065668467200 * (u - (1/4))^8 * ((1/2) - u)^12 + 51185919094686245908480 * (u - (1/4))^9 * ((1/2) - u)^11 + 53029584516845055561728 * (u - (1/4))^10 * ((1/2) - u)^10 + 45195788346632638873600 * (u - (1/4))^11 * ((1/2) - u)^9 + 31818488453016048476160 * (u - (1/4))^12 * ((1/2) - u)^8 + 18534496342613429452800 * (u - (1/4))^13 * ((1/2) - u)^7 + 8910622798009409863680 * (u - (1/4))^14 * ((1/2) - u)^6 + 3501401155194768064512 * (u - (1/4))^15 * ((1/2) - u)^5 + 1100970271086138163200 * (u - (1/4))^16 * ((1/2) - u)^4 + 266545146229720350720 * (u - (1/4))^17 * ((1/2) - u)^3 + 46498739188858880000 * (u - (1/4))^18 * ((1/2) - u)^2 + 5174654622352015360 * (u - (1/4))^19 * ((1/2) - u)^1 + 274292021786574848 * (u - (1/4))^20 * ((1/2) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (274292021786574848 * (u - (1/2))^0 * ((3/4) - u)^20 + 5797026249110978560 * (u - (1/2))^1 * ((3/4) - u)^19 + 58323800097279180800 * (u - (1/2))^2 * ((3/4) - u)^18 + 369488941573983436800 * (u - (1/2))^3 * ((3/4) - u)^17 + 1644858579279739944960 * (u - (1/2))^4 * ((3/4) - u)^16 + 5445428520611772628992 * (u - (1/2))^5 * ((3/4) - u)^15 + 13858468026318266695680 * (u - (1/2))^6 * ((3/4) - u)^14 + 27680792727251514163200 * (u - (1/2))^7 * ((3/4) - u)^13 + 43977992445103162368000 * (u - (1/2))^8 * ((3/4) - u)^12 + 56069617873883875655680 * (u - (1/2))^9 * ((3/4) - u)^11 + 57722107402399798611968 * (u - (1/2))^10 * ((3/4) - u)^10 + 48228547678594767278080 * (u - (1/2))^11 * ((3/4) - u)^9 + 32887687569175069862400 * (u - (1/2))^12 * ((3/4) - u)^8 + 18432549246147430348800 * (u - (1/2))^13 * ((3/4) - u)^7 + 8555029801170772769280 * (u - (1/2))^14 * ((3/4) - u)^6 + 3296494274157130132992 * (u - (1/2))^15 * ((3/4) - u)^5 + 1041013827671424383760 * (u - (1/2))^16 * ((3/4) - u)^4 + 258845269363846629600 * (u - (1/2))^17 * ((3/4) - u)^3 + 46933954956243155000 * (u - (1/2))^18 * ((3/4) - u)^2 + 5423435834267508760 * (u - (1/2))^19 * ((3/4) - u)^1 + 295295508616846973 * (u - (1/2))^20 * ((3/4) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    -262144 / 34461632205 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 262144 / 34461632205 := by
    have hid : (19352486452713683222528 * (u - (3/4))^0 * ((1) - u)^28 + 573489058895701340585984 * (u - (3/4))^1 * ((1) - u)^27 + 8168625283229561528254464 * (u - (3/4))^2 * ((1) - u)^26 + 74173460657245344241287168 * (u - (3/4))^3 * ((1) - u)^25 + 480545884863523764124385280 * (u - (3/4))^4 * ((1) - u)^24 + 2357498160632462696510914560 * (u - (3/4))^5 * ((1) - u)^23 + 9077660504847096001403289600 * (u - (3/4))^6 * ((1) - u)^22 + 28079538553900140830132797440 * (u - (3/4))^7 * ((1) - u)^21 + 70877533465082880678457835520 * (u - (3/4))^8 * ((1) - u)^20 + 147598985121653790562839429120 * (u - (3/4))^9 * ((1) - u)^19 + 255672404964207806863732899840 * (u - (3/4))^10 * ((1) - u)^18 + 371204028405528831133011148800 * (u - (3/4))^11 * ((1) - u)^17 + 456325088897269910685572136960 * (u - (3/4))^12 * ((1) - u)^16 + 483525224201319969574071828480 * (u - (3/4))^13 * ((1) - u)^15 + 456025838650630990139259617280 * (u - (3/4))^14 * ((1) - u)^14 + 401135549575718645667358310400 * (u - (3/4))^15 * ((1) - u)^13 + 342604278776671067710811013120 * (u - (3/4))^16 * ((1) - u)^12 + 283553282070166807199990415360 * (u - (3/4))^17 * ((1) - u)^11 + 216842694542325561281803714560 * (u - (3/4))^18 * ((1) - u)^10 + 144331801311257332039569899520 * (u - (3/4))^19 * ((1) - u)^9 + 79610103797121147550102978560 * (u - (3/4))^20 * ((1) - u)^8 + 34986778309623478598825410560 * (u - (3/4))^21 * ((1) - u)^7 + 11769239577797102955889950720 * (u - (3/4))^22 * ((1) - u)^6 + 2866730559001489993786982400 * (u - (3/4))^23 * ((1) - u)^5 + 458153343173310411366727680 * (u - (3/4))^24 * ((1) - u)^4 + 37997488886742472477114368 * (u - (3/4))^25 * ((1) - u)^3 + 458659844648714291380224 * (u - (3/4))^26 * ((1) - u)^2 + 66113130760175032991744 * (u - (3/4))^27 * ((1) - u)^1 + 37778931862957161709568 * (u - (3/4))^28 * ((1) - u)^0) / 34461632205 = (u^20 - 190*u^18/39 + 4845*u^16/481 - 38760*u^14/3367 + 3230*u^12/407 - 3876*u^10/1147 + 29070*u^8/33263 - 12920*u^6/99789 + 323*u^4/33263 - 646*u^2/2295147 + 323/240990435) + 262144/34461632205 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 262144 / 34461632205 := by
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

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -262144 / 34461632205 ≤ basis u := by
  rw [abs_le] at hu
  by_cases h1 : u ≤ (-3/4 : ℝ)
  · exact basis_ge_interval1 hu.1 h1
  · by_cases h2 : u ≤ (-1/2 : ℝ)
    · exact basis_ge_interval2 (by linarith) h2
    · by_cases h3 : u ≤ (-1/4 : ℝ)
      · exact basis_ge_interval3 (by linarith) h3
      · by_cases h4 : u ≤ (0 : ℝ)
        · exact basis_ge_interval4 (by linarith) h4
        · by_cases h5 : u ≤ (1/4 : ℝ)
          · exact basis_ge_interval5 (by linarith) h5
          · by_cases h6 : u ≤ (1/2 : ℝ)
            · exact basis_ge_interval6 (by linarith) h6
            · by_cases h7 : u ≤ (3/4 : ℝ)
              · exact basis_ge_interval7 (by linarith) h7
              · exact basis_ge_interval8 (by linarith) hu.2

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 262144 / 34461632205 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 - 5/39*y^19 + 285/962*y^17 - 1292/3367*y^15 + 1615/5291*y^13 - 1938/12617*y^11 + 1615/33263*y^9 - 6460/698523*y^7 + 323/332630*y^5 - 323/6885441*y^3 + 323/481980870*y)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-5)).div_const (39))).add ((((hasDerivAt_id x).pow 17).const_mul (285)).div_const (962))).add ((((hasDerivAt_id x).pow 15).const_mul (-1292)).div_const (3367))).add ((((hasDerivAt_id x).pow 13).const_mul (1615)).div_const (5291))).add ((((hasDerivAt_id x).pow 11).const_mul (-1938)).div_const (12617))).add ((((hasDerivAt_id x).pow 9).const_mul (1615)).div_const (33263))).add ((((hasDerivAt_id x).pow 7).const_mul (-6460)).div_const (698523))).add ((((hasDerivAt_id x).pow 5).const_mul (323)).div_const (332630))).add ((((hasDerivAt_id x).pow 3).const_mul (-323)).div_const (6885441))).add ((((hasDerivAt_id x).pow 1).const_mul (323)).div_const (481980870)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 - 19/156*y^20 + 1615/5772*y^18 - 4845/13468*y^16 + 1615/5698*y^14 - 323/2294*y^12 + 2907/66526*y^10 - 1615/199578*y^8 + 323/399156*y^6 - 323/9180588*y^4 + 323/963961740*y^2)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-19)).div_const (156))).add ((((hasDerivAt_id x).pow 18).const_mul (1615)).div_const (5772))).add ((((hasDerivAt_id x).pow 16).const_mul (-4845)).div_const (13468))).add ((((hasDerivAt_id x).pow 14).const_mul (1615)).div_const (5698))).add ((((hasDerivAt_id x).pow 12).const_mul (-323)).div_const (2294))).add ((((hasDerivAt_id x).pow 10).const_mul (2907)).div_const (66526))).add ((((hasDerivAt_id x).pow 8).const_mul (-1615)).div_const (199578))).add ((((hasDerivAt_id x).pow 6).const_mul (323)).div_const (399156))).add ((((hasDerivAt_id x).pow 4).const_mul (-323)).div_const (9180588))).add ((((hasDerivAt_id x).pow 2).const_mul (323)).div_const (963961740)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 - 95/819*y^21 + 255/962*y^19 - 1140/3367*y^17 + 323/1221*y^15 - 1938/14911*y^13 + 14535/365893*y^11 - 6460/898101*y^9 + 323/465682*y^7 - 323/11475735*y^5 + 323/1445942610*y^3)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-95)).div_const (819))).add ((((hasDerivAt_id x).pow 19).const_mul (255)).div_const (962))).add ((((hasDerivAt_id x).pow 17).const_mul (-1140)).div_const (3367))).add ((((hasDerivAt_id x).pow 15).const_mul (323)).div_const (1221))).add ((((hasDerivAt_id x).pow 13).const_mul (-1938)).div_const (14911))).add ((((hasDerivAt_id x).pow 11).const_mul (14535)).div_const (365893))).add ((((hasDerivAt_id x).pow 9).const_mul (-6460)).div_const (898101))).add ((((hasDerivAt_id x).pow 7).const_mul (323)).div_const (465682))).add ((((hasDerivAt_id x).pow 5).const_mul (-323)).div_const (11475735))).add ((((hasDerivAt_id x).pow 3).const_mul (323)).div_const (1445942610)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 95/858*y^22 + 969/3848*y^20 - 3230/10101*y^18 + 1615/6512*y^16 - 969/8029*y^14 + 4845/133052*y^12 - 646/99789*y^10 + 323/532208*y^8 - 323/13770882*y^6 + 323/1927923480*y^4)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-95)).div_const (858))).add ((((hasDerivAt_id x).pow 20).const_mul (969)).div_const (3848))).add ((((hasDerivAt_id x).pow 18).const_mul (-3230)).div_const (10101))).add ((((hasDerivAt_id x).pow 16).const_mul (1615)).div_const (6512))).add ((((hasDerivAt_id x).pow 14).const_mul (-969)).div_const (8029))).add ((((hasDerivAt_id x).pow 12).const_mul (4845)).div_const (133052))).add ((((hasDerivAt_id x).pow 10).const_mul (-646)).div_const (99789))).add ((((hasDerivAt_id x).pow 8).const_mul (323)).div_const (532208))).add ((((hasDerivAt_id x).pow 6).const_mul (-323)).div_const (13770882))).add ((((hasDerivAt_id x).pow 4).const_mul (323)).div_const (1927923480)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 95/897*y^23 + 1615/6734*y^21 - 1020/3367*y^19 + 95/407*y^17 - 646/5735*y^15 + 14535/432419*y^13 - 6460/1097679*y^11 + 323/598734*y^9 - 323/16066029*y^7 + 323/2409904350*y^5)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-95)).div_const (897))).add ((((hasDerivAt_id x).pow 21).const_mul (1615)).div_const (6734))).add ((((hasDerivAt_id x).pow 19).const_mul (-1020)).div_const (3367))).add ((((hasDerivAt_id x).pow 17).const_mul (95)).div_const (407))).add ((((hasDerivAt_id x).pow 15).const_mul (-646)).div_const (5735))).add ((((hasDerivAt_id x).pow 13).const_mul (14535)).div_const (432419))).add ((((hasDerivAt_id x).pow 11).const_mul (-6460)).div_const (1097679))).add ((((hasDerivAt_id x).pow 9).const_mul (323)).div_const (598734))).add ((((hasDerivAt_id x).pow 7).const_mul (-323)).div_const (16066029))).add ((((hasDerivAt_id x).pow 5).const_mul (323)).div_const (2409904350)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 95/936*y^24 + 4845/21164*y^22 - 969/3367*y^20 + 1615/7326*y^18 - 969/9176*y^16 + 14535/465682*y^14 - 1615/299367*y^12 + 323/665260*y^10 - 323/18361176*y^8 + 323/2891885220*y^6)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-95)).div_const (936))).add ((((hasDerivAt_id x).pow 22).const_mul (4845)).div_const (21164))).add ((((hasDerivAt_id x).pow 20).const_mul (-969)).div_const (3367))).add ((((hasDerivAt_id x).pow 18).const_mul (1615)).div_const (7326))).add ((((hasDerivAt_id x).pow 16).const_mul (-969)).div_const (9176))).add ((((hasDerivAt_id x).pow 14).const_mul (14535)).div_const (465682))).add ((((hasDerivAt_id x).pow 12).const_mul (-1615)).div_const (299367))).add ((((hasDerivAt_id x).pow 10).const_mul (323)).div_const (665260))).add ((((hasDerivAt_id x).pow 8).const_mul (-323)).div_const (18361176))).add ((((hasDerivAt_id x).pow 6).const_mul (323)).div_const (2891885220)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 19/195*y^25 + 4845/22126*y^23 - 6460/23569*y^21 + 85/407*y^19 - 114/1147*y^17 + 969/33263*y^15 - 6460/1297257*y^13 + 323/731786*y^11 - 323/20656323*y^9 + 323/3373866090*y^7)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-19)).div_const (195))).add ((((hasDerivAt_id x).pow 23).const_mul (4845)).div_const (22126))).add ((((hasDerivAt_id x).pow 21).const_mul (-6460)).div_const (23569))).add ((((hasDerivAt_id x).pow 19).const_mul (85)).div_const (407))).add ((((hasDerivAt_id x).pow 17).const_mul (-114)).div_const (1147))).add ((((hasDerivAt_id x).pow 15).const_mul (969)).div_const (33263))).add ((((hasDerivAt_id x).pow 13).const_mul (-6460)).div_const (1297257))).add ((((hasDerivAt_id x).pow 11).const_mul (323)).div_const (731786))).add ((((hasDerivAt_id x).pow 9).const_mul (-323)).div_const (20656323))).add ((((hasDerivAt_id x).pow 7).const_mul (323)).div_const (3373866090)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 95/1014*y^26 + 1615/7696*y^24 - 9690/37037*y^22 + 323/1628*y^20 - 323/3441*y^18 + 14535/532208*y^16 - 3230/698523*y^14 + 323/798312*y^12 - 323/22951470*y^10 + 323/3855846960*y^8)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-95)).div_const (1014))).add ((((hasDerivAt_id x).pow 24).const_mul (1615)).div_const (7696))).add ((((hasDerivAt_id x).pow 22).const_mul (-9690)).div_const (37037))).add ((((hasDerivAt_id x).pow 20).const_mul (323)).div_const (1628))).add ((((hasDerivAt_id x).pow 18).const_mul (-323)).div_const (3441))).add ((((hasDerivAt_id x).pow 16).const_mul (14535)).div_const (532208))).add ((((hasDerivAt_id x).pow 14).const_mul (-3230)).div_const (698523))).add ((((hasDerivAt_id x).pow 12).const_mul (323)).div_const (798312))).add ((((hasDerivAt_id x).pow 10).const_mul (-323)).div_const (22951470))).add ((((hasDerivAt_id x).pow 8).const_mul (323)).div_const (3855846960)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 95/1053*y^27 + 969/4810*y^25 - 19380/77441*y^23 + 1615/8547*y^21 - 102/1147*y^19 + 855/33263*y^17 - 1292/299367*y^15 + 323/864838*y^13 - 323/25246617*y^11 + 323/4337827830*y^9)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-95)).div_const (1053))).add ((((hasDerivAt_id x).pow 25).const_mul (969)).div_const (4810))).add ((((hasDerivAt_id x).pow 23).const_mul (-19380)).div_const (77441))).add ((((hasDerivAt_id x).pow 21).const_mul (1615)).div_const (8547))).add ((((hasDerivAt_id x).pow 19).const_mul (-102)).div_const (1147))).add ((((hasDerivAt_id x).pow 17).const_mul (855)).div_const (33263))).add ((((hasDerivAt_id x).pow 15).const_mul (-1292)).div_const (299367))).add ((((hasDerivAt_id x).pow 13).const_mul (323)).div_const (864838))).add ((((hasDerivAt_id x).pow 11).const_mul (-323)).div_const (25246617))).add ((((hasDerivAt_id x).pow 9).const_mul (323)).div_const (4337827830)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 95/1092*y^28 + 4845/25012*y^26 - 1615/6734*y^24 + 1615/8954*y^22 - 969/11470*y^20 + 1615/66526*y^18 - 1615/399156*y^16 + 323/931364*y^14 - 323/27541764*y^12 + 323/4819808700*y^10)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-95)).div_const (1092))).add ((((hasDerivAt_id x).pow 26).const_mul (4845)).div_const (25012))).add ((((hasDerivAt_id x).pow 24).const_mul (-1615)).div_const (6734))).add ((((hasDerivAt_id x).pow 22).const_mul (1615)).div_const (8954))).add ((((hasDerivAt_id x).pow 20).const_mul (-969)).div_const (11470))).add ((((hasDerivAt_id x).pow 18).const_mul (1615)).div_const (66526))).add ((((hasDerivAt_id x).pow 16).const_mul (-1615)).div_const (399156))).add ((((hasDerivAt_id x).pow 14).const_mul (323)).div_const (931364))).add ((((hasDerivAt_id x).pow 12).const_mul (-323)).div_const (27541764))).add ((((hasDerivAt_id x).pow 10).const_mul (323)).div_const (4819808700)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 95/1131*y^29 + 1615/8658*y^27 - 3876/16835*y^25 + 1615/9361*y^23 - 646/8029*y^21 + 765/33263*y^19 - 380/99789*y^17 + 323/997890*y^15 - 323/29836911*y^13 + 323/5301789570*y^11)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-95)).div_const (1131))).add ((((hasDerivAt_id x).pow 27).const_mul (1615)).div_const (8658))).add ((((hasDerivAt_id x).pow 25).const_mul (-3876)).div_const (16835))).add ((((hasDerivAt_id x).pow 23).const_mul (1615)).div_const (9361))).add ((((hasDerivAt_id x).pow 21).const_mul (-646)).div_const (8029))).add ((((hasDerivAt_id x).pow 19).const_mul (765)).div_const (33263))).add ((((hasDerivAt_id x).pow 17).const_mul (-380)).div_const (99789))).add ((((hasDerivAt_id x).pow 15).const_mul (323)).div_const (997890))).add ((((hasDerivAt_id x).pow 13).const_mul (-323)).div_const (29836911))).add ((((hasDerivAt_id x).pow 11).const_mul (323)).div_const (5301789570)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 19/234*y^30 + 4845/26936*y^28 - 9690/43771*y^26 + 1615/9768*y^24 - 969/12617*y^22 + 2907/133052*y^20 - 3230/898101*y^18 + 323/1064416*y^16 - 323/32132058*y^14 + 323/5783770440*y^12)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-19)).div_const (234))).add ((((hasDerivAt_id x).pow 28).const_mul (4845)).div_const (26936))).add ((((hasDerivAt_id x).pow 26).const_mul (-9690)).div_const (43771))).add ((((hasDerivAt_id x).pow 24).const_mul (1615)).div_const (9768))).add ((((hasDerivAt_id x).pow 22).const_mul (-969)).div_const (12617))).add ((((hasDerivAt_id x).pow 20).const_mul (2907)).div_const (133052))).add ((((hasDerivAt_id x).pow 18).const_mul (-3230)).div_const (898101))).add ((((hasDerivAt_id x).pow 16).const_mul (323)).div_const (1064416))).add ((((hasDerivAt_id x).pow 14).const_mul (-323)).div_const (32132058))).add ((((hasDerivAt_id x).pow 12).const_mul (323)).div_const (5783770440)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 95/1209*y^31 + 4845/27898*y^29 - 6460/30303*y^27 + 323/2035*y^25 - 1938/26381*y^23 + 4845/232841*y^21 - 340/99789*y^19 + 19/66526*y^17 - 323/34427205*y^15 + 323/6265751310*y^13)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-95)).div_const (1209))).add ((((hasDerivAt_id x).pow 29).const_mul (4845)).div_const (27898))).add ((((hasDerivAt_id x).pow 27).const_mul (-6460)).div_const (30303))).add ((((hasDerivAt_id x).pow 25).const_mul (323)).div_const (2035))).add ((((hasDerivAt_id x).pow 23).const_mul (-1938)).div_const (26381))).add ((((hasDerivAt_id x).pow 21).const_mul (4845)).div_const (232841))).add ((((hasDerivAt_id x).pow 19).const_mul (-340)).div_const (99789))).add ((((hasDerivAt_id x).pow 17).const_mul (19)).div_const (66526))).add ((((hasDerivAt_id x).pow 15).const_mul (-323)).div_const (34427205))).add ((((hasDerivAt_id x).pow 13).const_mul (323)).div_const (6265751310)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 95/1248*y^32 + 323/1924*y^30 - 4845/23569*y^28 + 1615/10582*y^26 - 323/4588*y^24 + 14535/731786*y^22 - 323/99789*y^20 + 323/1197468*y^18 - 323/36722352*y^16 + 323/6747732180*y^14)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-95)).div_const (1248))).add ((((hasDerivAt_id x).pow 30).const_mul (323)).div_const (1924))).add ((((hasDerivAt_id x).pow 28).const_mul (-4845)).div_const (23569))).add ((((hasDerivAt_id x).pow 26).const_mul (1615)).div_const (10582))).add ((((hasDerivAt_id x).pow 24).const_mul (-323)).div_const (4588))).add ((((hasDerivAt_id x).pow 22).const_mul (14535)).div_const (731786))).add ((((hasDerivAt_id x).pow 20).const_mul (-323)).div_const (99789))).add ((((hasDerivAt_id x).pow 18).const_mul (323)).div_const (1197468))).add ((((hasDerivAt_id x).pow 16).const_mul (-323)).div_const (36722352))).add ((((hasDerivAt_id x).pow 14).const_mul (323)).div_const (6747732180)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 95/1287*y^33 + 4845/29822*y^31 - 19380/97643*y^29 + 1615/10989*y^27 - 1938/28675*y^25 + 14535/765049*y^23 - 6460/2095569*y^21 + 17/66526*y^19 - 19/2295147*y^17 + 323/7229713050*y^15)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-95)).div_const (1287))).add ((((hasDerivAt_id x).pow 31).const_mul (4845)).div_const (29822))).add ((((hasDerivAt_id x).pow 29).const_mul (-19380)).div_const (97643))).add ((((hasDerivAt_id x).pow 27).const_mul (1615)).div_const (10989))).add ((((hasDerivAt_id x).pow 25).const_mul (-1938)).div_const (28675))).add ((((hasDerivAt_id x).pow 23).const_mul (14535)).div_const (765049))).add ((((hasDerivAt_id x).pow 21).const_mul (-6460)).div_const (2095569))).add ((((hasDerivAt_id x).pow 19).const_mul (17)).div_const (66526))).add ((((hasDerivAt_id x).pow 17).const_mul (-19)).div_const (2295147))).add ((((hasDerivAt_id x).pow 15).const_mul (323)).div_const (7229713050)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 15 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 95/1326*y^34 + 4845/30784*y^32 - 646/3367*y^30 + 1615/11396*y^28 - 969/14911*y^26 + 4845/266104*y^24 - 3230/1097679*y^22 + 323/1330520*y^20 - 323/41312646*y^18 + 323/7711693920*y^16)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-95)).div_const (1326))).add ((((hasDerivAt_id x).pow 32).const_mul (4845)).div_const (30784))).add ((((hasDerivAt_id x).pow 30).const_mul (-646)).div_const (3367))).add ((((hasDerivAt_id x).pow 28).const_mul (1615)).div_const (11396))).add ((((hasDerivAt_id x).pow 26).const_mul (-969)).div_const (14911))).add ((((hasDerivAt_id x).pow 24).const_mul (4845)).div_const (266104))).add ((((hasDerivAt_id x).pow 22).const_mul (-3230)).div_const (1097679))).add ((((hasDerivAt_id x).pow 20).const_mul (323)).div_const (1330520))).add ((((hasDerivAt_id x).pow 18).const_mul (-323)).div_const (41312646))).add ((((hasDerivAt_id x).pow 16).const_mul (323)).div_const (7711693920)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 19/273*y^35 + 1615/10582*y^33 - 19380/104377*y^31 + 1615/11803*y^29 - 646/10323*y^27 + 2907/166315*y^25 - 6460/2295147*y^23 + 323/1397046*y^21 - 17/2295147*y^19 + 19/481980870*y^17)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-19)).div_const (273))).add ((((hasDerivAt_id x).pow 33).const_mul (1615)).div_const (10582))).add ((((hasDerivAt_id x).pow 31).const_mul (-19380)).div_const (104377))).add ((((hasDerivAt_id x).pow 29).const_mul (1615)).div_const (11803))).add ((((hasDerivAt_id x).pow 27).const_mul (-646)).div_const (10323))).add ((((hasDerivAt_id x).pow 25).const_mul (2907)).div_const (166315))).add ((((hasDerivAt_id x).pow 23).const_mul (-6460)).div_const (2295147))).add ((((hasDerivAt_id x).pow 21).const_mul (323)).div_const (1397046))).add ((((hasDerivAt_id x).pow 19).const_mul (-17)).div_const (2295147))).add ((((hasDerivAt_id x).pow 17).const_mul (19)).div_const (481980870)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment17 :
    ∫ u in (-1)..(1 : ℝ), u ^ 17 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 95/1404*y^36 + 285/1924*y^34 - 4845/26936*y^32 + 323/2442*y^30 - 969/16058*y^28 + 14535/864838*y^26 - 1615/598734*y^24 + 323/1463572*y^22 - 323/45902940*y^20 + 323/8675655660*y^18)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-95)).div_const (1404))).add ((((hasDerivAt_id x).pow 34).const_mul (285)).div_const (1924))).add ((((hasDerivAt_id x).pow 32).const_mul (-4845)).div_const (26936))).add ((((hasDerivAt_id x).pow 30).const_mul (323)).div_const (2442))).add ((((hasDerivAt_id x).pow 28).const_mul (-969)).div_const (16058))).add ((((hasDerivAt_id x).pow 26).const_mul (14535)).div_const (864838))).add ((((hasDerivAt_id x).pow 24).const_mul (-1615)).div_const (598734))).add ((((hasDerivAt_id x).pow 22).const_mul (323)).div_const (1463572))).add ((((hasDerivAt_id x).pow 20).const_mul (-323)).div_const (45902940))).add ((((hasDerivAt_id x).pow 18).const_mul (323)).div_const (8675655660)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment18 :
    ∫ u in (-1)..(1 : ℝ), u ^ 18 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/78*y^39 - 95/1443*y^37 + 969/6734*y^35 - 6460/37037*y^33 + 1615/12617*y^31 - 1938/33263*y^29 + 1615/99789*y^27 - 1292/498945*y^25 + 323/1530098*y^23 - 323/48198087*y^21 + 17/481980870*y^19)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 39).div_const (78)).add ((((hasDerivAt_id x).pow 37).const_mul (-95)).div_const (1443))).add ((((hasDerivAt_id x).pow 35).const_mul (969)).div_const (6734))).add ((((hasDerivAt_id x).pow 33).const_mul (-6460)).div_const (37037))).add ((((hasDerivAt_id x).pow 31).const_mul (1615)).div_const (12617))).add ((((hasDerivAt_id x).pow 29).const_mul (-1938)).div_const (33263))).add ((((hasDerivAt_id x).pow 27).const_mul (1615)).div_const (99789))).add ((((hasDerivAt_id x).pow 25).const_mul (-1292)).div_const (498945))).add ((((hasDerivAt_id x).pow 23).const_mul (323)).div_const (1530098))).add ((((hasDerivAt_id x).pow 21).const_mul (-323)).div_const (48198087))).add ((((hasDerivAt_id x).pow 19).const_mul (17)).div_const (481980870)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment19 :
    ∫ u in (-1)..(1 : ℝ), u ^ 19 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/80*y^40 - 5/78*y^38 + 1615/11544*y^36 - 570/3367*y^34 + 1615/13024*y^32 - 323/5735*y^30 + 14535/931364*y^28 - 3230/1297257*y^26 + 323/1596624*y^24 - 323/50493234*y^22 + 323/9639617400*y^20)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 40).div_const (80)).add ((((hasDerivAt_id x).pow 38).const_mul (-5)).div_const (78))).add ((((hasDerivAt_id x).pow 36).const_mul (1615)).div_const (11544))).add ((((hasDerivAt_id x).pow 34).const_mul (-570)).div_const (3367))).add ((((hasDerivAt_id x).pow 32).const_mul (1615)).div_const (13024))).add ((((hasDerivAt_id x).pow 30).const_mul (-323)).div_const (5735))).add ((((hasDerivAt_id x).pow 28).const_mul (14535)).div_const (931364))).add ((((hasDerivAt_id x).pow 26).const_mul (-3230)).div_const (1297257))).add ((((hasDerivAt_id x).pow 24).const_mul (323)).div_const (1596624))).add ((((hasDerivAt_id x).pow 22).const_mul (-323)).div_const (50493234))).add ((((hasDerivAt_id x).pow 20).const_mul (323)).div_const (9639617400)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment20 :
    ∫ u in (-1)..(1 : ℝ), u ^ 20 * (basis u / 2) = 68719476736/48691767863540419643025 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/82*y^41 - 95/1521*y^39 + 4845/35594*y^37 - 3876/23569*y^35 + 1615/13431*y^33 - 1938/35557*y^31 + 14535/964627*y^29 - 6460/2694303*y^27 + 323/1663150*y^25 - 323/52788381*y^23 + 323/10121598270*y^21)
      (x ^ 20 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 41).div_const (82)).add ((((hasDerivAt_id x).pow 39).const_mul (-95)).div_const (1521))).add ((((hasDerivAt_id x).pow 37).const_mul (4845)).div_const (35594))).add ((((hasDerivAt_id x).pow 35).const_mul (-3876)).div_const (23569))).add ((((hasDerivAt_id x).pow 33).const_mul (1615)).div_const (13431))).add ((((hasDerivAt_id x).pow 31).const_mul (-1938)).div_const (35557))).add ((((hasDerivAt_id x).pow 29).const_mul (14535)).div_const (964627))).add ((((hasDerivAt_id x).pow 27).const_mul (-6460)).div_const (2694303))).add ((((hasDerivAt_id x).pow 25).const_mul (323)).div_const (1663150))).add ((((hasDerivAt_id x).pow 23).const_mul (-323)).div_const (52788381))).add ((((hasDerivAt_id x).pow 21).const_mul (323)).div_const (10121598270)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment21 :
    ∫ u in (-1)..(1 : ℝ), u ^ 21 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/84*y^42 - 19/312*y^40 + 255/1924*y^38 - 1615/10101*y^36 + 95/814*y^34 - 969/18352*y^32 + 969/66526*y^30 - 1615/698523*y^28 + 323/1729676*y^26 - 323/55083528*y^24 + 323/10603579140*y^22)
      (x ^ 21 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((hasDerivAt_id x).pow 42).div_const (84)).add ((((hasDerivAt_id x).pow 40).const_mul (-19)).div_const (312))).add ((((hasDerivAt_id x).pow 38).const_mul (255)).div_const (1924))).add ((((hasDerivAt_id x).pow 36).const_mul (-1615)).div_const (10101))).add ((((hasDerivAt_id x).pow 34).const_mul (95)).div_const (814))).add ((((hasDerivAt_id x).pow 32).const_mul (-969)).div_const (18352))).add ((((hasDerivAt_id x).pow 30).const_mul (969)).div_const (66526))).add ((((hasDerivAt_id x).pow 28).const_mul (-1615)).div_const (698523))).add ((((hasDerivAt_id x).pow 26).const_mul (323)).div_const (1729676))).add ((((hasDerivAt_id x).pow 24).const_mul (-323)).div_const (55083528))).add ((((hasDerivAt_id x).pow 22).const_mul (323)).div_const (10603579140)))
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 15 * (basis u / 2) = 0 := by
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 16 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 16 * (basis u / 2))
      = fun u : ℝ => (1/43046721*k^16) * (u ^ 0 * (basis u / 2)) + (-16/14348907*k^15) * (u ^ 1 * (basis u / 2)) + (40/1594323*k^14) * (u ^ 2 * (basis u / 2)) + (-560/1594323*k^13) * (u ^ 3 * (basis u / 2)) + (1820/531441*k^12) * (u ^ 4 * (basis u / 2)) + (-1456/59049*k^11) * (u ^ 5 * (basis u / 2)) + (8008/59049*k^10) * (u ^ 6 * (basis u / 2)) + (-11440/19683*k^9) * (u ^ 7 * (basis u / 2)) + (1430/729*k^8) * (u ^ 8 * (basis u / 2)) + (-11440/2187*k^7) * (u ^ 9 * (basis u / 2)) + (8008/729*k^6) * (u ^ 10 * (basis u / 2)) + (-1456/81*k^5) * (u ^ 11 * (basis u / 2)) + (1820/81*k^4) * (u ^ 12 * (basis u / 2)) + (-560/27*k^3) * (u ^ 13 * (basis u / 2)) + (40/3*k^2) * (u ^ 14 * (basis u / 2)) + (-16/3*k) * (u ^ 15 * (basis u / 2)) + (1) * (u ^ 16 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16]
  ring


set_option maxHeartbeats 3200000 in
theorem moment17 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 17 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 17 * (basis u / 2))
      = fun u : ℝ => (-1/129140163*k^17) * (u ^ 0 * (basis u / 2)) + (17/43046721*k^16) * (u ^ 1 * (basis u / 2)) + (-136/14348907*k^15) * (u ^ 2 * (basis u / 2)) + (680/4782969*k^14) * (u ^ 3 * (basis u / 2)) + (-2380/1594323*k^13) * (u ^ 4 * (basis u / 2)) + (6188/531441*k^12) * (u ^ 5 * (basis u / 2)) + (-12376/177147*k^11) * (u ^ 6 * (basis u / 2)) + (19448/59049*k^10) * (u ^ 7 * (basis u / 2)) + (-24310/19683*k^9) * (u ^ 8 * (basis u / 2)) + (24310/6561*k^8) * (u ^ 9 * (basis u / 2)) + (-19448/2187*k^7) * (u ^ 10 * (basis u / 2)) + (12376/729*k^6) * (u ^ 11 * (basis u / 2)) + (-6188/243*k^5) * (u ^ 12 * (basis u / 2)) + (2380/81*k^4) * (u ^ 13 * (basis u / 2)) + (-680/27*k^3) * (u ^ 14 * (basis u / 2)) + (136/9*k^2) * (u ^ 15 * (basis u / 2)) + (-17/3*k) * (u ^ 16 * (basis u / 2)) + (1) * (u ^ 17 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17]
  ring


set_option maxHeartbeats 3200000 in
theorem moment18 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 18 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 18 * (basis u / 2))
      = fun u : ℝ => (1/387420489*k^18) * (u ^ 0 * (basis u / 2)) + (-2/14348907*k^17) * (u ^ 1 * (basis u / 2)) + (17/4782969*k^16) * (u ^ 2 * (basis u / 2)) + (-272/4782969*k^15) * (u ^ 3 * (basis u / 2)) + (340/531441*k^14) * (u ^ 4 * (basis u / 2)) + (-952/177147*k^13) * (u ^ 5 * (basis u / 2)) + (6188/177147*k^12) * (u ^ 6 * (basis u / 2)) + (-3536/19683*k^11) * (u ^ 7 * (basis u / 2)) + (4862/6561*k^10) * (u ^ 8 * (basis u / 2)) + (-48620/19683*k^9) * (u ^ 9 * (basis u / 2)) + (4862/729*k^8) * (u ^ 10 * (basis u / 2)) + (-3536/243*k^7) * (u ^ 11 * (basis u / 2)) + (6188/243*k^6) * (u ^ 12 * (basis u / 2)) + (-952/27*k^5) * (u ^ 13 * (basis u / 2)) + (340/9*k^4) * (u ^ 14 * (basis u / 2)) + (-272/9*k^3) * (u ^ 15 * (basis u / 2)) + (17*k^2) * (u ^ 16 * (basis u / 2)) + (-6*k) * (u ^ 17 * (basis u / 2)) + (1) * (u ^ 18 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18]
  ring


set_option maxHeartbeats 3200000 in
theorem moment19 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 19 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 19 * (basis u / 2))
      = fun u : ℝ => (-1/1162261467*k^19) * (u ^ 0 * (basis u / 2)) + (19/387420489*k^18) * (u ^ 1 * (basis u / 2)) + (-19/14348907*k^17) * (u ^ 2 * (basis u / 2)) + (323/14348907*k^16) * (u ^ 3 * (basis u / 2)) + (-1292/4782969*k^15) * (u ^ 4 * (basis u / 2)) + (1292/531441*k^14) * (u ^ 5 * (basis u / 2)) + (-9044/531441*k^13) * (u ^ 6 * (basis u / 2)) + (16796/177147*k^12) * (u ^ 7 * (basis u / 2)) + (-8398/19683*k^11) * (u ^ 8 * (basis u / 2)) + (92378/59049*k^10) * (u ^ 9 * (basis u / 2)) + (-92378/19683*k^9) * (u ^ 10 * (basis u / 2)) + (8398/729*k^8) * (u ^ 11 * (basis u / 2)) + (-16796/729*k^7) * (u ^ 12 * (basis u / 2)) + (9044/243*k^6) * (u ^ 13 * (basis u / 2)) + (-1292/27*k^5) * (u ^ 14 * (basis u / 2)) + (1292/27*k^4) * (u ^ 15 * (basis u / 2)) + (-323/9*k^3) * (u ^ 16 * (basis u / 2)) + (19*k^2) * (u ^ 17 * (basis u / 2)) + (-19/3*k) * (u ^ 18 * (basis u / 2)) + (1) * (u ^ 19 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19]
  ring


set_option maxHeartbeats 12800000 in
theorem moment20 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 20 * (basis u / 2) = 68719476736/48691767863540419643025 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 20 * (basis u / 2))
      = fun u : ℝ => (1/3486784401*k^20) * (u ^ 0 * (basis u / 2)) + (-20/1162261467*k^19) * (u ^ 1 * (basis u / 2)) + (190/387420489*k^18) * (u ^ 2 * (basis u / 2)) + (-380/43046721*k^17) * (u ^ 3 * (basis u / 2)) + (1615/14348907*k^16) * (u ^ 4 * (basis u / 2)) + (-5168/4782969*k^15) * (u ^ 5 * (basis u / 2)) + (12920/1594323*k^14) * (u ^ 6 * (basis u / 2)) + (-25840/531441*k^13) * (u ^ 7 * (basis u / 2)) + (41990/177147*k^12) * (u ^ 8 * (basis u / 2)) + (-167960/177147*k^11) * (u ^ 9 * (basis u / 2)) + (184756/59049*k^10) * (u ^ 10 * (basis u / 2)) + (-167960/19683*k^9) * (u ^ 11 * (basis u / 2)) + (41990/2187*k^8) * (u ^ 12 * (basis u / 2)) + (-25840/729*k^7) * (u ^ 13 * (basis u / 2)) + (12920/243*k^6) * (u ^ 14 * (basis u / 2)) + (-5168/81*k^5) * (u ^ 15 * (basis u / 2)) + (1615/27*k^4) * (u ^ 16 * (basis u / 2)) + (-380/9*k^3) * (u ^ 17 * (basis u / 2)) + (190/9*k^2) * (u ^ 18 * (basis u / 2)) + (-20/3*k) * (u ^ 19 * (basis u / 2)) + (1) * (u ^ 20 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20]
  ring


set_option maxHeartbeats 12800000 in
theorem moment21 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 21 * (basis u / 2) = -68719476736*k/6955966837648631377575 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 21 * (basis u / 2))
      = fun u : ℝ => (-1/10460353203*k^21) * (u ^ 0 * (basis u / 2)) + (7/1162261467*k^20) * (u ^ 1 * (basis u / 2)) + (-70/387420489*k^19) * (u ^ 2 * (basis u / 2)) + (1330/387420489*k^18) * (u ^ 3 * (basis u / 2)) + (-665/14348907*k^17) * (u ^ 4 * (basis u / 2)) + (2261/4782969*k^16) * (u ^ 5 * (basis u / 2)) + (-18088/4782969*k^15) * (u ^ 6 * (basis u / 2)) + (12920/531441*k^14) * (u ^ 7 * (basis u / 2)) + (-22610/177147*k^13) * (u ^ 8 * (basis u / 2)) + (293930/531441*k^12) * (u ^ 9 * (basis u / 2)) + (-117572/59049*k^11) * (u ^ 10 * (basis u / 2)) + (117572/19683*k^10) * (u ^ 11 * (basis u / 2)) + (-293930/19683*k^9) * (u ^ 12 * (basis u / 2)) + (22610/729*k^8) * (u ^ 13 * (basis u / 2)) + (-12920/243*k^7) * (u ^ 14 * (basis u / 2)) + (18088/243*k^6) * (u ^ 15 * (basis u / 2)) + (-2261/27*k^5) * (u ^ 16 * (basis u / 2)) + (665/9*k^4) * (u ^ 17 * (basis u / 2)) + (-1330/27*k^3) * (u ^ 18 * (basis u / 2)) + (70/3*k^2) * (u ^ 19 * (basis u / 2)) + (-7*k) * (u ^ 20 * (basis u / 2)) + (1) * (u ^ 21 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20, basis_moment21]
  ring


end

end ViginticLegendreCap

#print axioms ViginticLegendreCap.integral_basis_half
#print axioms ViginticLegendreCap.integral_F
#print axioms ViginticLegendreCap.R_neg_of_pos_sq_interval1
#print axioms ViginticLegendreCap.R_pos_of_pos_sq_interval10
#print axioms ViginticLegendreCap.basis_abs_le
#print axioms ViginticLegendreCap.moment19
#print axioms ViginticLegendreCap.moment20
#print axioms ViginticLegendreCap.moment21
