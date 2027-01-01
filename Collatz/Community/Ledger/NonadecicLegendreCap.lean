import Mathlib

/-!
Nonadecic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace NonadecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145

def F (t : ℝ) : ℝ :=
  1/40*t^20 - 19/148*t^18 + 2907/10360*t^16 - 969/2849*t^14 + 12597/50468*t^12 - 37791/332630*t^10 + 4199/133052*t^8 - 4199/831575*t^6 + 12597/30601960*t^4 - 4199/321320580*t^2 + 221/3213205800

def R (t : ℝ) : ℝ :=
  1/840*t^21 - 1/148*t^19 + 171/10360*t^17 - 323/14245*t^15 + 969/50468*t^13 - 37791/3658930*t^11 + 4199/1197468*t^9 - 4199/5821025*t^7 + 12597/153009800*t^5 - 4199/963961740*t^3 + 221/3213205800*t

def D (y : ℝ) : ℝ := 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293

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
theorem basis_one : basis 1 = 65536 / 4418157975 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -65536 / 4418157975 := by unfold basis; norm_num
theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-19)).div_const (148))).add ((((hasDerivAt_id x).pow 16).const_mul (2907)).div_const (10360))).add ((((hasDerivAt_id x).pow 14).const_mul (-969)).div_const (2849))).add ((((hasDerivAt_id x).pow 12).const_mul (12597)).div_const (50468))).add ((((hasDerivAt_id x).pow 10).const_mul (-37791)).div_const (332630))).add ((((hasDerivAt_id x).pow 8).const_mul (4199)).div_const (133052))).add ((((hasDerivAt_id x).pow 6).const_mul (-4199)).div_const (831575))).add ((((hasDerivAt_id x).pow 4).const_mul (12597)).div_const (30601960))).add ((((hasDerivAt_id x).pow 2).const_mul (-4199)).div_const (321320580))).add (hasDerivAt_const x (221/3213205800)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := (((((((((((((hasDerivAt_id x).pow 21).div_const (840)).add ((((hasDerivAt_id x).pow 19).const_mul (-1)).div_const (148))).add ((((hasDerivAt_id x).pow 17).const_mul (171)).div_const (10360))).add ((((hasDerivAt_id x).pow 15).const_mul (-323)).div_const (14245))).add ((((hasDerivAt_id x).pow 13).const_mul (969)).div_const (50468))).add ((((hasDerivAt_id x).pow 11).const_mul (-37791)).div_const (3658930))).add ((((hasDerivAt_id x).pow 9).const_mul (4199)).div_const (1197468))).add ((((hasDerivAt_id x).pow 7).const_mul (-4199)).div_const (5821025))).add ((((hasDerivAt_id x).pow 5).const_mul (12597)).div_const (153009800))).add ((((hasDerivAt_id x).pow 3).const_mul (-4199)).div_const (963961740))).add ((((hasDerivAt_id x).pow 1).const_mul (221)).div_const (3213205800)))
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
      (126233085 * (t^2)^8 - 463991880 * (t^2)^7 + 695987820 * (t^2)^6
        - 548354040 * (t^2)^5 + 243221550 * (t^2)^4 - 60386040 * (t^2)^3
        + 7827820 * (t^2)^2 - 447304 * (t^2) + 7293) / 106035791400 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 106035791400 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.025988, 0.101276, 0.218117, 0.364485, 0.525318, 0.684068, 0.824415, 0.932008. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    0 < D (259/10000 : ℝ) ∧ D (260/10000 : ℝ) < 0 ∧
    D (1012/10000 : ℝ) < 0 ∧ 0 < D (1013/10000 : ℝ) ∧
    0 < D (2181/10000 : ℝ) ∧ D (2182/10000 : ℝ) < 0 ∧
    D (3644/10000 : ℝ) < 0 ∧ 0 < D (3645/10000 : ℝ) ∧
    0 < D (5253/10000 : ℝ) ∧ D (5254/10000 : ℝ) < 0 ∧
    D (6840/10000 : ℝ) < 0 ∧ 0 < D (6841/10000 : ℝ) ∧
    0 < D (8244/10000 : ℝ) ∧ D (8245/10000 : ℝ) < 0 ∧
    D (9320/10000 : ℝ) < 0 ∧ 0 < D (9321/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_pos_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (259/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (259/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by
    have ha := ha'
    have hb := hb'
    have hid : (729300000000000000000000000000000000 * (y - (0))^0 * ((259/10000) - y)^8 + 4675882640000000000000000000000000000 * (y - (0))^1 * ((259/10000) - y)^7 + 12835876473420000000000000000000000000 * (y - (0))^2 * ((259/10000) - y)^6 + 19557608821434684000000000000000000000 * (y - (0))^3 * ((259/10000) - y)^5 + 17865734036477722895500000000000000000 * (y - (0))^4 * ((259/10000) - y)^4 + 9788645913134073778742040000000000000 * (y - (0))^5 * ((259/10000) - y)^3 + 2982631082333246348935526862000000000 * (y - (0))^6 * ((259/10000) - y)^2 + 392696461770650590451684632182800000 * (y - (0))^7 * ((259/10000) - y)^1 + 1292246664500682126323436393744285 * (y - (0))^8 * ((259/10000) - y)^0) / 20248745068443234721 = 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval2 {y : ℝ} (ha : (13/500 : ℝ) < y) (hb : y < (253/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (13/500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (253/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293)) := by
    have ha := ha'
    have hb := hb'
    have hid : (2746898275567572217076171875 * (y - (13/500))^0 * ((253/2500) - y)^8 + 16869582325424535079111821875000 * (y - (13/500))^1 * ((253/2500) - y)^7 + 83386738508191278043145425312500 * (y - (13/500))^2 * ((253/2500) - y)^6 + 171234732071419713921097830125000 * (y - (13/500))^3 * ((253/2500) - y)^5 + 186895132572654227584153572531250 * (y - (13/500))^4 * ((253/2500) - y)^4 + 114323920567299859794234862005000 * (y - (13/500))^5 * ((253/2500) - y)^3 + 37162112161663543004470614440500 * (y - (13/500))^6 * ((253/2500) - y)^2 + 5023746083462166979042986164600 * (y - (13/500))^7 * ((253/2500) - y)^1 + 5053920536521096209023589315 * (y - (13/500))^8 * ((253/2500) - y)^0) / 1560496482665168896 = -(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval3 {y : ℝ} (ha : (1013/10000 : ℝ) < y) (hb : y < (2181/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (1013/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2181/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by
    have ha := ha'
    have hb := hb'
    have hid : (102828609359042413014420721064285 * (y - (1013/10000))^0 * ((2181/10000) - y)^8 + 507493538453909257073739574020160360 * (y - (1013/10000))^1 * ((2181/10000) - y)^7 + 3209493568526851462017107851713160620 * (y - (1013/10000))^2 * ((2181/10000) - y)^6 + 7765942413617628984359890488248241880 * (y - (1013/10000))^3 * ((2181/10000) - y)^5 + 9496879263463488634999512563265651950 * (y - (1013/10000))^4 * ((2181/10000) - y)^4 + 6287626180758825607334648141070261720 * (y - (1013/10000))^5 * ((2181/10000) - y)^3 + 2155490335052612002332720363144475820 * (y - (1013/10000))^6 * ((2181/10000) - y)^2 + 300510342078002143197891139800475240 * (y - (1013/10000))^7 * ((2181/10000) - y)^1 + 43715281912829644680458673067485 * (y - (1013/10000))^8 * ((2181/10000) - y)^0) / 3463719720214232590974976 = 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval4 {y : ℝ} (ha : (1091/5000 : ℝ) < y) (hb : y < (911/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (1091/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (911/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293)) := by
    have ha := ha'
    have hb := hb'
    have hid : (832939002650253661609737047715 * (y - (1091/5000))^0 * ((911/2500) - y)^8 + 1473850698019301466325999278152240 * (y - (1091/5000))^1 * ((911/2500) - y)^7 + 9963095532277092590580152336019280 * (y - (1091/5000))^2 * ((911/2500) - y)^6 + 26295557405801323483784678707379520 * (y - (1091/5000))^3 * ((911/2500) - y)^5 + 34746451908785336784146638629824800 * (y - (1091/5000))^4 * ((911/2500) - y)^4 + 24475279236975027836410156426753280 * (y - (1091/5000))^5 * ((911/2500) - y)^3 + 8790379584182194189772599439258880 * (y - (1091/5000))^6 * ((911/2500) - y)^2 + 1267098764054148571106247640386560 * (y - (1091/5000))^7 * ((911/2500) - y)^1 + 733845931114629878738910749440 * (y - (1091/5000))^8 * ((911/2500) - y)^0) / 81534050058373441379041 = -(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval5 {y : ℝ} (ha : (729/2000 : ℝ) < y) (hb : y < (5253/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (729/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (5253/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by
    have ha := ha'
    have hb := hb'
    have hid : (10995546981132506695528474609375 * (y - (729/2000))^0 * ((5253/10000) - y)^8 + 118467830440674588679493549071875000 * (y - (729/2000))^1 * ((5253/10000) - y)^7 + 834673147710931165113544800874062500 * (y - (729/2000))^2 * ((5253/10000) - y)^6 + 2327952262673199913114327269441125000 * (y - (729/2000))^3 * ((5253/10000) - y)^5 + 3274416853288851028045667841651656250 * (y - (729/2000))^4 * ((5253/10000) - y)^4 + 2443040752220720708519384315207605000 * (y - (729/2000))^5 * ((5253/10000) - y)^3 + 919024229753901457647625393731998500 * (y - (729/2000))^6 * ((5253/10000) - y)^2 + 136798827879425754384846074270969400 * (y - (729/2000))^7 * ((5253/10000) - y)^1 + 15236868296392806466196846836895 * (y - (729/2000))^8 * ((5253/10000) - y)^0) / 14899342394588640703414272 = 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval6 {y : ℝ} (ha : (2627/5000 : ℝ) < y) (hb : y < (171/250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (2627/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (171/250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293)) := by
    have ha := ha'
    have hb := hb'
    have hid : (817686648429754626750476222115 * (y - (2627/5000))^0 * ((171/250) - y)^8 + 1586856377951225041688879621783200 * (y - (2627/5000))^1 * ((171/250) - y)^7 + 11515678811706471666042755354952000 * (y - (2627/5000))^2 * ((171/250) - y)^6 + 33574599540637413788116547835840000 * (y - (2627/5000))^3 * ((171/250) - y)^5 + 49983129202005098818373241608000000 * (y - (2627/5000))^4 * ((171/250) - y)^4 + 39743057914086291249951759744000000 * (y - (2627/5000))^5 * ((171/250) - y)^3 + 15858605302538619683279781120000000 * (y - (2627/5000))^6 * ((171/250) - y)^2 + 2474516120370858107319347200000000 * (y - (2627/5000))^7 * ((171/250) - y)^1 + 1058425328650163950464000000000 * (y - (2627/5000))^8 * ((171/250) - y)^0) / 156381544652244701169601 = -(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval7 {y : ℝ} (ha : (6841/10000 : ℝ) < y) (hb : y < (2061/2500 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (6841/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2061/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by
    have ha := ha'
    have hb := hb'
    have hid : (127239508650449587441790229012285 * (y - (6841/10000))^0 * ((2061/2500) - y)^8 + 559891492009781819446147475232943520 * (y - (6841/10000))^1 * ((2061/2500) - y)^7 + 4201498359963809912006227849708466880 * (y - (6841/10000))^2 * ((2061/2500) - y)^6 + 12836437061405387490153257270840931840 * (y - (6841/10000))^3 * ((2061/2500) - y)^5 + 20337601595216979007524160253991923200 * (y - (6841/10000))^4 * ((2061/2500) - y)^4 + 17489659460197958199453803257593815040 * (y - (6841/10000))^5 * ((2061/2500) - y)^3 + 7637201215337064806251968209361223680 * (y - (6841/10000))^6 * ((2061/2500) - y)^2 + 1288687519666619117566075212488376320 * (y - (6841/10000))^7 * ((2061/2500) - y)^1 + 142233868430604973878483477135360 * (y - (6841/10000))^8 * ((2061/2500) - y)^0) / 15012788566390132384020961 = 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval8 {y : ℝ} (ha : (1649/2000 : ℝ) < y) (hb : y < (233/250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (1649/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (233/250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293)) := by
    have ha := ha'
    have hb := hb'
    have hid : (397403314339266265394535783 * (y - (1649/2000))^0 * ((233/250) - y)^8 + 509058567025963009773183805504 * (y - (1649/2000))^1 * ((233/250) - y)^7 + 3966158203326603106296829493504 * (y - (1649/2000))^2 * ((233/250) - y)^6 + 12832836969448725534627563532288 * (y - (1649/2000))^3 * ((233/250) - y)^5 + 22044973099473116247845158952960 * (y - (1649/2000))^4 * ((233/250) - y)^4 + 21208618676417948695608417845248 * (y - (1649/2000))^5 * ((233/250) - y)^3 + 10837863904082440097865441214464 * (y - (1649/2000))^6 * ((233/250) - y)^2 + 2299166443297678915485086777344 * (y - (1649/2000))^7 * ((233/250) - y)^1 + 172777432947169203530498048 * (y - (1649/2000))^8 * ((233/250) - y)^0) / 913140646687578125 = -(126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval9 {y : ℝ} (ha : (9321/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (9321/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293) := by
    have ha := ha'
    have hb := hb'
    have hid : (3846179908448636433172801856042685 * (y - (9321/10000))^0 * ((1) - y)^8 + 2877494158131069782762350892648000000 * (y - (9321/10000))^1 * ((1) - y)^7 + 24136434936603343034378936784000000000 * (y - (9321/10000))^2 * ((1) - y)^6 + 86802324233631057110492160000000000000 * (y - (9321/10000))^3 * ((1) - y)^5 + 172995996163609510528000000000000000000 * (y - (9321/10000))^4 * ((1) - y)^4 + 206279580429791232000000000000000000000 * (y - (9321/10000))^5 * ((1) - y)^3 + 147166413004800000000000000000000000000 * (y - (9321/10000))^6 * ((1) - y)^2 + 58173685760000000000000000000000000000 * (y - (9321/10000))^7 * ((1) - y)^1 + 9830400000000000000000000000000000000 * (y - (9321/10000))^8 * ((1) - y)^0) / 45181245022297899149761 = 126233085*y^8 - 463991880*y^7 + 695987820*y^6 - 548354040*y^5 + 243221550*y^4 - 60386040*y^3 + 7827820*y^2 - 447304*y + 7293 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_pos_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (259/10000 : ℝ)) :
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
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (259/10000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (13/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (253/2500 : ℝ)) :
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
    (ht : t < 0) (h1 : (13/500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (253/2500 : ℝ)) :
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
    (ht : 0 < t) (h1 : (1013/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2181/10000 : ℝ)) :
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
    (ht : t < 0) (h1 : (1013/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2181/10000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (1091/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (911/2500 : ℝ)) :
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
    (ht : t < 0) (h1 : (1091/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (911/2500 : ℝ)) :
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
    (ht : 0 < t) (h1 : (729/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (5253/10000 : ℝ)) :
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
    (ht : t < 0) (h1 : (729/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (5253/10000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (2627/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (171/250 : ℝ)) :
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
    (ht : t < 0) (h1 : (2627/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (171/250 : ℝ)) :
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
    (ht : 0 < t) (h1 : (6841/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2061/2500 : ℝ)) :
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
    (ht : t < 0) (h1 : (6841/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2061/2500 : ℝ)) :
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


theorem R_neg_of_pos_sq_interval8 {t : ℝ}
    (ht : 0 < t) (h1 : (1649/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (233/250 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval8 {t : ℝ}
    (ht : t < 0) (h1 : (1649/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (233/250 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval9 {t : ℝ}
    (ht : 0 < t) (h1 : (9321/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval9 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval9 {t : ℝ}
    (ht : t < 0) (h1 : (9321/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval9 (y := t ^ 2) h1 h2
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
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (590295810358705651712 * (u - (-1))^0 * ((-3/4) - u)^26 + 1328165573307087716352 * (u - (-1))^1 * ((-3/4) - u)^25 + 6963645887825355735040 * (u - (-1))^2 * ((-3/4) - u)^24 + 443217614016010182983680 * (u - (-1))^3 * ((-3/4) - u)^23 + 4975056612489970141102080 * (u - (-1))^4 * ((-3/4) - u)^22 + 28988285566196097625358336 * (u - (-1))^5 * ((-3/4) - u)^21 + 110530281086029136308207616 * (u - (-1))^6 * ((-3/4) - u)^20 + 304357353865081624901713920 * (u - (-1))^7 * ((-3/4) - u)^19 + 639664344343646005991833600 * (u - (-1))^8 * ((-3/4) - u)^18 + 1066775076418987756072468480 * (u - (-1))^9 * ((-3/4) - u)^17 + 1463083362717503677387505664 * (u - (-1))^10 * ((-3/4) - u)^16 + 1720446895221183111489388544 * (u - (-1))^11 * ((-3/4) - u)^15 + 1823272323316691706073579520 * (u - (-1))^12 * ((-3/4) - u)^14 + 1819713368831402552139448320 * (u - (-1))^13 * ((-3/4) - u)^13 + 1730510952714481102602895360 * (u - (-1))^14 * ((-3/4) - u)^12 + 1526007598233045028292263936 * (u - (-1))^15 * ((-3/4) - u)^11 + 1195919310941284825558941696 * (u - (-1))^16 * ((-3/4) - u)^10 + 803842658835994618694205440 * (u - (-1))^17 * ((-3/4) - u)^9 + 452422547855132886911221760 * (u - (-1))^18 * ((-3/4) - u)^8 + 209653762963159602318950400 * (u - (-1))^19 * ((-3/4) - u)^7 + 78799449726481514736369664 * (u - (-1))^20 * ((-3/4) - u)^6 + 23605510298368569052708864 * (u - (-1))^21 * ((-3/4) - u)^5 + 5502145094824074757324800 * (u - (-1))^22 * ((-3/4) - u)^4 + 962260873797814614671360 * (u - (-1))^23 * ((-3/4) - u)^3 + 118917994046513713725440 * (u - (-1))^24 * ((-3/4) - u)^2 + 9273261131109369888768 * (u - (-1))^25 * ((-3/4) - u)^1 + 343803627603597672448 * (u - (-1))^26 * ((-3/4) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (343803627603597672448 * (u - (-3/4))^0 * ((-1/2) - u)^26 + 8604527504277709078528 * (u - (-3/4))^1 * ((-1/2) - u)^25 + 102199653375722193469440 * (u - (-3/4))^2 * ((-1/2) - u)^24 + 769004937258431364546560 * (u - (-3/4))^3 * ((-1/2) - u)^23 + 4133433237843899731558400 * (u - (-3/4))^4 * ((-1/2) - u)^22 + 16985860215584873973989376 * (u - (-3/4))^5 * ((-1/2) - u)^21 + 55822243713461168456482816 * (u - (-3/4))^6 * ((-1/2) - u)^20 + 151560344494050005012561920 * (u - (-3/4))^7 * ((-1/2) - u)^19 + 348201881017751315497451520 * (u - (-3/4))^8 * ((-1/2) - u)^18 + 688388914364356526793359360 * (u - (-3/4))^9 * ((-1/2) - u)^17 + 1183049583881302165913206784 * (u - (-3/4))^10 * ((-1/2) - u)^16 + 1775037794053133938279317504 * (u - (-3/4))^11 * ((-1/2) - u)^15 + 2324653306988019295159582720 * (u - (-3/4))^12 * ((-1/2) - u)^14 + 2649065123462173496442880000 * (u - (-3/4))^13 * ((-1/2) - u)^13 + 2614277486514011603919175680 * (u - (-3/4))^14 * ((-1/2) - u)^12 + 2221860339433670499438166016 * (u - (-3/4))^15 * ((-1/2) - u)^11 + 1616246603988617246000807936 * (u - (-3/4))^16 * ((-1/2) - u)^10 + 999305369061486546376458240 * (u - (-3/4))^17 * ((-1/2) - u)^9 + 520840468053851839639060480 * (u - (-3/4))^18 * ((-1/2) - u)^8 + 226497417097803397259591680 * (u - (-3/4))^19 * ((-1/2) - u)^7 + 81089516970546783892537344 * (u - (-3/4))^20 * ((-1/2) - u)^6 + 23471682257221116005187584 * (u - (-3/4))^21 * ((-1/2) - u)^5 + 5354150063953040900096000 * (u - (-3/4))^22 * ((-1/2) - u)^4 + 926438099261333113405440 * (u - (-3/4))^23 * ((-1/2) - u)^3 + 114300048870543940648960 * (u - (-3/4))^24 * ((-1/2) - u)^2 + 8961741336466564317184 * (u - (-3/4))^25 * ((-1/2) - u)^1 + 335809608679491108864 * (u - (-3/4))^26 * ((-1/2) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (335809608679491108864 * (u - (-1/2))^0 * ((-1/4) - u)^26 + 8500358314866973343744 * (u - (-1/2))^1 * ((-1/4) - u)^25 + 102765473330554166312960 * (u - (-1/2))^2 * ((-1/4) - u)^24 + 790714503298313921495040 * (u - (-1/2))^3 * ((-1/4) - u)^23 + 4354869256161717963980800 * (u - (-1/2))^4 * ((-1/4) - u)^22 + 18311302801240046537015296 * (u - (-1/2))^5 * ((-1/4) - u)^21 + 61242046294578008105680896 * (u - (-1/2))^6 * ((-1/4) - u)^20 + 167616671801945386857267200 * (u - (-1/2))^7 * ((-1/4) - u)^19 + 383317798743229423513763840 * (u - (-1/2))^8 * ((-1/4) - u)^18 + 743944675191305968507944960 * (u - (-1/2))^9 * ((-1/4) - u)^17 + 1239576020991778241929805824 * (u - (-1/2))^10 * ((-1/4) - u)^16 + 1787581397365647906055389184 * (u - (-1/2))^11 * ((-1/4) - u)^15 + 2242138859922050260181975040 * (u - (-1/2))^12 * ((-1/4) - u)^14 + 2451038361559787062773678080 * (u - (-1/2))^13 * ((-1/4) - u)^13 + 2333886415949795052832686080 * (u - (-1/2))^14 * ((-1/4) - u)^12 + 1930183981852238699666866176 * (u - (-1/2))^15 * ((-1/4) - u)^11 + 1379632576295300876720275456 * (u - (-1/2))^16 * ((-1/4) - u)^10 + 846432469143353136237445120 * (u - (-1/2))^17 * ((-1/4) - u)^9 + 441795769642572804501504000 * (u - (-1/2))^18 * ((-1/4) - u)^8 + 193966751350857903281684480 * (u - (-1/2))^19 * ((-1/4) - u)^7 + 70593151939575008185401344 * (u - (-1/2))^20 * ((-1/4) - u)^6 + 20888555036393943568564224 * (u - (-1/2))^21 * ((-1/4) - u)^5 + 4892307740397507114680320 * (u - (-1/2))^22 * ((-1/4) - u)^4 + 871918875266576563486720 * (u - (-1/2))^23 * ((-1/4) - u)^3 + 111026645275398372802560 * (u - (-1/2))^24 * ((-1/4) - u)^2 + 8992933417985682882560 * (u - (-1/2))^25 * ((-1/4) - u)^1 + 348069414263547084800 * (u - (-1/2))^26 * ((-1/4) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (348069414263547084800 * (u - (-1/4))^0 * ((0) - u)^26 + 9106676123718765527040 * (u - (-1/4))^1 * ((0) - u)^25 + 113870212918725438914560 * (u - (-1/4))^2 * ((0) - u)^24 + 905683813051505235804160 * (u - (-1/4))^3 * ((0) - u)^23 + 5145684863078686413373440 * (u - (-1/4))^4 * ((0) - u)^22 + 22236994518465195838324736 * (u - (-1/4))^5 * ((0) - u)^21 + 76005370718432842921558016 * (u - (-1/4))^6 * ((0) - u)^20 + 210970431837906768540057600 * (u - (-1/4))^7 * ((0) - u)^19 + 484614669305159524982456320 * (u - (-1/4))^8 * ((0) - u)^18 + 934175088255118828963102720 * (u - (-1/4))^9 * ((0) - u)^17 + 1527222445840174376596537344 * (u - (-1/4))^10 * ((0) - u)^16 + 2134606962070984883148161024 * (u - (-1/4))^11 * ((0) - u)^15 + 2566334235809950573254410240 * (u - (-1/4))^12 * ((0) - u)^14 + 2665500403910756609399193600 * (u - (-1/4))^13 * ((0) - u)^13 + 2398203097908358384891985920 * (u - (-1/4))^14 * ((0) - u)^12 + 1870875886250839959358406656 * (u - (-1/4))^15 * ((0) - u)^11 + 1264163083346564695159996416 * (u - (-1/4))^16 * ((0) - u)^10 + 737382951026700568148049920 * (u - (-1/4))^17 * ((0) - u)^9 + 369006760597046353492705280 * (u - (-1/4))^18 * ((0) - u)^8 + 156917975602288490541219840 * (u - (-1/4))^19 * ((0) - u)^7 + 55925470737841741914701824 * (u - (-1/4))^20 * ((0) - u)^6 + 16383416351494273157300224 * (u - (-1/4))^21 * ((0) - u)^5 + 3837961135909390484766720 * (u - (-1/4))^22 * ((0) - u)^4 + 690402099776905375907840 * (u - (-1/4))^23 * ((0) - u)^3 + 89422545333645423411200 * (u - (-1/4))^24 * ((0) - u)^2 + 7413824580677403672576 * (u - (-1/4))^25 * ((0) - u)^1 + 295147905179352825856 * (u - (-1/4))^26 * ((0) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (295147905179352825856 * (u - (0))^0 * ((1/4) - u)^26 + 7933866488648943271936 * (u - (0))^1 * ((1/4) - u)^25 + 102423593032933913395200 * (u - (0))^2 * ((1/4) - u)^24 + 844367007155729318543360 * (u - (0))^3 * ((1/4) - u)^23 + 4986961228953259008327680 * (u - (0))^4 * ((1/4) - u)^22 + 22446242053901384612315136 * (u - (0))^5 * ((1/4) - u)^21 + 79978333681043060278951936 * (u - (0))^6 * ((1/4) - u)^20 + 231378608451668087154933760 * (u - (0))^7 * ((1/4) - u)^19 + 553197626531100518535659520 * (u - (0))^8 * ((1/4) - u)^18 + 1107025823229593175908679680 * (u - (0))^9 * ((1/4) - u)^17 + 1871331832889134669736443904 * (u - (0))^10 * ((1/4) - u)^16 + 2689843991910177298672779264 * (u - (0))^11 * ((1/4) - u)^15 + 3302696749792913187646996480 * (u - (0))^12 * ((1/4) - u)^14 + 3473930201305997391796633600 * (u - (0))^13 * ((1/4) - u)^13 + 3134565611891320999284572160 * (u - (0))^14 * ((1/4) - u)^12 + 2426112916090032374883024896 * (u - (0))^15 * ((1/4) - u)^11 + 1608272470395524988299902976 * (u - (0))^16 * ((1/4) - u)^10 + 910233686001174915093626880 * (u - (0))^17 * ((1/4) - u)^9 + 437589717822987347045908480 * (u - (0))^18 * ((1/4) - u)^8 + 177326152216049809156096000 * (u - (0))^19 * ((1/4) - u)^7 + 59898433700451959272095744 * (u - (0))^20 * ((1/4) - u)^6 + 16592663886930461931290624 * (u - (0))^21 * ((1/4) - u)^5 + 3679237501783963079720960 * (u - (0))^22 * ((1/4) - u)^4 + 629085293881129458647040 * (u - (0))^23 * ((1/4) - u)^3 + 77975925447853897891840 * (u - (0))^24 * ((1/4) - u)^2 + 6241014945607581417472 * (u - (0))^25 * ((1/4) - u)^1 + 242226396095158566912 * (u - (0))^26 * ((1/4) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (242226396095158566912 * (u - (1/4))^0 * ((1/2) - u)^26 + 6354757651340664061952 * (u - (1/4))^1 * ((1/2) - u)^25 + 80819493091180964003840 * (u - (1/4))^2 * ((1/2) - u)^24 + 662850231666058130964480 * (u - (1/4))^3 * ((1/2) - u)^23 + 3932614624465142378414080 * (u - (1/4))^4 * ((1/2) - u)^22 + 17941103369001714201051136 * (u - (1/4))^5 * ((1/2) - u)^21 + 65310652479309794008252416 * (u - (1/4))^6 * ((1/2) - u)^20 + 194329832703098674414469120 * (u - (1/4))^7 * ((1/2) - u)^19 + 480408617485574067526860800 * (u - (1/4))^8 * ((1/2) - u)^18 + 997976305112940607819284480 * (u - (1/4))^9 * ((1/2) - u)^17 + 1755862339940398488176164864 * (u - (1/4))^10 * ((1/2) - u)^16 + 2630535896308778558364319744 * (u - (1/4))^11 * ((1/2) - u)^15 + 3367013431751476519706296320 * (u - (1/4))^12 * ((1/2) - u)^14 + 3688392243656966938422149120 * (u - (1/4))^13 * ((1/2) - u)^13 + 3458760987779221312357007360 * (u - (1/4))^14 * ((1/2) - u)^12 + 2773138480795369351975796736 * (u - (1/4))^15 * ((1/2) - u)^11 + 1895918895243921122966634496 * (u - (1/4))^16 * ((1/2) - u)^10 + 1100464099064987775548784640 * (u - (1/4))^17 * ((1/2) - u)^9 + 538886588384917448514600960 * (u - (1/4))^18 * ((1/2) - u)^8 + 220679912252011190838886400 * (u - (1/4))^19 * ((1/2) - u)^7 + 74661758124306794087972864 * (u - (1/4))^20 * ((1/2) - u)^6 + 20518355604155611232600064 * (u - (1/4))^21 * ((1/2) - u)^5 + 4470053108700931529113600 * (u - (1/4))^22 * ((1/2) - u)^4 + 744054603634320772956160 * (u - (1/4))^23 * ((1/2) - u)^3 + 89080665036025170493440 * (u - (1/4))^24 * ((1/2) - u)^2 + 6847332754459373600768 * (u - (1/4))^25 * ((1/2) - u)^1 + 254486201679214542848 * (u - (1/4))^26 * ((1/2) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (254486201679214542848 * (u - (1/2))^0 * ((3/4) - u)^26 + 6385949732859782627328 * (u - (1/2))^1 * ((3/4) - u)^25 + 77546089496035396157440 * (u - (1/2))^2 * ((3/4) - u)^24 + 608331007671301581045760 * (u - (1/2))^3 * ((3/4) - u)^23 + 3470772300909608592998400 * (u - (1/2))^4 * ((3/4) - u)^22 + 15357976148174541764427776 * (u - (1/2))^5 * ((3/4) - u)^21 + 54814287448338018301116416 * (u - (1/2))^6 * ((3/4) - u)^20 + 161799166956153180436561920 * (u - (1/2))^7 * ((3/4) - u)^19 + 401363919074295032389304320 * (u - (1/2))^8 * ((3/4) - u)^18 + 845103405194807197680271360 * (u - (1/2))^9 * ((3/4) - u)^17 + 1519248312247082118895632384 * (u - (1/2))^10 * ((3/4) - u)^16 + 2338859538727346758593019904 * (u - (1/2))^11 * ((3/4) - u)^15 + 3086622361187259968619806720 * (u - (1/2))^12 * ((3/4) - u)^14 + 3490365481754580504752947200 * (u - (1/2))^13 * ((3/4) - u)^13 + 3376246540713252277379399680 * (u - (1/2))^14 * ((3/4) - u)^12 + 2785682084107883319751868416 * (u - (1/2))^15 * ((3/4) - u)^11 + 1952445332354397198983233536 * (u - (1/2))^16 * ((3/4) - u)^10 + 1156019859891937217263370240 * (u - (1/2))^17 * ((3/4) - u)^9 + 574002506110395556530913280 * (u - (1/2))^18 * ((3/4) - u)^8 + 236736239559906572683591680 * (u - (1/2))^19 * ((3/4) - u)^7 + 80081560705423633737170944 * (u - (1/2))^20 * ((3/4) - u)^6 + 21843798189810783795625984 * (u - (1/2))^21 * ((3/4) - u)^5 + 4691489127018749761536000 * (u - (1/2))^22 * ((3/4) - u)^4 + 765764169674203329904640 * (u - (1/2))^23 * ((3/4) - u)^3 + 89646484990857143336960 * (u - (1/2))^24 * ((3/4) - u)^2 + 6743163565048637865984 * (u - (1/2))^25 * ((3/4) - u)^1 + 246492182755107979264 * (u - (1/2))^26 * ((3/4) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 65536 / 4418157975 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 4418157975 - basis u := by
    have hid : (246492182755107979264 * (u - (3/4))^0 * ((1) - u)^26 + 6074429938216977055744 * (u - (3/4))^1 * ((1) - u)^25 + 72928144320065623080960 * (u - (3/4))^2 * ((1) - u)^24 + 572508233134820079779840 * (u - (3/4))^3 * ((1) - u)^23 + 3322777270038574735769600 * (u - (3/4))^4 * ((1) - u)^22 + 15224148107027088716906496 * (u - (3/4))^5 * ((1) - u)^21 + 57104354692403287457284096 * (u - (3/4))^6 * ((1) - u)^20 + 178642821090796975377203200 * (u - (3/4))^7 * ((1) - u)^19 + 469781839273013985117143040 * (u - (3/4))^8 * ((1) - u)^18 + 1040566115420299125362524160 * (u - (3/4))^9 * ((1) - u)^17 + 1939575605294414539337498624 * (u - (3/4))^10 * ((1) - u)^16 + 3034712279927972229738921984 * (u - (3/4))^11 * ((1) - u)^15 + 3970388894986790469936087040 * (u - (3/4))^12 * ((1) - u)^14 + 4319717236385351449056378880 * (u - (3/4))^13 * ((1) - u)^13 + 3877627524384579866465402880 * (u - (3/4))^14 * ((1) - u)^12 + 2840272982939834146541797376 * (u - (3/4))^15 * ((1) - u)^11 + 1672411553518195687508934656 * (u - (3/4))^16 * ((1) - u)^10 + 777633697837305987984261120 * (u - (3/4))^17 * ((1) - u)^9 + 282540042784500866036531200 * (u - (3/4))^18 * ((1) - u)^8 + 83939230188874952794439680 * (u - (3/4))^19 * ((1) - u)^7 + 25373523332855665885446144 * (u - (3/4))^20 * ((1) - u)^6 + 9841372839199560144257024 * (u - (3/4))^21 * ((1) - u)^5 + 3849865752372679351992320 * (u - (3/4))^22 * ((1) - u)^4 + 1091551492916624511467520 * (u - (3/4))^23 * ((1) - u)^3 + 184882492478753981071360 * (u - (3/4))^24 * ((1) - u)^2 + 14019525496019259228160 * (u - (3/4))^25 * ((1) - u)^1 + 0 * (u - (3/4))^26 * ((1) - u)^0) / 4418157975 = 65536/4418157975 - (u^19 - 171*u^17/37 + 11628*u^15/1295 - 3876*u^13/407 + 75582*u^11/12617 - 75582*u^9/33263 + 16796*u^7/33263 - 50388*u^5/831575 + 12597*u^3/3825245 - 4199*u/80330145) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 65536 / 4418157975 := by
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

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -65536 / 4418157975 ≤ basis u := by
  have h := basis_le (u := -u) (by rwa [abs_neg])
  rw [basis_odd] at h
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 65536 / 4418157975 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 - 19/148*y^18 + 2907/10360*y^16 - 969/2849*y^14 + 12597/50468*y^12 - 37791/332630*y^10 + 4199/133052*y^8 - 4199/831575*y^6 + 12597/30601960*y^4 - 4199/321320580*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-19)).div_const (148))).add ((((hasDerivAt_id x).pow 16).const_mul (2907)).div_const (10360))).add ((((hasDerivAt_id x).pow 14).const_mul (-969)).div_const (2849))).add ((((hasDerivAt_id x).pow 12).const_mul (12597)).div_const (50468))).add ((((hasDerivAt_id x).pow 10).const_mul (-37791)).div_const (332630))).add ((((hasDerivAt_id x).pow 8).const_mul (4199)).div_const (133052))).add ((((hasDerivAt_id x).pow 6).const_mul (-4199)).div_const (831575))).add ((((hasDerivAt_id x).pow 4).const_mul (12597)).div_const (30601960))).add ((((hasDerivAt_id x).pow 2).const_mul (-4199)).div_const (321320580)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 - 9/74*y^19 + 342/1295*y^17 - 646/2035*y^15 + 2907/12617*y^13 - 37791/365893*y^11 + 8398/299367*y^9 - 25194/5821025*y^7 + 12597/38252450*y^5 - 4199/481980870*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-9)).div_const (74))).add ((((hasDerivAt_id x).pow 17).const_mul (342)).div_const (1295))).add ((((hasDerivAt_id x).pow 15).const_mul (-646)).div_const (2035))).add ((((hasDerivAt_id x).pow 13).const_mul (2907)).div_const (12617))).add ((((hasDerivAt_id x).pow 11).const_mul (-37791)).div_const (365893))).add ((((hasDerivAt_id x).pow 9).const_mul (8398)).div_const (299367))).add ((((hasDerivAt_id x).pow 7).const_mul (-25194)).div_const (5821025))).add ((((hasDerivAt_id x).pow 5).const_mul (12597)).div_const (38252450))).add ((((hasDerivAt_id x).pow 3).const_mul (-4199)).div_const (481980870)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 - 171/1480*y^20 + 323/1295*y^18 - 969/3256*y^16 + 37791/176638*y^14 - 12597/133052*y^12 + 4199/166315*y^10 - 12597/3326300*y^8 + 4199/15300980*y^6 - 4199/642641160*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-171)).div_const (1480))).add ((((hasDerivAt_id x).pow 18).const_mul (323)).div_const (1295))).add ((((hasDerivAt_id x).pow 16).const_mul (-969)).div_const (3256))).add ((((hasDerivAt_id x).pow 14).const_mul (37791)).div_const (176638))).add ((((hasDerivAt_id x).pow 12).const_mul (-12597)).div_const (133052))).add ((((hasDerivAt_id x).pow 10).const_mul (4199)).div_const (166315))).add ((((hasDerivAt_id x).pow 8).const_mul (-12597)).div_const (3326300))).add ((((hasDerivAt_id x).pow 6).const_mul (4199)).div_const (15300980))).add ((((hasDerivAt_id x).pow 4).const_mul (-4199)).div_const (642641160)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 - 57/518*y^21 + 306/1295*y^19 - 114/407*y^17 + 12597/63085*y^15 - 2907/33263*y^13 + 8398/365893*y^11 - 8398/2494725*y^9 + 12597/53553430*y^7 - 4199/803301450*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-57)).div_const (518))).add ((((hasDerivAt_id x).pow 19).const_mul (306)).div_const (1295))).add ((((hasDerivAt_id x).pow 17).const_mul (-114)).div_const (407))).add ((((hasDerivAt_id x).pow 15).const_mul (12597)).div_const (63085))).add ((((hasDerivAt_id x).pow 13).const_mul (-2907)).div_const (33263))).add ((((hasDerivAt_id x).pow 11).const_mul (8398)).div_const (365893))).add ((((hasDerivAt_id x).pow 9).const_mul (-8398)).div_const (2494725))).add ((((hasDerivAt_id x).pow 7).const_mul (12597)).div_const (53553430))).add ((((hasDerivAt_id x).pow 5).const_mul (-4199)).div_const (803301450)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 171/1628*y^22 + 2907/12950*y^20 - 323/1221*y^18 + 37791/201872*y^16 - 37791/465682*y^14 + 4199/199578*y^12 - 12597/4157875*y^10 + 12597/61203920*y^8 - 4199/963961740*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-171)).div_const (1628))).add ((((hasDerivAt_id x).pow 20).const_mul (2907)).div_const (12950))).add ((((hasDerivAt_id x).pow 18).const_mul (-323)).div_const (1221))).add ((((hasDerivAt_id x).pow 16).const_mul (37791)).div_const (201872))).add ((((hasDerivAt_id x).pow 14).const_mul (-37791)).div_const (465682))).add ((((hasDerivAt_id x).pow 12).const_mul (4199)).div_const (199578))).add ((((hasDerivAt_id x).pow 10).const_mul (-12597)).div_const (4157875))).add ((((hasDerivAt_id x).pow 8).const_mul (12597)).div_const (61203920))).add ((((hasDerivAt_id x).pow 6).const_mul (-4199)).div_const (963961740)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 171/1702*y^23 + 1938/9065*y^21 - 102/407*y^19 + 2223/12617*y^17 - 12597/166315*y^15 + 646/33263*y^13 - 25194/9147325*y^11 + 4199/22951470*y^9 - 4199/1124622030*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-171)).div_const (1702))).add ((((hasDerivAt_id x).pow 21).const_mul (1938)).div_const (9065))).add ((((hasDerivAt_id x).pow 19).const_mul (-102)).div_const (407))).add ((((hasDerivAt_id x).pow 17).const_mul (2223)).div_const (12617))).add ((((hasDerivAt_id x).pow 15).const_mul (-12597)).div_const (166315))).add ((((hasDerivAt_id x).pow 13).const_mul (646)).div_const (33263))).add ((((hasDerivAt_id x).pow 11).const_mul (-25194)).div_const (9147325))).add ((((hasDerivAt_id x).pow 9).const_mul (4199)).div_const (22951470))).add ((((hasDerivAt_id x).pow 7).const_mul (-4199)).div_const (1124622030)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 57/592*y^24 + 2907/14245*y^22 - 969/4070*y^20 + 4199/25234*y^18 - 37791/532208*y^16 + 4199/232841*y^14 - 4199/1663150*y^12 + 12597/76504900*y^10 - 4199/1285282320*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-57)).div_const (592))).add ((((hasDerivAt_id x).pow 22).const_mul (2907)).div_const (14245))).add ((((hasDerivAt_id x).pow 20).const_mul (-969)).div_const (4070))).add ((((hasDerivAt_id x).pow 18).const_mul (4199)).div_const (25234))).add ((((hasDerivAt_id x).pow 16).const_mul (-37791)).div_const (532208))).add ((((hasDerivAt_id x).pow 14).const_mul (4199)).div_const (232841))).add ((((hasDerivAt_id x).pow 12).const_mul (-4199)).div_const (1663150))).add ((((hasDerivAt_id x).pow 10).const_mul (12597)).div_const (76504900))).add ((((hasDerivAt_id x).pow 8).const_mul (-4199)).div_const (1285282320)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 171/1850*y^25 + 5814/29785*y^23 - 646/2849*y^21 + 1989/12617*y^19 - 2223/33263*y^17 + 8398/498945*y^15 - 1938/831575*y^13 + 12597/84155390*y^11 - 4199/1445942610*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-171)).div_const (1850))).add ((((hasDerivAt_id x).pow 23).const_mul (5814)).div_const (29785))).add ((((hasDerivAt_id x).pow 21).const_mul (-646)).div_const (2849))).add ((((hasDerivAt_id x).pow 19).const_mul (1989)).div_const (12617))).add ((((hasDerivAt_id x).pow 17).const_mul (-2223)).div_const (33263))).add ((((hasDerivAt_id x).pow 15).const_mul (8398)).div_const (498945))).add ((((hasDerivAt_id x).pow 13).const_mul (-1938)).div_const (831575))).add ((((hasDerivAt_id x).pow 11).const_mul (12597)).div_const (84155390))).add ((((hasDerivAt_id x).pow 9).const_mul (-4199)).div_const (1445942610)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 171/1924*y^26 + 969/5180*y^24 - 969/4477*y^22 + 37791/252340*y^20 - 4199/66526*y^18 + 4199/266104*y^16 - 12597/5821025*y^14 + 4199/30601960*y^12 - 4199/1606602900*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-171)).div_const (1924))).add ((((hasDerivAt_id x).pow 24).const_mul (969)).div_const (5180))).add ((((hasDerivAt_id x).pow 22).const_mul (-969)).div_const (4477))).add ((((hasDerivAt_id x).pow 20).const_mul (37791)).div_const (252340))).add ((((hasDerivAt_id x).pow 18).const_mul (-4199)).div_const (66526))).add ((((hasDerivAt_id x).pow 16).const_mul (4199)).div_const (266104))).add ((((hasDerivAt_id x).pow 14).const_mul (-12597)).div_const (5821025))).add ((((hasDerivAt_id x).pow 12).const_mul (4199)).div_const (30601960))).add ((((hasDerivAt_id x).pow 10).const_mul (-4199)).div_const (1606602900)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 19/222*y^27 + 5814/32375*y^25 - 1938/9361*y^23 + 12597/88319*y^21 - 1989/33263*y^19 + 494/33263*y^17 - 8398/4157875*y^15 + 969/7650490*y^13 - 4199/1767263190*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-19)).div_const (222))).add ((((hasDerivAt_id x).pow 25).const_mul (5814)).div_const (32375))).add ((((hasDerivAt_id x).pow 23).const_mul (-1938)).div_const (9361))).add ((((hasDerivAt_id x).pow 21).const_mul (12597)).div_const (88319))).add ((((hasDerivAt_id x).pow 19).const_mul (-1989)).div_const (33263))).add ((((hasDerivAt_id x).pow 17).const_mul (494)).div_const (33263))).add ((((hasDerivAt_id x).pow 15).const_mul (-8398)).div_const (4157875))).add ((((hasDerivAt_id x).pow 13).const_mul (969)).div_const (7650490))).add ((((hasDerivAt_id x).pow 11).const_mul (-4199)).div_const (1767263190)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 171/2072*y^28 + 2907/16835*y^26 - 323/1628*y^24 + 37791/277574*y^22 - 37791/665260*y^20 + 4199/299367*y^18 - 12597/6652600*y^16 + 12597/107106860*y^14 - 4199/1927923480*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-171)).div_const (2072))).add ((((hasDerivAt_id x).pow 26).const_mul (2907)).div_const (16835))).add ((((hasDerivAt_id x).pow 24).const_mul (-323)).div_const (1628))).add ((((hasDerivAt_id x).pow 22).const_mul (37791)).div_const (277574))).add ((((hasDerivAt_id x).pow 20).const_mul (-37791)).div_const (665260))).add ((((hasDerivAt_id x).pow 18).const_mul (4199)).div_const (299367))).add ((((hasDerivAt_id x).pow 16).const_mul (-12597)).div_const (6652600))).add ((((hasDerivAt_id x).pow 14).const_mul (12597)).div_const (107106860))).add ((((hasDerivAt_id x).pow 12).const_mul (-4199)).div_const (1927923480)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 171/2146*y^29 + 646/3885*y^27 - 1938/10175*y^25 + 37791/290191*y^23 - 12597/232841*y^21 + 442/33263*y^19 - 1482/831575*y^17 + 4199/38252450*y^15 - 323/160660290*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-171)).div_const (2146))).add ((((hasDerivAt_id x).pow 27).const_mul (646)).div_const (3885))).add ((((hasDerivAt_id x).pow 25).const_mul (-1938)).div_const (10175))).add ((((hasDerivAt_id x).pow 23).const_mul (37791)).div_const (290191))).add ((((hasDerivAt_id x).pow 21).const_mul (-12597)).div_const (232841))).add ((((hasDerivAt_id x).pow 19).const_mul (442)).div_const (33263))).add ((((hasDerivAt_id x).pow 17).const_mul (-1482)).div_const (831575))).add ((((hasDerivAt_id x).pow 15).const_mul (4199)).div_const (38252450))).add ((((hasDerivAt_id x).pow 13).const_mul (-323)).div_const (160660290)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 57/740*y^30 + 2907/18130*y^28 - 969/5291*y^26 + 12597/100936*y^24 - 37791/731786*y^22 + 4199/332630*y^20 - 4199/2494725*y^18 + 12597/122407840*y^16 - 4199/2249244060*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-57)).div_const (740))).add ((((hasDerivAt_id x).pow 28).const_mul (2907)).div_const (18130))).add ((((hasDerivAt_id x).pow 26).const_mul (-969)).div_const (5291))).add ((((hasDerivAt_id x).pow 24).const_mul (12597)).div_const (100936))).add ((((hasDerivAt_id x).pow 22).const_mul (-37791)).div_const (731786))).add ((((hasDerivAt_id x).pow 20).const_mul (4199)).div_const (332630))).add ((((hasDerivAt_id x).pow 18).const_mul (-4199)).div_const (2494725))).add ((((hasDerivAt_id x).pow 16).const_mul (12597)).div_const (122407840))).add ((((hasDerivAt_id x).pow 14).const_mul (-4199)).div_const (2249244060)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 171/2294*y^31 + 5814/37555*y^29 - 646/3663*y^27 + 37791/315425*y^25 - 37791/765049*y^23 + 8398/698523*y^21 - 1326/831575*y^19 + 741/7650490*y^17 - 4199/2409904350*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-171)).div_const (2294))).add ((((hasDerivAt_id x).pow 29).const_mul (5814)).div_const (37555))).add ((((hasDerivAt_id x).pow 27).const_mul (-646)).div_const (3663))).add ((((hasDerivAt_id x).pow 25).const_mul (37791)).div_const (315425))).add ((((hasDerivAt_id x).pow 23).const_mul (-37791)).div_const (765049))).add ((((hasDerivAt_id x).pow 21).const_mul (8398)).div_const (698523))).add ((((hasDerivAt_id x).pow 19).const_mul (-1326)).div_const (831575))).add ((((hasDerivAt_id x).pow 17).const_mul (741)).div_const (7650490))).add ((((hasDerivAt_id x).pow 15).const_mul (-4199)).div_const (2409904350)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 171/2368*y^32 + 969/6475*y^30 - 969/5698*y^28 + 2907/25234*y^26 - 12597/266104*y^24 + 4199/365893*y^22 - 12597/8315750*y^20 + 4199/45902940*y^18 - 4199/2570564640*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-171)).div_const (2368))).add ((((hasDerivAt_id x).pow 30).const_mul (969)).div_const (6475))).add ((((hasDerivAt_id x).pow 28).const_mul (-969)).div_const (5698))).add ((((hasDerivAt_id x).pow 26).const_mul (2907)).div_const (25234))).add ((((hasDerivAt_id x).pow 24).const_mul (-12597)).div_const (266104))).add ((((hasDerivAt_id x).pow 22).const_mul (4199)).div_const (365893))).add ((((hasDerivAt_id x).pow 20).const_mul (-12597)).div_const (8315750))).add ((((hasDerivAt_id x).pow 18).const_mul (4199)).div_const (45902940))).add ((((hasDerivAt_id x).pow 16).const_mul (-4199)).div_const (2570564640)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 57/814*y^33 + 5814/40145*y^31 - 1938/11803*y^29 + 4199/37851*y^27 - 37791/831575*y^25 + 8398/765049*y^23 - 8398/5821025*y^21 + 663/7650490*y^19 - 247/160660290*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-57)).div_const (814))).add ((((hasDerivAt_id x).pow 31).const_mul (5814)).div_const (40145))).add ((((hasDerivAt_id x).pow 29).const_mul (-1938)).div_const (11803))).add ((((hasDerivAt_id x).pow 27).const_mul (4199)).div_const (37851))).add ((((hasDerivAt_id x).pow 25).const_mul (-37791)).div_const (831575))).add ((((hasDerivAt_id x).pow 23).const_mul (8398)).div_const (765049))).add ((((hasDerivAt_id x).pow 21).const_mul (-8398)).div_const (5821025))).add ((((hasDerivAt_id x).pow 19).const_mul (663)).div_const (7650490))).add ((((hasDerivAt_id x).pow 17).const_mul (-247)).div_const (160660290)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 171/2516*y^34 + 2907/20720*y^32 - 323/2035*y^30 + 37791/353276*y^28 - 2907/66526*y^26 + 4199/399156*y^24 - 12597/9147325*y^22 + 12597/153009800*y^20 - 4199/2891885220*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-171)).div_const (2516))).add ((((hasDerivAt_id x).pow 32).const_mul (2907)).div_const (20720))).add ((((hasDerivAt_id x).pow 30).const_mul (-323)).div_const (2035))).add ((((hasDerivAt_id x).pow 28).const_mul (37791)).div_const (353276))).add ((((hasDerivAt_id x).pow 26).const_mul (-2907)).div_const (66526))).add ((((hasDerivAt_id x).pow 24).const_mul (4199)).div_const (399156))).add ((((hasDerivAt_id x).pow 22).const_mul (-12597)).div_const (9147325))).add ((((hasDerivAt_id x).pow 20).const_mul (12597)).div_const (153009800))).add ((((hasDerivAt_id x).pow 18).const_mul (-4199)).div_const (2891885220)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 171/2590*y^35 + 1938/14245*y^33 - 1938/12617*y^31 + 37791/365893*y^29 - 4199/99789*y^27 + 8398/831575*y^25 - 25194/19126225*y^23 + 4199/53553430*y^21 - 221/160660290*y^19)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-171)).div_const (2590))).add ((((hasDerivAt_id x).pow 33).const_mul (1938)).div_const (14245))).add ((((hasDerivAt_id x).pow 31).const_mul (-1938)).div_const (12617))).add ((((hasDerivAt_id x).pow 29).const_mul (37791)).div_const (365893))).add ((((hasDerivAt_id x).pow 27).const_mul (-4199)).div_const (99789))).add ((((hasDerivAt_id x).pow 25).const_mul (8398)).div_const (831575))).add ((((hasDerivAt_id x).pow 23).const_mul (-25194)).div_const (19126225))).add ((((hasDerivAt_id x).pow 21).const_mul (4199)).div_const (53553430))).add ((((hasDerivAt_id x).pow 19).const_mul (-221)).div_const (160660290)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 19/296*y^36 + 171/1295*y^34 - 969/6512*y^32 + 12597/126170*y^30 - 37791/931364*y^28 + 323/33263*y^26 - 4199/3326300*y^24 + 12597/168310780*y^22 - 4199/3213205800*y^20)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-19)).div_const (296))).add ((((hasDerivAt_id x).pow 34).const_mul (171)).div_const (1295))).add ((((hasDerivAt_id x).pow 32).const_mul (-969)).div_const (6512))).add ((((hasDerivAt_id x).pow 30).const_mul (12597)).div_const (126170))).add ((((hasDerivAt_id x).pow 28).const_mul (-37791)).div_const (931364))).add ((((hasDerivAt_id x).pow 26).const_mul (323)).div_const (33263))).add ((((hasDerivAt_id x).pow 24).const_mul (-4199)).div_const (3326300))).add ((((hasDerivAt_id x).pow 22).const_mul (12597)).div_const (168310780))).add ((((hasDerivAt_id x).pow 20).const_mul (-4199)).div_const (3213205800)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 19 * (basis u / 2) = 4294967296/761284675790187924375 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/78*y^39 - 171/2738*y^37 + 5814/45325*y^35 - 646/4477*y^33 + 37791/391127*y^31 - 37791/964627*y^29 + 8398/898101*y^27 - 25194/20789375*y^25 + 12597/175961270*y^23 - 4199/3373866090*y^21)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 39).div_const (78)).add ((((hasDerivAt_id x).pow 37).const_mul (-171)).div_const (2738))).add ((((hasDerivAt_id x).pow 35).const_mul (5814)).div_const (45325))).add ((((hasDerivAt_id x).pow 33).const_mul (-646)).div_const (4477))).add ((((hasDerivAt_id x).pow 31).const_mul (37791)).div_const (391127))).add ((((hasDerivAt_id x).pow 29).const_mul (-37791)).div_const (964627))).add ((((hasDerivAt_id x).pow 27).const_mul (8398)).div_const (898101))).add ((((hasDerivAt_id x).pow 25).const_mul (-25194)).div_const (20789375))).add ((((hasDerivAt_id x).pow 23).const_mul (12597)).div_const (175961270))).add ((((hasDerivAt_id x).pow 21).const_mul (-4199)).div_const (3373866090)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 20 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/80*y^40 - 9/148*y^38 + 323/2590*y^36 - 57/407*y^34 + 37791/403744*y^32 - 12597/332630*y^30 + 4199/465682*y^28 - 969/831575*y^26 + 4199/61203920*y^24 - 4199/3534526380*y^22)
      (x ^ 20 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 40).div_const (80)).add ((((hasDerivAt_id x).pow 38).const_mul (-9)).div_const (148))).add ((((hasDerivAt_id x).pow 36).const_mul (323)).div_const (2590))).add ((((hasDerivAt_id x).pow 34).const_mul (-57)).div_const (407))).add ((((hasDerivAt_id x).pow 32).const_mul (37791)).div_const (403744))).add ((((hasDerivAt_id x).pow 30).const_mul (-12597)).div_const (332630))).add ((((hasDerivAt_id x).pow 28).const_mul (4199)).div_const (465682))).add ((((hasDerivAt_id x).pow 26).const_mul (-969)).div_const (831575))).add ((((hasDerivAt_id x).pow 24).const_mul (4199)).div_const (61203920))).add ((((hasDerivAt_id x).pow 22).const_mul (-4199)).div_const (3534526380)))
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 19 * (basis u / 2) = 4294967296/761284675790187924375 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 19 * (basis u / 2))
      = fun u : ℝ => (-1/1162261467*k^19) * (u ^ 0 * (basis u / 2)) + (19/387420489*k^18) * (u ^ 1 * (basis u / 2)) + (-19/14348907*k^17) * (u ^ 2 * (basis u / 2)) + (323/14348907*k^16) * (u ^ 3 * (basis u / 2)) + (-1292/4782969*k^15) * (u ^ 4 * (basis u / 2)) + (1292/531441*k^14) * (u ^ 5 * (basis u / 2)) + (-9044/531441*k^13) * (u ^ 6 * (basis u / 2)) + (16796/177147*k^12) * (u ^ 7 * (basis u / 2)) + (-8398/19683*k^11) * (u ^ 8 * (basis u / 2)) + (92378/59049*k^10) * (u ^ 9 * (basis u / 2)) + (-92378/19683*k^9) * (u ^ 10 * (basis u / 2)) + (8398/729*k^8) * (u ^ 11 * (basis u / 2)) + (-16796/729*k^7) * (u ^ 12 * (basis u / 2)) + (9044/243*k^6) * (u ^ 13 * (basis u / 2)) + (-1292/27*k^5) * (u ^ 14 * (basis u / 2)) + (1292/27*k^4) * (u ^ 15 * (basis u / 2)) + (-323/9*k^3) * (u ^ 16 * (basis u / 2)) + (19*k^2) * (u ^ 17 * (basis u / 2)) + (-19/3*k) * (u ^ 18 * (basis u / 2)) + (1) * (u ^ 19 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19]
  ring


set_option maxHeartbeats 3200000 in
theorem moment20 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 20 * (basis u / 2) = -17179869184*k/456770805474112754625 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 20 * (basis u / 2))
      = fun u : ℝ => (1/3486784401*k^20) * (u ^ 0 * (basis u / 2)) + (-20/1162261467*k^19) * (u ^ 1 * (basis u / 2)) + (190/387420489*k^18) * (u ^ 2 * (basis u / 2)) + (-380/43046721*k^17) * (u ^ 3 * (basis u / 2)) + (1615/14348907*k^16) * (u ^ 4 * (basis u / 2)) + (-5168/4782969*k^15) * (u ^ 5 * (basis u / 2)) + (12920/1594323*k^14) * (u ^ 6 * (basis u / 2)) + (-25840/531441*k^13) * (u ^ 7 * (basis u / 2)) + (41990/177147*k^12) * (u ^ 8 * (basis u / 2)) + (-167960/177147*k^11) * (u ^ 9 * (basis u / 2)) + (184756/59049*k^10) * (u ^ 10 * (basis u / 2)) + (-167960/19683*k^9) * (u ^ 11 * (basis u / 2)) + (41990/2187*k^8) * (u ^ 12 * (basis u / 2)) + (-25840/729*k^7) * (u ^ 13 * (basis u / 2)) + (12920/243*k^6) * (u ^ 14 * (basis u / 2)) + (-5168/81*k^5) * (u ^ 15 * (basis u / 2)) + (1615/27*k^4) * (u ^ 16 * (basis u / 2)) + (-380/9*k^3) * (u ^ 17 * (basis u / 2)) + (190/9*k^2) * (u ^ 18 * (basis u / 2)) + (-20/3*k) * (u ^ 19 * (basis u / 2)) + (1) * (u ^ 20 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20]
  ring


end

end NonadecicLegendreCap

#print axioms NonadecicLegendreCap.integral_basis_half
#print axioms NonadecicLegendreCap.integral_F
#print axioms NonadecicLegendreCap.R_pos_of_pos_sq_interval1
#print axioms NonadecicLegendreCap.R_pos_of_pos_sq_interval9
#print axioms NonadecicLegendreCap.basis_abs_le
#print axioms NonadecicLegendreCap.moment18
#print axioms NonadecicLegendreCap.moment19
#print axioms NonadecicLegendreCap.moment20
