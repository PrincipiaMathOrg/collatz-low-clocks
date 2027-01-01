import Mathlib

/-!
Heptadecic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace HeptadecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589

def F (t : ℝ) : ℝ :=
  1/36*t^18 - 17/132*t^16 + 85/341*t^14 - 7735/29667*t^12 + 7735/48546*t^10 - 1547/26970*t^8 + 10829/930465*t^6 - 221/186093*t^4 + 221/4714356*t^2 - 13/42429204

def R (t : ℝ) : ℝ :=
  1/684*t^19 - 1/132*t^17 + 17/1023*t^15 - 595/29667*t^13 + 7735/534006*t^11 - 1547/242730*t^9 + 1547/930465*t^7 - 221/930465*t^5 + 221/14143068*t^3 - 13/42429204*t

def D (y : ℝ) : ℝ := 3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715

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
theorem basis_one : basis 1 = 32768 / 583401555 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -32768 / 583401555 := by unfold basis; norm_num
theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := ((((((((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-17)).div_const (132))).add ((((hasDerivAt_id x).pow 14).const_mul (85)).div_const (341))).add ((((hasDerivAt_id x).pow 12).const_mul (-7735)).div_const (29667))).add ((((hasDerivAt_id x).pow 10).const_mul (7735)).div_const (48546))).add ((((hasDerivAt_id x).pow 8).const_mul (-1547)).div_const (26970))).add ((((hasDerivAt_id x).pow 6).const_mul (10829)).div_const (930465))).add ((((hasDerivAt_id x).pow 4).const_mul (-221)).div_const (186093))).add ((((hasDerivAt_id x).pow 2).const_mul (221)).div_const (4714356))).add (hasDerivAt_const x (-13/42429204)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := ((((((((((((hasDerivAt_id x).pow 19).div_const (684)).add ((((hasDerivAt_id x).pow 17).const_mul (-1)).div_const (132))).add ((((hasDerivAt_id x).pow 15).const_mul (17)).div_const (1023))).add ((((hasDerivAt_id x).pow 13).const_mul (-595)).div_const (29667))).add ((((hasDerivAt_id x).pow 11).const_mul (7735)).div_const (534006))).add ((((hasDerivAt_id x).pow 9).const_mul (-1547)).div_const (242730))).add ((((hasDerivAt_id x).pow 7).const_mul (1547)).div_const (930465))).add ((((hasDerivAt_id x).pow 5).const_mul (-221)).div_const (930465))).add ((((hasDerivAt_id x).pow 3).const_mul (221)).div_const (14143068))).add ((((hasDerivAt_id x).pow 1).const_mul (-13)).div_const (42429204)))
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
      (3411705 * (t^2)^7 - 10855425 * (t^2)^6 + 13656825 * (t^2)^5
        - 8633625 * (t^2)^4 + 2877875 * (t^2)^3 - 483483 * (t^2)^2
        + 35035 * (t^2) - 715) / 2333606220 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 2333606220 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.032277, 0.124993, 0.266324, 0.438251, 0.618855, 0.785130, 0.915987. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    D (322/10000 : ℝ) < 0 ∧ 0 < D (323/10000 : ℝ) ∧
    0 < D (1249/10000 : ℝ) ∧ D (1250/10000 : ℝ) < 0 ∧
    D (2663/10000 : ℝ) < 0 ∧ 0 < D (2664/10000 : ℝ) ∧
    0 < D (4382/10000 : ℝ) ∧ D (4383/10000 : ℝ) < 0 ∧
    D (6188/10000 : ℝ) < 0 ∧ 0 < D (6189/10000 : ℝ) ∧
    0 < D (7851/10000 : ℝ) ∧ D (7852/10000 : ℝ) < 0 ∧
    D (9159/10000 : ℝ) < 0 ∧ 0 < D (9160/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_neg_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (161/5000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (161/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715)) := by
    have ha := ha'
    have hb := hb'
    have hid : (55859375000000000000000000000 * (y - (0))^0 * ((161/5000) - y)^7 + 302880703125000000000000000000 * (y - (0))^1 * ((161/5000) - y)^6 + 683400977634375000000000000000 * (y - (0))^2 * ((161/5000) - y)^5 + 821366103135703125000000000000 * (y - (0))^3 * ((161/5000) - y)^4 + 554715688380431703125000000000 * (y - (0))^4 * ((161/5000) - y)^3 + 199759617409128401454375000000 * (y - (0))^5 * ((161/5000) - y)^2 + 30101233103196678190067125000 * (y - (0))^6 * ((161/5000) - y)^1 + 70840881682244315970195695 * (y - (0))^7 * ((161/5000) - y)^0) / 2804020163098721 = -(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval2 {y : ℝ} (ha : (323/10000 : ℝ) < y) (hb : y < (1249/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (323/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1249/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by
    have ha := ha'
    have hb := hb'
    have hid : (2675490910136207998128321635 * (y - (323/10000))^0 * ((1249/10000) - y)^7 + 10869301417928456887912722834535 * (y - (323/10000))^1 * ((1249/10000) - y)^6 + 43359688223876064504448689648615 * (y - (323/10000))^2 * ((1249/10000) - y)^5 + 68920769819923271196129755612075 * (y - (323/10000))^3 * ((1249/10000) - y)^4 + 54530315642451345786930993783225 * (y - (323/10000))^4 * ((1249/10000) - y)^3 + 21471558801009593733640223466405 * (y - (323/10000))^5 * ((1249/10000) - y)^2 + 3370311849946595326111394515005 * (y - (323/10000))^6 * ((1249/10000) - y)^1 + 3352980479748595091677569545 * (y - (323/10000))^7 * ((1249/10000) - y)^0) / 583817228315046958976 = 3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval3 {y : ℝ} (ha : (1/8 : ℝ) < y) (hb : y < (2663/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (1/8 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2663/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715)) := by
    have ha := ha'
    have hb := hb'
    have hid : (1654624938964843750000000 * (y - (1/8))^0 * ((2663/10000) - y)^7 + 32512481945037841796875000000 * (y - (1/8))^1 * ((2663/10000) - y)^6 + 175347428358956909179687500000 * (y - (1/8))^2 * ((2663/10000) - y)^5 + 335190736626607849121093750000 * (y - (1/8))^3 * ((2663/10000) - y)^4 + 298649025895204238720703125000 * (y - (1/8))^4 * ((2663/10000) - y)^3 + 126821339571986546471414062500 * (y - (1/8))^5 * ((2663/10000) - y)^2 + 20774396317763308242297756250 * (y - (1/8))^6 * ((2663/10000) - y)^1 + 3566326199782498643860645 * (y - (1/8))^7 * ((2663/10000) - y)^0) / 71630087311593792081 = -(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval4 {y : ℝ} (ha : (333/1250 : ℝ) < y) (hb : y < (2191/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (333/1250 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2191/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by
    have ha := ha'
    have hb := hb'
    have hid : (13635945189933573841469440 * (y - (333/1250))^0 * ((2191/5000) - y)^7 + 31034680261539900107988439040 * (y - (333/1250))^1 * ((2191/5000) - y)^6 + 181750005359925032327163202560 * (y - (333/1250))^2 * ((2191/5000) - y)^5 + 390911043419484813717207788800 * (y - (333/1250))^3 * ((2191/5000) - y)^4 + 383978613799060287211825454400 * (y - (333/1250))^4 * ((2191/5000) - y)^3 + 174989962107054968152006054320 * (y - (333/1250))^5 * ((2191/5000) - y)^2 + 30024924061740200442337841220 * (y - (333/1250))^6 * ((2191/5000) - y)^1 + 8892259000038791365159855 * (y - (333/1250))^7 * ((2191/5000) - y)^0) / 345105711415338434419 = 3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval5 {y : ℝ} (ha : (4383/10000 : ℝ) < y) (hb : y < (1547/2500 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (4383/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1547/2500 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715)) := by
    have ha := ha'
    have hb := hb'
    have hid : (218876393651540824512750293 * (y - (4383/10000))^0 * ((1547/2500) - y)^7 + 807574636592663762061502738636 * (y - (4383/10000))^1 * ((1547/2500) - y)^6 + 4979357295330345761773360691088 * (y - (4383/10000))^2 * ((1547/2500) - y)^5 + 11575950756879135852645363769280 * (y - (4383/10000))^3 * ((1547/2500) - y)^4 + 12508372250659480088755437838080 * (y - (4383/10000))^4 * ((1547/2500) - y)^3 + 6185864554618961465227470332928 * (y - (4383/10000))^5 * ((1547/2500) - y)^2 + 1124379161191080212652024999936 * (y - (4383/10000))^6 * ((1547/2500) - y)^1 + 344274469438794851682172928 * (y - (4383/10000))^7 * ((1547/2500) - y)^0) / 12484479465357564390625 = -(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval6 {y : ℝ} (ha : (6189/10000 : ℝ) < y) (hb : y < (7851/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (6189/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (7851/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by
    have ha := ha'
    have hb := hb'
    have hid : (1387423303661803995516130445 * (y - (6189/10000))^0 * ((7851/10000) - y)^7 + 5177936859560419897877460818285 * (y - (6189/10000))^1 * ((7851/10000) - y)^6 + 33372444811072552656869257062945 * (y - (6189/10000))^2 * ((7851/10000) - y)^5 + 83116043580396401926235645045425 * (y - (6189/10000))^3 * ((7851/10000) - y)^4 + 98926343421124265921151960257575 * (y - (6189/10000))^4 * ((7851/10000) - y)^3 + 55168213701451105166283399311655 * (y - (6189/10000))^5 * ((7851/10000) - y)^2 + 11044507690381232587247717284715 * (y - (6189/10000))^6 * ((7851/10000) - y)^1 + 1994901174363350726244088955 * (y - (6189/10000))^7 * ((7851/10000) - y)^0) / 35028144784082261467008 = 3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval7 {y : ℝ} (ha : (1963/2500 : ℝ) < y) (hb : y < (9159/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (1963/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (9159/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715)) := by
    have ha := ha'
    have hb := hb'
    have hid : (4646008616670938309005557760 * (y - (1963/2500))^0 * ((9159/10000) - y)^7 + 8717416472082774385834373181440 * (y - (1963/2500))^1 * ((9159/10000) - y)^6 + 59032195910502348157526160061440 * (y - (1963/2500))^2 * ((9159/10000) - y)^5 + 159037143657375290248798448300800 * (y - (1963/2500))^3 * ((9159/10000) - y)^4 + 213014215164975450838620951633600 * (y - (1963/2500))^4 * ((9159/10000) - y)^3 + 141927586476085075167608312016720 * (y - (1963/2500))^5 * ((9159/10000) - y)^2 + 37678460836772525915793898571580 * (y - (1963/2500))^6 * ((9159/10000) - y)^1 + 25143305245367461843786345105 * (y - (1963/2500))^7 * ((9159/10000) - y)^0) / 6515220418672946859443 = -(3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval8 {y : ℝ} (ha : (229/250 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (229/250 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715) := by
    have ha := ha'
    have hb := hb'
    have hid : (21967856806155095 * (y - (229/250))^0 * ((1) - y)^7 + 147766586545956927500 * (y - (229/250))^1 * ((1) - y)^6 + 1097330968481370000000 * (y - (229/250))^2 * ((1) - y)^5 + 3380705819575000000000 * (y - (229/250))^3 * ((1) - y)^4 + 5531623825000000000000 * (y - (229/250))^4 * ((1) - y)^3 + 5071510500000000000000 * (y - (229/250))^5 * ((1) - y)^2 + 2471000000000000000000 * (y - (229/250))^6 * ((1) - y)^1 + 500000000000000000000 * (y - (229/250))^7 * ((1) - y)^0) / 1801088541 = 3411705*y^7 - 10855425*y^6 + 13656825*y^5 - 8633625*y^4 + 2877875*y^3 - 483483*y^2 + 35035*y - 715 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 7), mul_pos (pow_pos ha 1) (pow_pos hb 6), mul_pos (pow_pos ha 2) (pow_pos hb 5), mul_pos (pow_pos ha 3) (pow_pos hb 4), mul_pos (pow_pos ha 4) (pow_pos hb 3), mul_pos (pow_pos ha 5) (pow_pos hb 2), mul_pos (pow_pos ha 6) (pow_pos hb 1), mul_pos (pow_pos ha 7) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_neg_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (161/5000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval1 {t : ℝ}
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (161/5000 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval2 {t : ℝ}
    (ht : 0 < t) (h1 : (323/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1249/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval2 {t : ℝ}
    (ht : t < 0) (h1 : (323/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1249/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval3 {t : ℝ}
    (ht : 0 < t) (h1 : (1/8 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2663/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval3 {t : ℝ}
    (ht : t < 0) (h1 : (1/8 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2663/10000 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval4 {t : ℝ}
    (ht : 0 < t) (h1 : (333/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2191/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval4 {t : ℝ}
    (ht : t < 0) (h1 : (333/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2191/5000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval5 {t : ℝ}
    (ht : 0 < t) (h1 : (4383/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1547/2500 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval5 {t : ℝ}
    (ht : t < 0) (h1 : (4383/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1547/2500 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval6 {t : ℝ}
    (ht : 0 < t) (h1 : (6189/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (7851/10000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval6 {t : ℝ}
    (ht : t < 0) (h1 : (6189/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (7851/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_neg_of_pos_sq_interval7 {t : ℝ}
    (ht : 0 < t) (h1 : (1963/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9159/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval7 {t : ℝ}
    (ht : t < 0) (h1 : (1963/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9159/10000 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval8 {t : ℝ}
    (ht : 0 < t) (h1 : (229/250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval8 {t : ℝ}
    (ht : t < 0) (h1 : (229/250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval8 (y := t ^ 2) h1 h2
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
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (72057594037927936 * (u - (-1))^0 * ((-3/4) - u)^20 + 63050394783186944 * (u - (-1))^1 * ((-3/4) - u)^19 + 598978750440275968 * (u - (-1))^2 * ((-3/4) - u)^18 + 27595806716712714240 * (u - (-1))^3 * ((-3/4) - u)^17 + 214755942634138632192 * (u - (-1))^4 * ((-3/4) - u)^16 + 865458948211136790528 * (u - (-1))^5 * ((-3/4) - u)^15 + 2255347586963871891456 * (u - (-1))^6 * ((-3/4) - u)^14 + 4178617631957185462272 * (u - (-1))^7 * ((-3/4) - u)^13 + 5813167231960728207360 * (u - (-1))^8 * ((-3/4) - u)^12 + 6327970878017469677568 * (u - (-1))^9 * ((-3/4) - u)^11 + 5618022029402648346624 * (u - (-1))^10 * ((-3/4) - u)^10 + 4264318216062621450240 * (u - (-1))^11 * ((-3/4) - u)^9 + 2889223692201461022720 * (u - (-1))^12 * ((-3/4) - u)^8 + 1771302717409032929280 * (u - (-1))^13 * ((-3/4) - u)^7 + 954477742290707742720 * (u - (-1))^14 * ((-3/4) - u)^6 + 428335965881139068928 * (u - (-1))^15 * ((-3/4) - u)^5 + 151259636452742431488 * (u - (-1))^16 * ((-3/4) - u)^4 + 39728196075039356736 * (u - (-1))^17 * ((-3/4) - u)^3 + 7237378913324749760 * (u - (-1))^18 * ((-3/4) - u)^2 + 813289032620953024 * (u - (-1))^19 * ((-3/4) - u)^1 + 42422593640361536 * (u - (-1))^20 * ((-3/4) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (42422593640361536 * (u - (-3/4))^0 * ((-1/2) - u)^20 + 883614712993508416 * (u - (-3/4))^1 * ((-1/2) - u)^19 + 8573566840403302208 * (u - (-3/4))^2 * ((-1/2) - u)^18 + 51421800492016974528 * (u - (-3/4))^3 * ((-1/2) - u)^17 + 213759742979349584256 * (u - (-3/4))^4 * ((-1/2) - u)^16 + 655547172553440503808 * (u - (-3/4))^5 * ((-1/2) - u)^15 + 1543296017238854639616 * (u - (-3/4))^6 * ((-1/2) - u)^14 + 2868650742683479707648 * (u - (-3/4))^7 * ((-1/2) - u)^13 + 4301791994543608700928 * (u - (-3/4))^8 * ((-1/2) - u)^12 + 5295712909990137430016 * (u - (-3/4))^9 * ((-1/2) - u)^11 + 5427551375004776562688 * (u - (-3/4))^10 * ((-1/2) - u)^10 + 4678227211585634729984 * (u - (-3/4))^11 * ((-1/2) - u)^9 + 3406808955950101757952 * (u - (-3/4))^12 * ((-1/2) - u)^8 + 2090148957023161024512 * (u - (-3/4))^13 * ((-1/2) - u)^7 + 1068005241931173986304 * (u - (-3/4))^14 * ((-1/2) - u)^6 + 445204036027218395136 * (u - (-3/4))^15 * ((-1/2) - u)^5 + 146840915188283080704 * (u - (-3/4))^16 * ((-1/2) - u)^4 + 36679786208346243072 * (u - (-3/4))^17 * ((-1/2) - u)^3 + 6490365758508367872 * (u - (-3/4))^18 * ((-1/2) - u)^2 + 722276859210891264 * (u - (-3/4))^19 * ((-1/2) - u)^1 + 37910106939064320 * (u - (-3/4))^20 * ((-1/2) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (37910106939064320 * (u - (-1/2))^0 * ((-1/4) - u)^20 + 794127418351681536 * (u - (-1/2))^1 * ((-1/4) - u)^19 + 7855526382183383040 * (u - (-1/2))^2 * ((-1/4) - u)^18 + 48676184681971974144 * (u - (-1/2))^3 * ((-1/4) - u)^17 + 211533305625068961792 * (u - (-1/2))^4 * ((-1/4) - u)^16 + 684553058841579749376 * (u - (-1/2))^5 * ((-1/4) - u)^15 + 1710791487041348567040 * (u - (-1/2))^6 * ((-1/4) - u)^14 + 3380969206339865149440 * (u - (-1/2))^7 * ((-1/4) - u)^13 + 5368856588504663654400 * (u - (-1/2))^8 * ((-1/4) - u)^12 + 6924784705398106193920 * (u - (-1/2))^9 * ((-1/4) - u)^11 + 7305222797989140856832 * (u - (-1/2))^10 * ((-1/4) - u)^10 + 6327176357822972035072 * (u - (-1/2))^11 * ((-1/4) - u)^9 + 4502978333066766458880 * (u - (-1/2))^12 * ((-1/4) - u)^8 + 2627117578988374192128 * (u - (-1/2))^13 * ((-1/4) - u)^7 + 1248512236917170356224 * (u - (-1/2))^14 * ((-1/4) - u)^6 + 477594780279146551296 * (u - (-1/2))^15 * ((-1/4) - u)^5 + 144082583136546392448 * (u - (-1/2))^16 * ((-1/4) - u)^4 + 33123081730078658880 * (u - (-1/2))^17 * ((-1/4) - u)^3 + 5466481593165683392 * (u - (-1/2))^18 * ((-1/4) - u)^2 + 577504440455454656 * (u - (-1/2))^19 * ((-1/4) - u)^1 + 29335577908262080 * (u - (-1/2))^20 * ((-1/4) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (29335577908262080 * (u - (-1/4))^0 * ((0) - u)^20 + 595918675875028544 * (u - (-1/4))^1 * ((0) - u)^19 + 5816352066137587264 * (u - (-1/4))^2 * ((0) - u)^18 + 36197688875705128128 * (u - (-1/4))^3 * ((0) - u)^17 + 160664116369062174720 * (u - (-1/4))^4 * ((0) - u)^16 + 538969476297902039040 * (u - (-1/4))^5 * ((0) - u)^15 + 1413598630487387209728 * (u - (-1/4))^6 * ((0) - u)^14 + 2960096104989419962368 * (u - (-1/4))^7 * ((0) - u)^13 + 5014463612753308286976 * (u - (-1/4))^8 * ((0) - u)^12 + 6926971298775784488960 * (u - (-1/4))^9 * ((0) - u)^11 + 7835009031435083317248 * (u - (-1/4))^10 * ((0) - u)^10 + 7262317011451389149184 * (u - (-1/4))^11 * ((0) - u)^9 + 5503830195847921926144 * (u - (-1/4))^12 * ((0) - u)^8 + 3391339347737321668608 * (u - (-1/4))^13 * ((0) - u)^7 + 1682694229619669729280 * (u - (-1/4))^14 * ((0) - u)^6 + 662280053523518324736 * (u - (-1/4))^15 * ((0) - u)^5 + 202078829064895856640 * (u - (-1/4))^16 * ((0) - u)^4 + 46119622020043898880 * (u - (-1/4))^17 * ((0) - u)^3 + 7416806537575792640 * (u - (-1/4))^18 * ((0) - u)^2 + 750646209009418240 * (u - (-1/4))^19 * ((0) - u)^1 + 36028797018963968 * (u - (-1/4))^20 * ((0) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (36028797018963968 * (u - (0))^0 * ((1/4) - u)^20 + 690505671749140480 * (u - (0))^1 * ((1/4) - u)^19 + 6274136329630515200 * (u - (0))^2 * ((1/4) - u)^18 + 36026035183193948160 * (u - (0))^3 * ((1/4) - u)^17 + 147040214048864993280 * (u - (0))^4 * ((1/4) - u)^16 + 454900884440516395008 * (u - (0))^5 * ((1/4) - u)^15 + 1110258115290417070080 * (u - (0))^6 * ((1/4) - u)^14 + 2194565342082851930112 * (u - (0))^7 * ((1/4) - u)^13 + 3573264925109860171776 * (u - (0))^8 * ((1/4) - u)^12 + 4840476483158986981376 * (u - (0))^9 * ((1/4) - u)^11 + 5478063812636330426368 * (u - (0))^10 * ((1/4) - u)^10 + 5175822195834591641600 * (u - (0))^11 * ((1/4) - u)^9 + 4062631508204473810944 * (u - (0))^12 * ((1/4) - u)^8 + 2625808584830753636352 * (u - (0))^13 * ((1/4) - u)^7 + 1379353714422699589632 * (u - (0))^14 * ((1/4) - u)^6 + 578211461666132680704 * (u - (0))^15 * ((1/4) - u)^5 + 188454926744698675200 * (u - (0))^16 * ((1/4) - u)^4 + 45947968327532718912 * (u - (0))^17 * ((1/4) - u)^3 + 7874590801068720576 * (u - (0))^18 * ((1/4) - u)^2 + 845233204883530176 * (u - (0))^19 * ((1/4) - u)^1 + 42722016129665856 * (u - (0))^20 * ((1/4) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (42722016129665856 * (u - (1/4))^0 * ((1/2) - u)^20 + 863647440303104064 * (u - (1/4))^1 * ((1/2) - u)^19 + 8224461274040624448 * (u - (1/4))^2 * ((1/2) - u)^18 + 49022575473159188160 * (u - (1/4))^3 * ((1/2) - u)^17 + 205036459977214457472 * (u - (1/4))^4 * ((1/2) - u)^16 + 639586157684888168448 * (u - (1/4))^5 * ((1/2) - u)^15 + 1544440107992916443136 * (u - (1/4))^6 * ((1/2) - u)^14 + 2958787110831799406592 * (u - (1/4))^7 * ((1/2) - u)^13 + 4574116787891015639040 * (u - (1/4))^8 * ((1/2) - u)^12 + 5775617136787404095488 * (u - (1/4))^9 * ((1/2) - u)^11 + 6007850046082272886784 * (u - (1/4))^10 * ((1/2) - u)^10 + 5178008789212269936640 * (u - (1/4))^11 * ((1/2) - u)^9 + 3708238532453118443520 * (u - (1/4))^12 * ((1/2) - u)^8 + 2204935483480308449280 * (u - (1/4))^13 * ((1/2) - u)^7 + 1082160857868738232320 * (u - (1/4))^14 * ((1/2) - u)^6 + 432627879122454970368 * (u - (1/4))^15 * ((1/2) - u)^5 + 137585737488691888128 * (u - (1/4))^16 * ((1/2) - u)^4 + 33469472521265872896 * (u - (1/4))^17 * ((1/2) - u)^3 + 5835416485022924800 * (u - (1/4))^18 * ((1/2) - u)^2 + 647024462406877184 * (u - (1/4))^19 * ((1/2) - u)^1 + 34147487098863616 * (u - (1/4))^20 * ((1/2) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (34147487098863616 * (u - (1/2))^0 * ((3/4) - u)^20 + 718875021547667456 * (u - (1/2))^1 * ((3/4) - u)^19 + 7200577108697939968 * (u - (1/2))^2 * ((3/4) - u)^18 + 45465870994891603968 * (u - (1/2))^3 * ((3/4) - u)^17 + 202278127925477769216 * (u - (1/2))^4 * ((3/4) - u)^16 + 671976901936816324608 * (u - (1/2))^5 * ((3/4) - u)^15 + 1724947102978912813056 * (u - (1/2))^6 * ((3/4) - u)^14 + 3495755732797012574208 * (u - (1/2))^7 * ((3/4) - u)^13 + 5670286165007680339968 * (u - (1/2))^8 * ((3/4) - u)^12 + 7424566283024741400576 * (u - (1/2))^9 * ((3/4) - u)^11 + 7885521469066637180928 * (u - (1/2))^10 * ((3/4) - u)^10 + 6807080584620238700544 * (u - (1/2))^11 * ((3/4) - u)^9 + 4775303126414173396992 * (u - (1/2))^12 * ((3/4) - u)^8 + 2717253947136693891072 * (u - (1/2))^13 * ((3/4) - u)^7 + 1249656327671232159744 * (u - (1/2))^14 * ((3/4) - u)^6 + 461633765410594215936 * (u - (1/2))^15 * ((3/4) - u)^5 + 135359300134411265664 * (u - (1/2))^16 * ((3/4) - u)^4 + 30723856711220872512 * (u - (1/2))^17 * ((3/4) - u)^3 + 5117376026803005632 * (u - (1/2))^18 * ((3/4) - u)^2 + 557537167765050304 * (u - (1/2))^19 * ((3/4) - u)^1 + 29635000397566400 * (u - (1/2))^20 * ((3/4) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 32768 / 583401555 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 32768 / 583401555 - basis u := by
    have hid : (29635000397566400 * (u - (3/4))^0 * ((1) - u)^20 + 627862848137605696 * (u - (3/4))^1 * ((1) - u)^19 + 6453563953881558080 * (u - (3/4))^2 * ((1) - u)^18 + 42417461128198490304 * (u - (3/4))^3 * ((1) - u)^17 + 197859406661018418432 * (u - (3/4))^4 * ((1) - u)^16 + 688844972082895650816 * (u - (3/4))^5 * ((1) - u)^15 + 1838474602619379056640 * (u - (3/4))^6 * ((1) - u)^14 + 3814601972411140669440 * (u - (3/4))^7 * ((1) - u)^13 + 6187871428756321075200 * (u - (3/4))^8 * ((1) - u)^12 + 7838475278547754680320 * (u - (3/4))^9 * ((1) - u)^11 + 7695050814668765396992 * (u - (3/4))^10 * ((1) - u)^10 + 5774822616592906452992 * (u - (3/4))^11 * ((1) - u)^9 + 3263927888997053890560 * (u - (3/4))^12 * ((1) - u)^8 + 1407287057862988136448 * (u - (3/4))^13 * ((1) - u)^7 + 537604757946214907904 * (u - (3/4))^14 * ((1) - u)^6 + 251721989752897929216 * (u - (3/4))^15 * ((1) - u)^5 + 134363100479622217728 * (u - (3/4))^16 * ((1) - u)^4 + 54549850486525132800 * (u - (3/4))^17 * ((1) - u)^3 + 13091964116766031872 * (u - (3/4))^18 * ((1) - u)^2 + 1378101485975371776 * (u - (3/4))^19 * ((1) - u)^1 + 0 * (u - (3/4))^20 * ((1) - u)^0) / 583401555 = 32768/583401555 - (u^17 - 136*u^15/33 + 2380*u^13/341 - 61880*u^11/9889 + 77350*u^9/24273 - 12376*u^7/13485 + 43316*u^5/310155 - 1768*u^3/186093 + 221*u/1178589) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 32768 / 583401555 := by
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

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -32768 / 583401555 ≤ basis u := by
  have h := basis_le (u := -u) (by rwa [abs_neg])
  rw [basis_odd] at h
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 32768 / 583401555 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/36*y^18 - 17/132*y^16 + 85/341*y^14 - 7735/29667*y^12 + 7735/48546*y^10 - 1547/26970*y^8 + 10829/930465*y^6 - 221/186093*y^4 + 221/4714356*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 18).div_const (36)).add ((((hasDerivAt_id x).pow 16).const_mul (-17)).div_const (132))).add ((((hasDerivAt_id x).pow 14).const_mul (85)).div_const (341))).add ((((hasDerivAt_id x).pow 12).const_mul (-7735)).div_const (29667))).add ((((hasDerivAt_id x).pow 10).const_mul (7735)).div_const (48546))).add ((((hasDerivAt_id x).pow 8).const_mul (-1547)).div_const (26970))).add ((((hasDerivAt_id x).pow 6).const_mul (10829)).div_const (930465))).add ((((hasDerivAt_id x).pow 4).const_mul (-221)).div_const (186093))).add ((((hasDerivAt_id x).pow 2).const_mul (221)).div_const (4714356)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/38*y^19 - 4/33*y^17 + 238/1023*y^15 - 2380/9889*y^13 + 38675/267003*y^11 - 6188/121365*y^9 + 3094/310155*y^7 - 884/930465*y^5 + 221/7071534*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-4)).div_const (33))).add ((((hasDerivAt_id x).pow 15).const_mul (238)).div_const (1023))).add ((((hasDerivAt_id x).pow 13).const_mul (-2380)).div_const (9889))).add ((((hasDerivAt_id x).pow 11).const_mul (38675)).div_const (267003))).add ((((hasDerivAt_id x).pow 9).const_mul (-6188)).div_const (121365))).add ((((hasDerivAt_id x).pow 7).const_mul (3094)).div_const (310155))).add ((((hasDerivAt_id x).pow 5).const_mul (-884)).div_const (930465))).add ((((hasDerivAt_id x).pow 3).const_mul (221)).div_const (7071534)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 - 34/297*y^18 + 595/2728*y^16 - 2210/9889*y^14 + 38675/291276*y^12 - 3094/67425*y^10 + 10829/1240620*y^8 - 442/558279*y^6 + 221/9428712*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-34)).div_const (297))).add ((((hasDerivAt_id x).pow 16).const_mul (595)).div_const (2728))).add ((((hasDerivAt_id x).pow 14).const_mul (-2210)).div_const (9889))).add ((((hasDerivAt_id x).pow 12).const_mul (38675)).div_const (291276))).add ((((hasDerivAt_id x).pow 10).const_mul (-3094)).div_const (67425))).add ((((hasDerivAt_id x).pow 8).const_mul (10829)).div_const (1240620))).add ((((hasDerivAt_id x).pow 6).const_mul (-442)).div_const (558279))).add ((((hasDerivAt_id x).pow 4).const_mul (221)).div_const (9428712)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 - 68/627*y^19 + 70/341*y^17 - 6188/29667*y^15 + 2975/24273*y^13 - 6188/148335*y^11 + 21658/2791395*y^9 - 884/1302651*y^7 + 221/11785890*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-68)).div_const (627))).add ((((hasDerivAt_id x).pow 17).const_mul (70)).div_const (341))).add ((((hasDerivAt_id x).pow 15).const_mul (-6188)).div_const (29667))).add ((((hasDerivAt_id x).pow 13).const_mul (2975)).div_const (24273))).add ((((hasDerivAt_id x).pow 11).const_mul (-6188)).div_const (148335))).add ((((hasDerivAt_id x).pow 9).const_mul (21658)).div_const (2791395))).add ((((hasDerivAt_id x).pow 7).const_mul (-884)).div_const (1302651))).add ((((hasDerivAt_id x).pow 5).const_mul (221)).div_const (11785890)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 - 17/165*y^20 + 595/3069*y^18 - 7735/39556*y^16 + 5525/48546*y^14 - 1547/40455*y^12 + 10829/1550775*y^10 - 221/372186*y^8 + 221/14143068*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-17)).div_const (165))).add ((((hasDerivAt_id x).pow 18).const_mul (595)).div_const (3069))).add ((((hasDerivAt_id x).pow 16).const_mul (-7735)).div_const (39556))).add ((((hasDerivAt_id x).pow 14).const_mul (5525)).div_const (48546))).add ((((hasDerivAt_id x).pow 12).const_mul (-1547)).div_const (40455))).add ((((hasDerivAt_id x).pow 10).const_mul (10829)).div_const (1550775))).add ((((hasDerivAt_id x).pow 8).const_mul (-221)).div_const (372186))).add ((((hasDerivAt_id x).pow 6).const_mul (221)).div_const (14143068)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 - 68/693*y^21 + 1190/6479*y^19 - 1820/9889*y^17 + 7735/72819*y^15 - 476/13485*y^13 + 21658/3411705*y^11 - 884/1674837*y^9 + 221/16500246*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-68)).div_const (693))).add ((((hasDerivAt_id x).pow 19).const_mul (1190)).div_const (6479))).add ((((hasDerivAt_id x).pow 17).const_mul (-1820)).div_const (9889))).add ((((hasDerivAt_id x).pow 15).const_mul (7735)).div_const (72819))).add ((((hasDerivAt_id x).pow 13).const_mul (-476)).div_const (13485))).add ((((hasDerivAt_id x).pow 11).const_mul (21658)).div_const (3411705))).add ((((hasDerivAt_id x).pow 9).const_mul (-884)).div_const (1674837))).add ((((hasDerivAt_id x).pow 7).const_mul (221)).div_const (16500246)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 34/363*y^22 + 119/682*y^20 - 15470/89001*y^18 + 38675/388368*y^16 - 442/13485*y^14 + 10829/1860930*y^12 - 442/930465*y^10 + 221/18857424*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-34)).div_const (363))).add ((((hasDerivAt_id x).pow 20).const_mul (119)).div_const (682))).add ((((hasDerivAt_id x).pow 18).const_mul (-15470)).div_const (89001))).add ((((hasDerivAt_id x).pow 16).const_mul (38675)).div_const (388368))).add ((((hasDerivAt_id x).pow 14).const_mul (-442)).div_const (13485))).add ((((hasDerivAt_id x).pow 12).const_mul (10829)).div_const (1860930))).add ((((hasDerivAt_id x).pow 10).const_mul (-442)).div_const (930465))).add ((((hasDerivAt_id x).pow 8).const_mul (221)).div_const (18857424)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 68/759*y^23 + 170/1023*y^21 - 30940/187891*y^19 + 2275/24273*y^17 - 6188/202275*y^15 + 1666/310155*y^13 - 884/2047023*y^11 + 221/21214602*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-68)).div_const (759))).add ((((hasDerivAt_id x).pow 21).const_mul (170)).div_const (1023))).add ((((hasDerivAt_id x).pow 19).const_mul (-30940)).div_const (187891))).add ((((hasDerivAt_id x).pow 17).const_mul (2275)).div_const (24273))).add ((((hasDerivAt_id x).pow 15).const_mul (-6188)).div_const (202275))).add ((((hasDerivAt_id x).pow 13).const_mul (1666)).div_const (310155))).add ((((hasDerivAt_id x).pow 11).const_mul (-884)).div_const (2047023))).add ((((hasDerivAt_id x).pow 9).const_mul (221)).div_const (21214602)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 17/198*y^24 + 595/3751*y^22 - 1547/9889*y^20 + 38675/436914*y^18 - 1547/53940*y^16 + 1547/310155*y^14 - 221/558279*y^12 + 221/23571780*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-17)).div_const (198))).add ((((hasDerivAt_id x).pow 22).const_mul (595)).div_const (3751))).add ((((hasDerivAt_id x).pow 20).const_mul (-1547)).div_const (9889))).add ((((hasDerivAt_id x).pow 18).const_mul (38675)).div_const (436914))).add ((((hasDerivAt_id x).pow 16).const_mul (-1547)).div_const (53940))).add ((((hasDerivAt_id x).pow 14).const_mul (1547)).div_const (310155))).add ((((hasDerivAt_id x).pow 12).const_mul (-221)).div_const (558279))).add ((((hasDerivAt_id x).pow 10).const_mul (221)).div_const (23571780)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 68/825*y^25 + 1190/7843*y^23 - 4420/29667*y^21 + 38675/461187*y^19 - 364/13485*y^17 + 21658/4652325*y^15 - 68/186093*y^13 + 221/25928958*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-68)).div_const (825))).add ((((hasDerivAt_id x).pow 23).const_mul (1190)).div_const (7843))).add ((((hasDerivAt_id x).pow 21).const_mul (-4420)).div_const (29667))).add ((((hasDerivAt_id x).pow 19).const_mul (38675)).div_const (461187))).add ((((hasDerivAt_id x).pow 17).const_mul (-364)).div_const (13485))).add ((((hasDerivAt_id x).pow 15).const_mul (21658)).div_const (4652325))).add ((((hasDerivAt_id x).pow 13).const_mul (-68)).div_const (186093))).add ((((hasDerivAt_id x).pow 11).const_mul (221)).div_const (25928958)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 34/429*y^26 + 595/4092*y^24 - 15470/108779*y^22 + 7735/97092*y^20 - 3094/121365*y^18 + 10829/2481240*y^16 - 442/1302651*y^14 + 221/28286136*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-34)).div_const (429))).add ((((hasDerivAt_id x).pow 24).const_mul (595)).div_const (4092))).add ((((hasDerivAt_id x).pow 22).const_mul (-15470)).div_const (108779))).add ((((hasDerivAt_id x).pow 20).const_mul (7735)).div_const (97092))).add ((((hasDerivAt_id x).pow 18).const_mul (-3094)).div_const (121365))).add ((((hasDerivAt_id x).pow 16).const_mul (10829)).div_const (2481240))).add ((((hasDerivAt_id x).pow 14).const_mul (-442)).div_const (1302651))).add ((((hasDerivAt_id x).pow 12).const_mul (221)).div_const (28286136)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 68/891*y^27 + 238/1705*y^25 - 30940/227447*y^23 + 5525/72819*y^21 - 6188/256215*y^19 + 1274/310155*y^17 - 884/2791395*y^15 + 17/2357178*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-68)).div_const (891))).add ((((hasDerivAt_id x).pow 25).const_mul (238)).div_const (1705))).add ((((hasDerivAt_id x).pow 23).const_mul (-30940)).div_const (227447))).add ((((hasDerivAt_id x).pow 21).const_mul (5525)).div_const (72819))).add ((((hasDerivAt_id x).pow 19).const_mul (-6188)).div_const (256215))).add ((((hasDerivAt_id x).pow 17).const_mul (1274)).div_const (310155))).add ((((hasDerivAt_id x).pow 15).const_mul (-884)).div_const (2791395))).add ((((hasDerivAt_id x).pow 13).const_mul (17)).div_const (2357178)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 17/231*y^28 + 595/4433*y^26 - 7735/59334*y^24 + 38675/534006*y^22 - 1547/67425*y^20 + 10829/2791395*y^18 - 221/744372*y^16 + 221/33000492*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-17)).div_const (231))).add ((((hasDerivAt_id x).pow 26).const_mul (595)).div_const (4433))).add ((((hasDerivAt_id x).pow 24).const_mul (-7735)).div_const (59334))).add ((((hasDerivAt_id x).pow 22).const_mul (38675)).div_const (534006))).add ((((hasDerivAt_id x).pow 20).const_mul (-1547)).div_const (67425))).add ((((hasDerivAt_id x).pow 18).const_mul (10829)).div_const (2791395))).add ((((hasDerivAt_id x).pow 16).const_mul (-221)).div_const (744372))).add ((((hasDerivAt_id x).pow 14).const_mul (221)).div_const (33000492)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 68/957*y^29 + 1190/9207*y^27 - 6188/49445*y^25 + 38675/558279*y^23 - 884/40455*y^21 + 21658/5892945*y^19 - 52/186093*y^17 + 221/35357670*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-68)).div_const (957))).add ((((hasDerivAt_id x).pow 27).const_mul (1190)).div_const (9207))).add ((((hasDerivAt_id x).pow 25).const_mul (-6188)).div_const (49445))).add ((((hasDerivAt_id x).pow 23).const_mul (38675)).div_const (558279))).add ((((hasDerivAt_id x).pow 21).const_mul (-884)).div_const (40455))).add ((((hasDerivAt_id x).pow 19).const_mul (21658)).div_const (5892945))).add ((((hasDerivAt_id x).pow 17).const_mul (-52)).div_const (186093))).add ((((hasDerivAt_id x).pow 15).const_mul (221)).div_const (35357670)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 34/495*y^30 + 85/682*y^28 - 1190/9889*y^26 + 38675/582552*y^24 - 3094/148335*y^22 + 10829/3101550*y^20 - 442/1674837*y^18 + 221/37714848*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-34)).div_const (495))).add ((((hasDerivAt_id x).pow 28).const_mul (85)).div_const (682))).add ((((hasDerivAt_id x).pow 26).const_mul (-1190)).div_const (9889))).add ((((hasDerivAt_id x).pow 24).const_mul (38675)).div_const (582552))).add ((((hasDerivAt_id x).pow 22).const_mul (-3094)).div_const (148335))).add ((((hasDerivAt_id x).pow 20).const_mul (10829)).div_const (3101550))).add ((((hasDerivAt_id x).pow 18).const_mul (-442)).div_const (1674837))).add ((((hasDerivAt_id x).pow 16).const_mul (221)).div_const (37714848)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 68/1023*y^31 + 1190/9889*y^29 - 30940/267003*y^27 + 1547/24273*y^25 - 6188/310155*y^23 + 3094/930465*y^21 - 884/3535767*y^19 + 13/2357178*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-68)).div_const (1023))).add ((((hasDerivAt_id x).pow 29).const_mul (1190)).div_const (9889))).add ((((hasDerivAt_id x).pow 27).const_mul (-30940)).div_const (267003))).add ((((hasDerivAt_id x).pow 25).const_mul (1547)).div_const (24273))).add ((((hasDerivAt_id x).pow 23).const_mul (-6188)).div_const (310155))).add ((((hasDerivAt_id x).pow 21).const_mul (3094)).div_const (930465))).add ((((hasDerivAt_id x).pow 19).const_mul (-884)).div_const (3535767))).add ((((hasDerivAt_id x).pow 17).const_mul (13)).div_const (2357178)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 17/264*y^32 + 119/1023*y^30 - 1105/9889*y^28 + 2975/48546*y^26 - 1547/80910*y^24 + 10829/3411705*y^22 - 221/930465*y^20 + 221/42429204*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-17)).div_const (264))).add ((((hasDerivAt_id x).pow 30).const_mul (119)).div_const (1023))).add ((((hasDerivAt_id x).pow 28).const_mul (-1105)).div_const (9889))).add ((((hasDerivAt_id x).pow 26).const_mul (2975)).div_const (48546))).add ((((hasDerivAt_id x).pow 24).const_mul (-1547)).div_const (80910))).add ((((hasDerivAt_id x).pow 22).const_mul (10829)).div_const (3411705))).add ((((hasDerivAt_id x).pow 20).const_mul (-221)).div_const (930465))).add ((((hasDerivAt_id x).pow 18).const_mul (221)).div_const (42429204)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 17 * (basis u / 2) = 1073741824/11912508103174630875 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 68/1089*y^33 + 1190/10571*y^31 - 30940/286781*y^29 + 38675/655371*y^27 - 6188/337125*y^25 + 21658/7133565*y^23 - 884/3907953*y^21 + 221/44786382*y^19)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-68)).div_const (1089))).add ((((hasDerivAt_id x).pow 31).const_mul (1190)).div_const (10571))).add ((((hasDerivAt_id x).pow 29).const_mul (-30940)).div_const (286781))).add ((((hasDerivAt_id x).pow 27).const_mul (38675)).div_const (655371))).add ((((hasDerivAt_id x).pow 25).const_mul (-6188)).div_const (337125))).add ((((hasDerivAt_id x).pow 23).const_mul (21658)).div_const (7133565))).add ((((hasDerivAt_id x).pow 21).const_mul (-884)).div_const (3907953))).add ((((hasDerivAt_id x).pow 19).const_mul (221)).div_const (44786382)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 2/33*y^34 + 595/5456*y^32 - 3094/29667*y^30 + 5525/97092*y^28 - 238/13485*y^26 + 10829/3721860*y^24 - 442/2047023*y^22 + 221/47143560*y^20)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-2)).div_const (33))).add ((((hasDerivAt_id x).pow 32).const_mul (595)).div_const (5456))).add ((((hasDerivAt_id x).pow 30).const_mul (-3094)).div_const (29667))).add ((((hasDerivAt_id x).pow 28).const_mul (5525)).div_const (97092))).add ((((hasDerivAt_id x).pow 26).const_mul (-238)).div_const (13485))).add ((((hasDerivAt_id x).pow 24).const_mul (10829)).div_const (3721860))).add ((((hasDerivAt_id x).pow 22).const_mul (-442)).div_const (2047023))).add ((((hasDerivAt_id x).pow 20).const_mul (221)).div_const (47143560)))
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 17 * (basis u / 2) = 1073741824/11912508103174630875 := by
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 18 * (basis u / 2) = -2147483648*k/3970836034391543625 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 18 * (basis u / 2))
      = fun u : ℝ => (1/387420489*k^18) * (u ^ 0 * (basis u / 2)) + (-2/14348907*k^17) * (u ^ 1 * (basis u / 2)) + (17/4782969*k^16) * (u ^ 2 * (basis u / 2)) + (-272/4782969*k^15) * (u ^ 3 * (basis u / 2)) + (340/531441*k^14) * (u ^ 4 * (basis u / 2)) + (-952/177147*k^13) * (u ^ 5 * (basis u / 2)) + (6188/177147*k^12) * (u ^ 6 * (basis u / 2)) + (-3536/19683*k^11) * (u ^ 7 * (basis u / 2)) + (4862/6561*k^10) * (u ^ 8 * (basis u / 2)) + (-48620/19683*k^9) * (u ^ 9 * (basis u / 2)) + (4862/729*k^8) * (u ^ 10 * (basis u / 2)) + (-3536/243*k^7) * (u ^ 11 * (basis u / 2)) + (6188/243*k^6) * (u ^ 12 * (basis u / 2)) + (-952/27*k^5) * (u ^ 13 * (basis u / 2)) + (340/9*k^4) * (u ^ 14 * (basis u / 2)) + (-272/9*k^3) * (u ^ 15 * (basis u / 2)) + (17*k^2) * (u ^ 16 * (basis u / 2)) + (-6*k) * (u ^ 17 * (basis u / 2)) + (1) * (u ^ 18 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18]
  ring


end

end HeptadecicLegendreCap

#print axioms HeptadecicLegendreCap.integral_basis_half
#print axioms HeptadecicLegendreCap.integral_F
#print axioms HeptadecicLegendreCap.R_neg_of_pos_sq_interval1
#print axioms HeptadecicLegendreCap.R_pos_of_pos_sq_interval8
#print axioms HeptadecicLegendreCap.basis_abs_le
#print axioms HeptadecicLegendreCap.moment16
#print axioms HeptadecicLegendreCap.moment17
#print axioms HeptadecicLegendreCap.moment18
