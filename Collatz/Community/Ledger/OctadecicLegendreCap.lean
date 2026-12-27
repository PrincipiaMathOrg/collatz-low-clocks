import Mathlib

/-!
Octadecic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace OctadecicLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615

def F (t : ℝ) : ℝ :=
  1/38*t^19 - 9/70*t^17 + 102/385*t^15 - 102/341*t^13 + 1989/9889*t^11 - 221/2697*t^9 + 442/22475*t^7 - 1326/516925*t^5 + 221/1447390*t^3 - 221/82501230*t

def R (t : ℝ) : ℝ :=
  1/760*t^20 - 1/140*t^18 + 51/3080*t^16 - 51/2387*t^14 + 663/39556*t^12 - 221/26970*t^10 + 221/89900*t^8 - 221/516925*t^6 + 221/5789560*t^4 - 221/165002460*t^2 + 13/1650024600

def D (y : ℝ) : ℝ := 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143

theorem integral_eq_of_deriv {P Q : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x, HasDerivAt Q (P x) x) (hc : Continuous P) :
    ∫ x in a..b, P x = Q b - Q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)

theorem F_one : F 1 = 0 := by unfold F; norm_num
theorem F_neg_one : F (-1) = 0 := by unfold F; norm_num
theorem R_one : R 1 = 0 := by unfold R; norm_num
theorem R_neg_one : R (-1) = 0 := by unfold R; norm_num
theorem R_zero : R 0 = 13 / 1650024600 := by unfold R; norm_num
theorem R_even (t : ℝ) : R (-t) = R t := by unfold R; ring
theorem F_odd (t : ℝ) : F (-t) = -F t := by unfold F; ring
theorem basis_one : basis 1 = 65536 / 2268783825 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = 65536 / 2268783825 := by unfold basis; norm_num
theorem basis_even (u : ℝ) : basis (-u) = basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := ((((((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-9)).div_const (70))).add ((((hasDerivAt_id x).pow 15).const_mul (102)).div_const (385))).add ((((hasDerivAt_id x).pow 13).const_mul (-102)).div_const (341))).add ((((hasDerivAt_id x).pow 11).const_mul (1989)).div_const (9889))).add ((((hasDerivAt_id x).pow 9).const_mul (-221)).div_const (2697))).add ((((hasDerivAt_id x).pow 7).const_mul (442)).div_const (22475))).add ((((hasDerivAt_id x).pow 5).const_mul (-1326)).div_const (516925))).add ((((hasDerivAt_id x).pow 3).const_mul (221)).div_const (1447390))).add ((((hasDerivAt_id x).pow 1).const_mul (-221)).div_const (82501230)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := (((((((((((((hasDerivAt_id x).pow 20).div_const (760)).add ((((hasDerivAt_id x).pow 18).const_mul (-1)).div_const (140))).add ((((hasDerivAt_id x).pow 16).const_mul (51)).div_const (3080))).add ((((hasDerivAt_id x).pow 14).const_mul (-51)).div_const (2387))).add ((((hasDerivAt_id x).pow 12).const_mul (663)).div_const (39556))).add ((((hasDerivAt_id x).pow 10).const_mul (-221)).div_const (26970))).add ((((hasDerivAt_id x).pow 8).const_mul (221)).div_const (89900))).add ((((hasDerivAt_id x).pow 6).const_mul (-221)).div_const (516925))).add ((((hasDerivAt_id x).pow 4).const_mul (221)).div_const (5789560))).add ((((hasDerivAt_id x).pow 2).const_mul (-221)).div_const (165002460))).add (hasDerivAt_const x (13/1650024600)))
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
      (23881935 * (t^2)^8 - 81880920 * (t^2)^7 + 112896420 * (t^2)^6
        - 80120040 * (t^2)^5 + 31081050 * (t^2)^4 - 6446440 * (t^2)^3
        + 644644 * (t^2)^2 - 24024 * (t^2) + 143) / 18150270600 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 18150270600 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.007272, 0.064195, 0.171540, 0.317044, 0.484086, 0.653591, 0.806215, 0.924627. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    0 < D (72/10000 : ℝ) ∧ D (73/10000 : ℝ) < 0 ∧
    D (641/10000 : ℝ) < 0 ∧ 0 < D (642/10000 : ℝ) ∧
    0 < D (1715/10000 : ℝ) ∧ D (1716/10000 : ℝ) < 0 ∧
    D (3170/10000 : ℝ) < 0 ∧ 0 < D (3171/10000 : ℝ) ∧
    0 < D (4840/10000 : ℝ) ∧ D (4841/10000 : ℝ) < 0 ∧
    D (6535/10000 : ℝ) < 0 ∧ 0 < D (6536/10000 : ℝ) ∧
    0 < D (8062/10000 : ℝ) ∧ D (8063/10000 : ℝ) < 0 ∧
    D (9246/10000 : ℝ) < 0 ∧ 0 < D (9247/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_pos_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (9/1250 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (9/1250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by
    have ha := ha'
    have hb := hb'
    have hid : (852346420288085937500000000 * (y - (0))^0 * ((9/1250) - y)^8 + 5787773132324218750000000000 * (y - (0))^1 * ((9/1250) - y)^7 + 16847901016235351562500000000 * (y - (0))^2 * ((9/1250) - y)^6 + 27261228256958007812500000000 * (y - (0))^3 * ((9/1250) - y)^5 + 26495934110764282226562500000 * (y - (0))^4 * ((9/1250) - y)^4 + 15488804862718765703125000000 * (y - (0))^5 * ((9/1250) - y)^3 + 5062113354109137095656250000 * (y - (0))^6 * ((9/1250) - y)^2 + 727172811286790173123150000 * (y - (0))^7 * ((9/1250) - y)^1 + 6684161891953655522285135 * (y - (0))^8 * ((9/1250) - y)^0) / 43046721 = 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval2 {y : ℝ} (ha : (73/10000 : ℝ) < y) (hb : y < (641/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (73/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (641/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143)) := by
    have ha := ha'
    have hb := hb'
    have hid : (44327522559838089929752823073265 * (y - (73/10000))^0 * ((641/10000) - y)^8 + 88937340849601646715100384200500040 * (y - (73/10000))^1 * ((641/10000) - y)^7 + 455782514588209898295968607623444380 * (y - (73/10000))^2 * ((641/10000) - y)^6 + 971759822082940975851422410937836920 * (y - (73/10000))^3 * ((641/10000) - y)^5 + 1102365399779478816649969445917504550 * (y - (73/10000))^4 * ((641/10000) - y)^4 + 701638898881280821294812821814053880 * (y - (73/10000))^5 * ((641/10000) - y)^3 + 237662603762816483504652938784189980 * (y - (73/10000))^6 * ((641/10000) - y)^2 + 33574673166988031073141828377506760 * (y - (73/10000))^7 * ((641/10000) - y)^1 + 55630592140893789574287449842865 * (y - (73/10000))^8 * ((641/10000) - y)^0) / 10833946476472881381376 = -(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval3 {y : ℝ} (ha : (321/5000 : ℝ) < y) (hb : y < (343/2000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (321/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (343/2000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by
    have ha := ha'
    have hb := hb'
    have hid : (2683085791411753275453836168960 * (y - (321/5000))^0 * ((343/2000) - y)^8 + 62577818921538746685495293081113600 * (y - (321/5000))^1 * ((343/2000) - y)^7 + 422568967883701960728796504443552000 * (y - (321/5000))^2 * ((343/2000) - y)^6 + 1071103987037160344229564603066080000 * (y - (321/5000))^3 * ((343/2000) - y)^5 + 1360949972463213972724747866314500000 * (y - (321/5000))^4 * ((343/2000) - y)^4 + 932386008514257642862953922507000000 * (y - (321/5000))^5 * ((343/2000) - y)^3 + 330057138776688848154091081226250000 * (y - (321/5000))^6 * ((343/2000) - y)^2 + 47486754046322642389666666181250000 * (y - (321/5000))^7 * ((343/2000) - y)^1 + 17769383190302403646432005859375 * (y - (321/5000))^8 * ((343/2000) - y)^0) / 1757105247423192336670081 = 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval4 {y : ℝ} (ha : (429/2500 : ℝ) < y) (hb : y < (317/1000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (429/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (317/1000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143)) := by
    have ha := ha'
    have hb := hb'
    have hid : (102952194685530898435535991040 * (y - (429/2500))^0 * ((317/1000) - y)^8 + 251449315849717951147457650918400 * (y - (429/2500))^1 * ((317/1000) - y)^7 + 1769513866869774648534988204128000 * (y - (429/2500))^2 * ((317/1000) - y)^6 + 4840007107842899956504527706720000 * (y - (429/2500))^3 * ((317/1000) - y)^5 + 6595293374850609216398956845500000 * (y - (429/2500))^4 * ((317/1000) - y)^4 + 4773341901954896905909216943000000 * (y - (429/2500))^5 * ((317/1000) - y)^3 + 1756831215091531381675455423750000 * (y - (429/2500))^6 * ((317/1000) - y)^2 + 258884751200599815405227006250000 * (y - (429/2500))^7 * ((317/1000) - y)^1 + 78101753427190544617056640625 * (y - (429/2500))^8 * ((317/1000) - y)^0) / 78032457926322172553281 = -(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval5 {y : ℝ} (ha : (3171/10000 : ℝ) < y) (hb : y < (121/250 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (3171/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (121/250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by
    have ha := ha'
    have hb := hb'
    have hid : (25483162704936060870990193135535 * (y - (3171/10000))^0 * ((121/250) - y)^8 + 76115984911419073125553947475211200 * (y - (3171/10000))^1 * ((121/250) - y)^7 + 549801193193274076973363120907168000 * (y - (3171/10000))^2 * ((121/250) - y)^6 + 1571895278864788720017047968381440000 * (y - (3171/10000))^3 * ((121/250) - y)^5 + 2263549039186068451041626489472000000 * (y - (3171/10000))^4 * ((121/250) - y)^4 + 1725872049375263956437242875904000000 * (y - (3171/10000))^5 * ((121/250) - y)^3 + 662486444025567545092140974080000000 * (y - (3171/10000))^6 * ((121/250) - y)^2 + 100592869666396936414212915200000000 * (y - (3171/10000))^7 * ((121/250) - y)^1 + 51895179838522206027776000000000 * (y - (3171/10000))^8 * ((121/250) - y)^0) / 60207513737259789877647841 = 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval6 {y : ℝ} (ha : (4841/10000 : ℝ) < y) (hb : y < (1307/2000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (4841/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1307/2000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143)) := by
    have ha := ha'
    have hb := hb'
    have hid : (8141818815119671719818736346865 * (y - (4841/10000))^0 * ((1307/2000) - y)^8 + 101792162074271897858437293402174200 * (y - (4841/10000))^1 * ((1307/2000) - y)^7 + 753482952870544606226819394029409500 * (y - (4841/10000))^2 * ((1307/2000) - y)^6 + 2237716492226396442428877504107565000 * (y - (4841/10000))^3 * ((1307/2000) - y)^5 + 3390936502223401356520923085082843750 * (y - (4841/10000))^4 * ((1307/2000) - y)^4 + 2742008191474821165507895702522125000 * (y - (4841/10000))^5 * ((1307/2000) - y)^3 + 1111314827946291064654945824055937500 * (y - (4841/10000))^6 * ((1307/2000) - y)^2 + 175939467932573414729589378496875000 * (y - (4841/10000))^7 * ((1307/2000) - y)^1 + 94404482584375542816882056640625 * (y - (4841/10000))^8 * ((1307/2000) - y)^0) / 67812108458816168270070016 = -(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval7 {y : ℝ} (ha : (817/1250 : ℝ) < y) (hb : y < (4031/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (817/1250 : ℝ) := by linarith
  have hb' : (0:ℝ) < (4031/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by
    have ha := ha'
    have hb := hb'
    have hid : (35355455664119105634981314560 * (y - (817/1250))^0 * ((4031/5000) - y)^8 + 617218230776888551864399646556160 * (y - (817/1250))^1 * ((4031/5000) - y)^7 + 4691043919603996425760807401963520 * (y - (817/1250))^2 * ((4031/5000) - y)^6 + 14510164296866127944812501243207680 * (y - (817/1250))^3 * ((4031/5000) - y)^5 + 23272702812620290368373280589683200 * (y - (817/1250))^4 * ((4031/5000) - y)^4 + 20257009013139519084164032011563520 * (y - (817/1250))^5 * ((4031/5000) - y)^3 + 8949458413404949463197580377401920 * (y - (817/1250))^6 * ((4031/5000) - y)^2 + 1526260566034726513442343057539040 * (y - (817/1250))^7 * ((4031/5000) - y)^1 + 154858434250813067980431048335 * (y - (817/1250))^8 * ((4031/5000) - y)^0) / 114867271093782611082721 = 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval8 {y : ℝ} (ha : (8063/10000 : ℝ) < y) (hb : y < (4623/5000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (8063/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (4623/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143)) := by
    have ha := ha'
    have hb := hb'
    have hid : (4415963467546034272936325632385 * (y - (8063/10000))^0 * ((4623/5000) - y)^8 + 6221112930547237777545131059977360 * (y - (8063/10000))^1 * ((4623/5000) - y)^7 + 48847473588025340588272442701783920 * (y - (8063/10000))^2 * ((4623/5000) - y)^6 + 159270481763402430924671824048057280 * (y - (8063/10000))^3 * ((4623/5000) - y)^5 + 275736690103756805052872937690927200 * (y - (8063/10000))^4 * ((4623/5000) - y)^4 + 267372482984959579191385239980465920 * (y - (8063/10000))^5 * ((4623/5000) - y)^3 + 137731562698711972337703236768536320 * (y - (8063/10000))^6 * ((4623/5000) - y)^2 + 29464649825298752903870290093859840 * (y - (8063/10000))^7 * ((4623/5000) - y)^1 + 6715538667850838091838841340160 * (y - (8063/10000))^8 * ((4623/5000) - y)^0) / 78285598653791925113809 = -(23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval9 {y : ℝ} (ha : (9247/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (9247/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143) := by
    have ha := ha'
    have hb := hb'
    have hid : (891536904928247442511018586995535 * (y - (9247/10000))^0 * ((1) - y)^8 + 928047034873514760121797832772800000 * (y - (9247/10000))^1 * ((1) - y)^7 + 7830941202687853926418937264000000000 * (y - (9247/10000))^2 * ((1) - y)^6 + 28297856437951973555952640000000000000 * (y - (9247/10000))^3 * ((1) - y)^5 + 56653301424465866624000000000000000000 * (y - (9247/10000))^4 * ((1) - y)^4 + 67854042322210816000000000000000000000 * (y - (9247/10000))^5 * ((1) - y)^3 + 48623608979456000000000000000000000000 * (y - (9247/10000))^6 * ((1) - y)^2 + 19305594880000000000000000000000000000 * (y - (9247/10000))^7 * ((1) - y)^1 + 3276800000000000000000000000000000000 * (y - (9247/10000))^8 * ((1) - y)^0) / 103361739510713307378561 = 23881935*y^8 - 81880920*y^7 + 112896420*y^6 - 80120040*y^5 + 31081050*y^4 - 6446440*y^3 + 644644*y^2 - 24024*y + 143 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 8), mul_pos (pow_pos ha 1) (pow_pos hb 7), mul_pos (pow_pos ha 2) (pow_pos hb 6), mul_pos (pow_pos ha 3) (pow_pos hb 5), mul_pos (pow_pos ha 4) (pow_pos hb 4), mul_pos (pow_pos ha 5) (pow_pos hb 3), mul_pos (pow_pos ha 6) (pow_pos hb 2), mul_pos (pow_pos ha 7) (pow_pos hb 1), mul_pos (pow_pos ha 8) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_pos_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9/1250 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval1 {t : ℝ}
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (9/1250 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval1 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval2 {t : ℝ}
    (ht : 0 < t) (h1 : (73/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (641/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval2 {t : ℝ}
    (ht : t < 0) (h1 : (73/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (641/10000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval2 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval3 {t : ℝ}
    (ht : 0 < t) (h1 : (321/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (343/2000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval3 {t : ℝ}
    (ht : t < 0) (h1 : (321/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (343/2000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval3 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval4 {t : ℝ}
    (ht : 0 < t) (h1 : (429/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (317/1000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval4 {t : ℝ}
    (ht : t < 0) (h1 : (429/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (317/1000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval4 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval5 {t : ℝ}
    (ht : 0 < t) (h1 : (3171/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (121/250 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval5 {t : ℝ}
    (ht : t < 0) (h1 : (3171/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (121/250 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval5 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval6 {t : ℝ}
    (ht : 0 < t) (h1 : (4841/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1307/2000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval6 {t : ℝ}
    (ht : t < 0) (h1 : (4841/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1307/2000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval6 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval7 {t : ℝ}
    (ht : 0 < t) (h1 : (817/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4031/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval7 {t : ℝ}
    (ht : t < 0) (h1 : (817/1250 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4031/5000 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval7 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_neg_of_pos_sq_interval8 {t : ℝ}
    (ht : 0 < t) (h1 : (8063/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4623/5000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_neg_of_neg_sq_interval8 {t : ℝ}
    (ht : t < 0) (h1 : (8063/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (4623/5000 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval8 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg hsq hD
  linarith


theorem R_pos_of_pos_sq_interval9 {t : ℝ}
    (ht : 0 < t) (h1 : (9247/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval9 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos hsq hD
  linarith


theorem R_pos_of_neg_sq_interval9 {t : ℝ}
    (ht : t < 0) (h1 : (9247/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval9 (y := t ^ 2) h1 h2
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
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (0 * (u - (-1))^0 * ((-3/4) - u)^18 + 3377699720527872 * (u - (-1))^1 * ((-3/4) - u)^17 + 21532835718365184 * (u - (-1))^2 * ((-3/4) - u)^16 + 52635820644892672 * (u - (-1))^3 * ((-3/4) - u)^15 + 70654617200885760 * (u - (-1))^4 * ((-3/4) - u)^14 + 177029068653330432 * (u - (-1))^5 * ((-3/4) - u)^13 + 779457811703660544 * (u - (-1))^6 * ((-3/4) - u)^12 + 2244973358305247232 * (u - (-1))^7 * ((-3/4) - u)^11 + 4153514585531351040 * (u - (-1))^8 * ((-3/4) - u)^10 + 5332710577133322240 * (u - (-1))^9 * ((-3/4) - u)^9 + 4989357321055371264 * (u - (-1))^10 * ((-3/4) - u)^8 + 3497928970513416192 * (u - (-1))^11 * ((-3/4) - u)^7 + 1865762720737656832 * (u - (-1))^12 * ((-3/4) - u)^6 + 762353497383174144 * (u - (-1))^13 * ((-3/4) - u)^5 + 238435235278356480 * (u - (-1))^14 * ((-3/4) - u)^4 + 56355357848666112 * (u - (-1))^15 * ((-3/4) - u)^3 + 9680916636423840 * (u - (-1))^16 * ((-3/4) - u)^2 + 1092691155635784 * (u - (-1))^17 * ((-3/4) - u)^1 + 60997456338511 * (u - (-1))^18 * ((-3/4) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (60997456338511 * (u - (-3/4))^0 * ((-1/2) - u)^18 + 1103217272550612 * (u - (-3/4))^1 * ((-1/2) - u)^17 + 9859860623975916 * (u - (-3/4))^2 * ((-1/2) - u)^16 + 57201380828830080 * (u - (-3/4))^3 * ((-1/2) - u)^15 + 236810060976649920 * (u - (-3/4))^4 * ((-1/2) - u)^14 + 729448707606780672 * (u - (-3/4))^5 * ((-1/2) - u)^13 + 1710289325198621440 * (u - (-3/4))^6 * ((-1/2) - u)^12 + 3098381600770320384 * (u - (-3/4))^7 * ((-1/2) - u)^11 + 4383945438292333056 * (u - (-3/4))^8 * ((-1/2) - u)^10 + 4881065779674839040 * (u - (-3/4))^9 * ((-1/2) - u)^9 + 4295233562519218176 * (u - (-3/4))^10 * ((-1/2) - u)^8 + 2990616403998572544 * (u - (-3/4))^11 * ((-1/2) - u)^7 + 1643104784455680000 * (u - (-3/4))^12 * ((-1/2) - u)^6 + 706913800548974592 * (u - (-3/4))^13 * ((-1/2) - u)^5 + 234571827307806720 * (u - (-3/4))^14 * ((-1/2) - u)^4 + 58377287591526400 * (u - (-3/4))^15 * ((-1/2) - u)^3 + 10338038237822976 * (u - (-3/4))^16 * ((-1/2) - u)^2 + 1169533911171072 * (u - (-3/4))^17 * ((-1/2) - u)^1 + 63817095315456 * (u - (-3/4))^18 * ((-1/2) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (63817095315456 * (u - (-1/2))^0 * ((-1/4) - u)^18 + 1127881520185344 * (u - (-1/2))^1 * ((-1/4) - u)^17 + 9629947591065600 * (u - (-1/2))^2 * ((-1/4) - u)^16 + 52811486561042432 * (u - (-1/2))^3 * ((-1/4) - u)^15 + 207732063591137280 * (u - (-1/2))^4 * ((-1/4) - u)^14 + 618312468891500544 * (u - (-1/2))^5 * ((-1/4) - u)^13 + 1432246483933970432 * (u - (-1/2))^6 * ((-1/4) - u)^12 + 2621068574035771392 * (u - (-1/2))^7 * ((-1/4) - u)^11 + 3819711598509041664 * (u - (-1/2))^8 * ((-1/4) - u)^10 + 4447946475266877440 * (u - (-1/2))^9 * ((-1/4) - u)^9 + 4138350859191943680 * (u - (-1/2))^10 * ((-1/4) - u)^8 + 3065495327506839552 * (u - (-1/2))^11 * ((-1/4) - u)^7 + 1794287806033259264 * (u - (-1/2))^12 * ((-1/4) - u)^6 + 819189600592726272 * (u - (-1/2))^13 * ((-1/4) - u)^5 + 285718468681940160 * (u - (-1/2))^14 * ((-1/4) - u)^4 + 73610086441288832 * (u - (-1/2))^15 * ((-1/4) - u)^3 + 13226006267350764 * (u - (-1/2))^16 * ((-1/4) - u)^2 + 1483623698143452 * (u - (-1/2))^17 * ((-1/4) - u)^1 + 78473579547735 * (u - (-1/2))^18 * ((-1/4) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (78473579547735 * (u - (-1/4))^0 * ((0) - u)^18 + 1341425165575008 * (u - (-1/4))^1 * ((0) - u)^17 + 10808631213687216 * (u - (-1/4))^2 * ((0) - u)^16 + 54806349611511808 * (u - (-1/4))^3 * ((0) - u)^15 + 197052420528368640 * (u - (-1/4))^4 * ((0) - u)^14 + 536381015668850688 * (u - (-1/4))^5 * ((0) - u)^13 + 1150384404583464960 * (u - (-1/4))^6 * ((0) - u)^12 + 1991409762818850816 * (u - (-1/4))^7 * ((0) - u)^11 + 2817733725333356544 * (u - (-1/4))^8 * ((0) - u)^10 + 3271158646796451840 * (u - (-1/4))^9 * ((0) - u)^9 + 3106675632484909056 * (u - (-1/4))^10 * ((0) - u)^8 + 2394243161313509376 * (u - (-1/4))^11 * ((0) - u)^7 + 1478506649541935104 * (u - (-1/4))^12 * ((0) - u)^6 + 718650835105480704 * (u - (-1/4))^13 * ((0) - u)^5 + 268093979256422400 * (u - (-1/4))^14 * ((0) - u)^4 + 73924496062414848 * (u - (-1/4))^15 * ((0) - u)^3 + 14174074976600064 * (u - (-1/4))^16 * ((0) - u)^2 + 1685963642241024 * (u - (-1/4))^17 * ((0) - u)^1 + 93664646791168 * (u - (-1/4))^18 * ((0) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (93664646791168 * (u - (0))^0 * ((1/4) - u)^18 + 1685963642241024 * (u - (0))^1 * ((1/4) - u)^17 + 14174074976600064 * (u - (0))^2 * ((1/4) - u)^16 + 73924496062414848 * (u - (0))^3 * ((1/4) - u)^15 + 268093979256422400 * (u - (0))^4 * ((1/4) - u)^14 + 718650835105480704 * (u - (0))^5 * ((1/4) - u)^13 + 1478506649541935104 * (u - (0))^6 * ((1/4) - u)^12 + 2394243161313509376 * (u - (0))^7 * ((1/4) - u)^11 + 3106675632484909056 * (u - (0))^8 * ((1/4) - u)^10 + 3271158646796451840 * (u - (0))^9 * ((1/4) - u)^9 + 2817733725333356544 * (u - (0))^10 * ((1/4) - u)^8 + 1991409762818850816 * (u - (0))^11 * ((1/4) - u)^7 + 1150384404583464960 * (u - (0))^12 * ((1/4) - u)^6 + 536381015668850688 * (u - (0))^13 * ((1/4) - u)^5 + 197052420528368640 * (u - (0))^14 * ((1/4) - u)^4 + 54806349611511808 * (u - (0))^15 * ((1/4) - u)^3 + 10808631213687216 * (u - (0))^16 * ((1/4) - u)^2 + 1341425165575008 * (u - (0))^17 * ((1/4) - u)^1 + 78473579547735 * (u - (0))^18 * ((1/4) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (78473579547735 * (u - (1/4))^0 * ((1/2) - u)^18 + 1483623698143452 * (u - (1/4))^1 * ((1/2) - u)^17 + 13226006267350764 * (u - (1/4))^2 * ((1/2) - u)^16 + 73610086441288832 * (u - (1/4))^3 * ((1/2) - u)^15 + 285718468681940160 * (u - (1/4))^4 * ((1/2) - u)^14 + 819189600592726272 * (u - (1/4))^5 * ((1/2) - u)^13 + 1794287806033259264 * (u - (1/4))^6 * ((1/2) - u)^12 + 3065495327506839552 * (u - (1/4))^7 * ((1/2) - u)^11 + 4138350859191943680 * (u - (1/4))^8 * ((1/2) - u)^10 + 4447946475266877440 * (u - (1/4))^9 * ((1/2) - u)^9 + 3819711598509041664 * (u - (1/4))^10 * ((1/2) - u)^8 + 2621068574035771392 * (u - (1/4))^11 * ((1/2) - u)^7 + 1432246483933970432 * (u - (1/4))^12 * ((1/2) - u)^6 + 618312468891500544 * (u - (1/4))^13 * ((1/2) - u)^5 + 207732063591137280 * (u - (1/4))^14 * ((1/2) - u)^4 + 52811486561042432 * (u - (1/4))^15 * ((1/2) - u)^3 + 9629947591065600 * (u - (1/4))^16 * ((1/2) - u)^2 + 1127881520185344 * (u - (1/4))^17 * ((1/2) - u)^1 + 63817095315456 * (u - (1/4))^18 * ((1/2) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (63817095315456 * (u - (1/2))^0 * ((3/4) - u)^18 + 1169533911171072 * (u - (1/2))^1 * ((3/4) - u)^17 + 10338038237822976 * (u - (1/2))^2 * ((3/4) - u)^16 + 58377287591526400 * (u - (1/2))^3 * ((3/4) - u)^15 + 234571827307806720 * (u - (1/2))^4 * ((3/4) - u)^14 + 706913800548974592 * (u - (1/2))^5 * ((3/4) - u)^13 + 1643104784455680000 * (u - (1/2))^6 * ((3/4) - u)^12 + 2990616403998572544 * (u - (1/2))^7 * ((3/4) - u)^11 + 4295233562519218176 * (u - (1/2))^8 * ((3/4) - u)^10 + 4881065779674839040 * (u - (1/2))^9 * ((3/4) - u)^9 + 4383945438292333056 * (u - (1/2))^10 * ((3/4) - u)^8 + 3098381600770320384 * (u - (1/2))^11 * ((3/4) - u)^7 + 1710289325198621440 * (u - (1/2))^12 * ((3/4) - u)^6 + 729448707606780672 * (u - (1/2))^13 * ((3/4) - u)^5 + 236810060976649920 * (u - (1/2))^14 * ((3/4) - u)^4 + 57201380828830080 * (u - (1/2))^15 * ((3/4) - u)^3 + 9859860623975916 * (u - (1/2))^16 * ((3/4) - u)^2 + 1103217272550612 * (u - (1/2))^17 * ((3/4) - u)^1 + 60997456338511 * (u - (1/2))^18 * ((3/4) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 65536 / 2268783825 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 65536 / 2268783825 - basis u := by
    have hid : (60997456338511 * (u - (3/4))^0 * ((1) - u)^18 + 1092691155635784 * (u - (3/4))^1 * ((1) - u)^17 + 9680916636423840 * (u - (3/4))^2 * ((1) - u)^16 + 56355357848666112 * (u - (3/4))^3 * ((1) - u)^15 + 238435235278356480 * (u - (3/4))^4 * ((1) - u)^14 + 762353497383174144 * (u - (3/4))^5 * ((1) - u)^13 + 1865762720737656832 * (u - (3/4))^6 * ((1) - u)^12 + 3497928970513416192 * (u - (3/4))^7 * ((1) - u)^11 + 4989357321055371264 * (u - (3/4))^8 * ((1) - u)^10 + 5332710577133322240 * (u - (3/4))^9 * ((1) - u)^9 + 4153514585531351040 * (u - (3/4))^10 * ((1) - u)^8 + 2244973358305247232 * (u - (3/4))^11 * ((1) - u)^7 + 779457811703660544 * (u - (3/4))^12 * ((1) - u)^6 + 177029068653330432 * (u - (3/4))^13 * ((1) - u)^5 + 70654617200885760 * (u - (3/4))^14 * ((1) - u)^4 + 52635820644892672 * (u - (3/4))^15 * ((1) - u)^3 + 21532835718365184 * (u - (3/4))^16 * ((1) - u)^2 + 3377699720527872 * (u - (3/4))^17 * ((1) - u)^1 + 0 * (u - (3/4))^18 * ((1) - u)^0) / 39803225 = 65536/2268783825 - (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval1 {u : ℝ} (ha : (-1 : ℝ) ≤ u) (hb : u ≤ (-3/4 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (2305843009213693952 * (u - (-1))^0 * ((-3/4) - u)^22 + 1441151880758558720 * (u - (-1))^1 * ((-3/4) - u)^21 + 21293019038207705088 * (u - (-1))^2 * ((-3/4) - u)^20 + 1230383418197619507200 * (u - (-1))^3 * ((-3/4) - u)^19 + 10681609448699671347200 * (u - (-1))^4 * ((-3/4) - u)^18 + 48100405619429593841664 * (u - (-1))^5 * ((-3/4) - u)^17 + 140766775615548511223808 * (u - (-1))^6 * ((-3/4) - u)^16 + 294602365755062835216384 * (u - (-1))^7 * ((-3/4) - u)^15 + 466089814062996966604800 * (u - (-1))^8 * ((-3/4) - u)^14 + 582094668383602648023040 * (u - (-1))^9 * ((-3/4) - u)^13 + 600942843182659277946880 * (u - (-1))^10 * ((-3/4) - u)^12 + 542274391000682179067904 * (u - (-1))^11 * ((-3/4) - u)^11 + 450975882792836282712064 * (u - (-1))^12 * ((-3/4) - u)^10 + 351662930841964852019200 * (u - (-1))^13 * ((-3/4) - u)^9 + 249040045262029644103680 * (u - (-1))^14 * ((-3/4) - u)^8 + 151820173544246388719616 * (u - (-1))^15 * ((-3/4) - u)^7 + 76017510708636043075584 * (u - (-1))^16 * ((-3/4) - u)^6 + 30165795176146788907008 * (u - (-1))^17 * ((-3/4) - u)^5 + 9186393246698228844800 * (u - (-1))^18 * ((-3/4) - u)^4 + 2064377514636775715840 * (u - (-1))^19 * ((-3/4) - u)^3 + 322267152900167874048 * (u - (-1))^20 * ((-3/4) - u)^2 + 31223697328097696768 * (u - (-1))^21 * ((-3/4) - u)^1 + 1415768126322141440 * (u - (-1))^22 * ((-3/4) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval2 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (5530344243445865 * (u - (-3/4))^0 * ((-1/2) - u)^18 + 99246202049952972 * (u - (-3/4))^1 * ((-1/2) - u)^17 + 816089430408744564 * (u - (-3/4))^2 * ((-1/2) - u)^16 + 4089395884625334912 * (u - (-3/4))^3 * ((-1/2) - u)^15 + 14063856243838390080 * (u - (-3/4))^4 * ((-1/2) - u)^14 + 35595106881034321152 * (u - (-3/4))^5 * ((-1/2) - u)^13 + 69723155428690353408 * (u - (-3/4))^6 * ((-1/2) - u)^12 + 110037357838969067520 * (u - (-3/4))^7 * ((-1/2) - u)^11 + 144252135006293343744 * (u - (-3/4))^8 * ((-1/2) - u)^10 + 159709278324041205760 * (u - (-3/4))^9 * ((-1/2) - u)^9 + 149308711925360891904 * (u - (-3/4))^10 * ((-1/2) - u)^8 + 116179974054958694400 * (u - (-3/4))^11 * ((-1/2) - u)^7 + 73552674251038015488 * (u - (-3/4))^12 * ((-1/2) - u)^6 + 36879596583329267712 * (u - (-3/4))^13 * ((-1/2) - u)^5 + 14191435562962452480 * (u - (-3/4))^14 * ((-1/2) - u)^4 + 4022369199151644672 * (u - (-3/4))^15 * ((-1/2) - u)^3 + 788833306419462144 * (u - (-3/4))^16 * ((-1/2) - u)^2 + 95466153648586752 * (u - (-3/4))^17 * ((-1/2) - u)^1 + 5369624821760000 * (u - (-3/4))^18 * ((-1/2) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval3 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (5369624821760000 * (u - (-1/2))^0 * ((-1/4) - u)^18 + 97840339934773248 * (u - (-1/2))^1 * ((-1/4) - u)^17 + 829194473284632576 * (u - (-1/2))^2 * ((-1/4) - u)^16 + 4339619857889230848 * (u - (-1/2))^3 * ((-1/4) - u)^15 + 15721302094812610560 * (u - (-1/2))^4 * ((-1/4) - u)^14 + 41929872487805288448 * (u - (-1/2))^5 * ((-1/4) - u)^13 + 85571597380775460864 * (u - (-1/2))^6 * ((-1/4) - u)^12 + 137244200362838360064 * (u - (-1/2))^7 * ((-1/4) - u)^11 + 176413463873940953088 * (u - (-1/2))^8 * ((-1/4) - u)^10 + 184397078675295016960 * (u - (-1/2))^9 * ((-1/4) - u)^9 + 158251026015015538176 * (u - (-1/2))^10 * ((-1/4) - u)^8 + 111911875414987474944 * (u - (-1/2))^11 * ((-1/4) - u)^7 + 64935242021115997440 * (u - (-1/2))^12 * ((-1/4) - u)^6 + 30479875980835421952 * (u - (-1/2))^13 * ((-1/4) - u)^5 + 11276077004636846400 * (u - (-1/2))^14 * ((-1/4) - u)^4 + 3154099664715186048 * (u - (-1/2))^15 * ((-1/4) - u)^3 + 624219128736378228 * (u - (-1/2))^16 * ((-1/4) - u)^2 + 77563035791161092 * (u - (-1/2))^17 * ((-1/4) - u)^1 + 4534205220520097 * (u - (-1/2))^18 * ((-1/4) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval4 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (4534205220520097 * (u - (-1/4))^0 * ((0) - u)^18 + 85668352147562400 * (u - (-1/4))^1 * ((0) - u)^17 + 762009506795200464 * (u - (-1/4))^2 * ((0) - u)^16 + 4225912664012476416 * (u - (-1/4))^3 * ((0) - u)^15 + 16330041749390423040 * (u - (-1/4))^4 * ((0) - u)^14 + 46599965321496330240 * (u - (-1/4))^5 * ((0) - u)^13 + 101637735903754272768 * (u - (-1/4))^6 * ((0) - u)^12 + 173134752602202832896 * (u - (-1/4))^7 * ((0) - u)^11 + 233526202644955004928 * (u - (-1/4))^8 * ((0) - u)^10 + 251473984898109276160 * (u - (-1/4))^9 * ((0) - u)^9 + 217056513937316511744 * (u - (-1/4))^10 * ((0) - u)^8 + 150173248888007294976 * (u - (-1/4))^11 * ((0) - u)^7 + 82934767941121474560 * (u - (-1/4))^12 * ((0) - u)^6 + 36210585613608419328 * (u - (-1/4))^13 * ((0) - u)^5 + 12280672901891358720 * (u - (-1/4))^14 * ((0) - u)^4 + 3136178316311003136 * (u - (-1/4))^15 * ((0) - u)^3 + 570179212309168128 * (u - (-1/4))^16 * ((0) - u)^2 + 66029658977599488 * (u - (-1/4))^17 * ((0) - u)^1 + 3668314387644416 * (u - (-1/4))^18 * ((0) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval5 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (3668314387644416 * (u - (0))^0 * ((1/4) - u)^18 + 66029658977599488 * (u - (0))^1 * ((1/4) - u)^17 + 570179212309168128 * (u - (0))^2 * ((1/4) - u)^16 + 3136178316311003136 * (u - (0))^3 * ((1/4) - u)^15 + 12280672901891358720 * (u - (0))^4 * ((1/4) - u)^14 + 36210585613608419328 * (u - (0))^5 * ((1/4) - u)^13 + 82934767941121474560 * (u - (0))^6 * ((1/4) - u)^12 + 150173248888007294976 * (u - (0))^7 * ((1/4) - u)^11 + 217056513937316511744 * (u - (0))^8 * ((1/4) - u)^10 + 251473984898109276160 * (u - (0))^9 * ((1/4) - u)^9 + 233526202644955004928 * (u - (0))^10 * ((1/4) - u)^8 + 173134752602202832896 * (u - (0))^11 * ((1/4) - u)^7 + 101637735903754272768 * (u - (0))^12 * ((1/4) - u)^6 + 46599965321496330240 * (u - (0))^13 * ((1/4) - u)^5 + 16330041749390423040 * (u - (0))^14 * ((1/4) - u)^4 + 4225912664012476416 * (u - (0))^15 * ((1/4) - u)^3 + 762009506795200464 * (u - (0))^16 * ((1/4) - u)^2 + 85668352147562400 * (u - (0))^17 * ((1/4) - u)^1 + 4534205220520097 * (u - (0))^18 * ((1/4) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval6 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (4534205220520097 * (u - (1/4))^0 * ((1/2) - u)^18 + 77563035791161092 * (u - (1/4))^1 * ((1/2) - u)^17 + 624219128736378228 * (u - (1/4))^2 * ((1/2) - u)^16 + 3154099664715186048 * (u - (1/4))^3 * ((1/2) - u)^15 + 11276077004636846400 * (u - (1/4))^4 * ((1/2) - u)^14 + 30479875980835421952 * (u - (1/4))^5 * ((1/2) - u)^13 + 64935242021115997440 * (u - (1/4))^6 * ((1/2) - u)^12 + 111911875414987474944 * (u - (1/4))^7 * ((1/2) - u)^11 + 158251026015015538176 * (u - (1/4))^8 * ((1/2) - u)^10 + 184397078675295016960 * (u - (1/4))^9 * ((1/2) - u)^9 + 176413463873940953088 * (u - (1/4))^10 * ((1/2) - u)^8 + 137244200362838360064 * (u - (1/4))^11 * ((1/2) - u)^7 + 85571597380775460864 * (u - (1/4))^12 * ((1/2) - u)^6 + 41929872487805288448 * (u - (1/4))^13 * ((1/2) - u)^5 + 15721302094812610560 * (u - (1/4))^14 * ((1/2) - u)^4 + 4339619857889230848 * (u - (1/4))^15 * ((1/2) - u)^3 + 829194473284632576 * (u - (1/4))^16 * ((1/2) - u)^2 + 97840339934773248 * (u - (1/4))^17 * ((1/2) - u)^1 + 5369624821760000 * (u - (1/4))^18 * ((1/2) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval7 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (5369624821760000 * (u - (1/2))^0 * ((3/4) - u)^18 + 95466153648586752 * (u - (1/2))^1 * ((3/4) - u)^17 + 788833306419462144 * (u - (1/2))^2 * ((3/4) - u)^16 + 4022369199151644672 * (u - (1/2))^3 * ((3/4) - u)^15 + 14191435562962452480 * (u - (1/2))^4 * ((3/4) - u)^14 + 36879596583329267712 * (u - (1/2))^5 * ((3/4) - u)^13 + 73552674251038015488 * (u - (1/2))^6 * ((3/4) - u)^12 + 116179974054958694400 * (u - (1/2))^7 * ((3/4) - u)^11 + 149308711925360891904 * (u - (1/2))^8 * ((3/4) - u)^10 + 159709278324041205760 * (u - (1/2))^9 * ((3/4) - u)^9 + 144252135006293343744 * (u - (1/2))^10 * ((3/4) - u)^8 + 110037357838969067520 * (u - (1/2))^11 * ((3/4) - u)^7 + 69723155428690353408 * (u - (1/2))^12 * ((3/4) - u)^6 + 35595106881034321152 * (u - (1/2))^13 * ((3/4) - u)^5 + 14063856243838390080 * (u - (1/2))^14 * ((3/4) - u)^4 + 4089395884625334912 * (u - (1/2))^15 * ((3/4) - u)^3 + 816089430408744564 * (u - (1/2))^16 * ((3/4) - u)^2 + 99246202049952972 * (u - (1/2))^17 * ((3/4) - u)^1 + 5530344243445865 * (u - (1/2))^18 * ((3/4) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_ge_interval8 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    -65536 / 2268783825 ≤ basis u := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ basis u + 65536 / 2268783825 := by
    have hid : (1415768126322141440 * (u - (3/4))^0 * ((1) - u)^22 + 31223697328097696768 * (u - (3/4))^1 * ((1) - u)^21 + 322267152900167874048 * (u - (3/4))^2 * ((1) - u)^20 + 2064377514636775715840 * (u - (3/4))^3 * ((1) - u)^19 + 9186393246698228844800 * (u - (3/4))^4 * ((1) - u)^18 + 30165795176146788907008 * (u - (3/4))^5 * ((1) - u)^17 + 76017510708636043075584 * (u - (3/4))^6 * ((1) - u)^16 + 151820173544246388719616 * (u - (3/4))^7 * ((1) - u)^15 + 249040045262029644103680 * (u - (3/4))^8 * ((1) - u)^14 + 351662930841964852019200 * (u - (3/4))^9 * ((1) - u)^13 + 450975882792836282712064 * (u - (3/4))^10 * ((1) - u)^12 + 542274391000682179067904 * (u - (3/4))^11 * ((1) - u)^11 + 600942843182659277946880 * (u - (3/4))^12 * ((1) - u)^10 + 582094668383602648023040 * (u - (3/4))^13 * ((1) - u)^9 + 466089814062996966604800 * (u - (3/4))^14 * ((1) - u)^8 + 294602365755062835216384 * (u - (3/4))^15 * ((1) - u)^7 + 140766775615548511223808 * (u - (3/4))^16 * ((1) - u)^6 + 48100405619429593841664 * (u - (3/4))^17 * ((1) - u)^5 + 10681609448699671347200 * (u - (3/4))^18 * ((1) - u)^4 + 1230383418197619507200 * (u - (3/4))^19 * ((1) - u)^3 + 21293019038207705088 * (u - (3/4))^20 * ((1) - u)^2 + 1441151880758558720 * (u - (3/4))^21 * ((1) - u)^1 + 2305843009213693952 * (u - (3/4))^22 * ((1) - u)^0) / 2268783825 = (u^18 - 153*u^16/35 + 612*u^14/77 - 2652*u^12/341 + 3978*u^10/899 - 1326*u^8/899 + 6188*u^6/22475 - 2652*u^4/103385 + 663*u^2/723695 - 221/41250615) + 65536/2268783825 := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 65536 / 2268783825 := by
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

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -65536 / 2268783825 ≤ basis u := by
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

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 65536 / 2268783825 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/38*y^19 - 9/70*y^17 + 102/385*y^15 - 102/341*y^13 + 1989/9889*y^11 - 221/2697*y^9 + 442/22475*y^7 - 1326/516925*y^5 + 221/1447390*y^3 - 221/82501230*y)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 19).div_const (38)).add ((((hasDerivAt_id x).pow 17).const_mul (-9)).div_const (70))).add ((((hasDerivAt_id x).pow 15).const_mul (102)).div_const (385))).add ((((hasDerivAt_id x).pow 13).const_mul (-102)).div_const (341))).add ((((hasDerivAt_id x).pow 11).const_mul (1989)).div_const (9889))).add ((((hasDerivAt_id x).pow 9).const_mul (-221)).div_const (2697))).add ((((hasDerivAt_id x).pow 7).const_mul (442)).div_const (22475))).add ((((hasDerivAt_id x).pow 5).const_mul (-1326)).div_const (516925))).add ((((hasDerivAt_id x).pow 3).const_mul (221)).div_const (1447390))).add ((((hasDerivAt_id x).pow 1).const_mul (-221)).div_const (82501230)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/40*y^20 - 17/140*y^18 + 153/616*y^16 - 663/2387*y^14 + 663/3596*y^12 - 663/8990*y^10 + 1547/89900*y^8 - 221/103385*y^6 + 663/5789560*y^4 - 221/165002460*y^2)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 20).div_const (40)).add ((((hasDerivAt_id x).pow 18).const_mul (-17)).div_const (140))).add ((((hasDerivAt_id x).pow 16).const_mul (153)).div_const (616))).add ((((hasDerivAt_id x).pow 14).const_mul (-663)).div_const (2387))).add ((((hasDerivAt_id x).pow 12).const_mul (663)).div_const (3596))).add ((((hasDerivAt_id x).pow 10).const_mul (-663)).div_const (8990))).add ((((hasDerivAt_id x).pow 8).const_mul (1547)).div_const (89900))).add ((((hasDerivAt_id x).pow 6).const_mul (-221)).div_const (103385))).add ((((hasDerivAt_id x).pow 4).const_mul (663)).div_const (5789560))).add ((((hasDerivAt_id x).pow 2).const_mul (-221)).div_const (165002460)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/42*y^21 - 153/1330*y^19 + 18/77*y^17 - 442/1705*y^15 + 153/899*y^13 - 663/9889*y^11 + 3094/202275*y^9 - 1326/723695*y^7 + 663/7236950*y^5 - 221/247503690*y^3)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 21).div_const (42)).add ((((hasDerivAt_id x).pow 19).const_mul (-153)).div_const (1330))).add ((((hasDerivAt_id x).pow 17).const_mul (18)).div_const (77))).add ((((hasDerivAt_id x).pow 15).const_mul (-442)).div_const (1705))).add ((((hasDerivAt_id x).pow 13).const_mul (153)).div_const (899))).add ((((hasDerivAt_id x).pow 11).const_mul (-663)).div_const (9889))).add ((((hasDerivAt_id x).pow 9).const_mul (3094)).div_const (202275))).add ((((hasDerivAt_id x).pow 7).const_mul (-1326)).div_const (723695))).add ((((hasDerivAt_id x).pow 5).const_mul (663)).div_const (7236950))).add ((((hasDerivAt_id x).pow 3).const_mul (-221)).div_const (247503690)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/44*y^22 - 153/1400*y^20 + 17/77*y^18 - 663/2728*y^16 + 1989/12586*y^14 - 221/3596*y^12 + 1547/112375*y^10 - 663/413540*y^8 + 221/2894780*y^6 - 221/330004920*y^4)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 22).div_const (44)).add ((((hasDerivAt_id x).pow 20).const_mul (-153)).div_const (1400))).add ((((hasDerivAt_id x).pow 18).const_mul (17)).div_const (77))).add ((((hasDerivAt_id x).pow 16).const_mul (-663)).div_const (2728))).add ((((hasDerivAt_id x).pow 14).const_mul (1989)).div_const (12586))).add ((((hasDerivAt_id x).pow 12).const_mul (-221)).div_const (3596))).add ((((hasDerivAt_id x).pow 10).const_mul (1547)).div_const (112375))).add ((((hasDerivAt_id x).pow 8).const_mul (-663)).div_const (413540))).add ((((hasDerivAt_id x).pow 6).const_mul (221)).div_const (2894780))).add ((((hasDerivAt_id x).pow 4).const_mul (-221)).div_const (330004920)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/46*y^23 - 51/490*y^21 + 306/1463*y^19 - 78/341*y^17 + 663/4495*y^15 - 51/899*y^13 + 3094/247225*y^11 - 442/310155*y^9 + 663/10131730*y^7 - 221/412506150*y^5)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 23).div_const (46)).add ((((hasDerivAt_id x).pow 21).const_mul (-51)).div_const (490))).add ((((hasDerivAt_id x).pow 19).const_mul (306)).div_const (1463))).add ((((hasDerivAt_id x).pow 17).const_mul (-78)).div_const (341))).add ((((hasDerivAt_id x).pow 15).const_mul (663)).div_const (4495))).add ((((hasDerivAt_id x).pow 13).const_mul (-51)).div_const (899))).add ((((hasDerivAt_id x).pow 11).const_mul (3094)).div_const (247225))).add ((((hasDerivAt_id x).pow 9).const_mul (-442)).div_const (310155))).add ((((hasDerivAt_id x).pow 7).const_mul (663)).div_const (10131730))).add ((((hasDerivAt_id x).pow 5).const_mul (-221)).div_const (412506150)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 153/1540*y^22 + 153/770*y^20 - 221/1023*y^18 + 1989/14384*y^16 - 663/12586*y^14 + 1547/134850*y^12 - 663/516925*y^10 + 663/11579120*y^8 - 221/495007380*y^6)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-153)).div_const (1540))).add ((((hasDerivAt_id x).pow 20).const_mul (153)).div_const (770))).add ((((hasDerivAt_id x).pow 18).const_mul (-221)).div_const (1023))).add ((((hasDerivAt_id x).pow 16).const_mul (1989)).div_const (14384))).add ((((hasDerivAt_id x).pow 14).const_mul (-663)).div_const (12586))).add ((((hasDerivAt_id x).pow 12).const_mul (1547)).div_const (134850))).add ((((hasDerivAt_id x).pow 10).const_mul (-663)).div_const (516925))).add ((((hasDerivAt_id x).pow 8).const_mul (663)).div_const (11579120))).add ((((hasDerivAt_id x).pow 6).const_mul (-221)).div_const (495007380)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 153/1610*y^23 + 102/539*y^21 - 1326/6479*y^19 + 117/899*y^17 - 221/4495*y^15 + 238/22475*y^13 - 1326/1137235*y^11 + 221/4342170*y^9 - 221/577508610*y^7)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-153)).div_const (1610))).add ((((hasDerivAt_id x).pow 21).const_mul (102)).div_const (539))).add ((((hasDerivAt_id x).pow 19).const_mul (-1326)).div_const (6479))).add ((((hasDerivAt_id x).pow 17).const_mul (117)).div_const (899))).add ((((hasDerivAt_id x).pow 15).const_mul (-221)).div_const (4495))).add ((((hasDerivAt_id x).pow 13).const_mul (238)).div_const (22475))).add ((((hasDerivAt_id x).pow 11).const_mul (-1326)).div_const (1137235))).add ((((hasDerivAt_id x).pow 9).const_mul (221)).div_const (4342170))).add ((((hasDerivAt_id x).pow 7).const_mul (-221)).div_const (577508610)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 51/560*y^24 + 153/847*y^22 - 663/3410*y^20 + 221/1798*y^18 - 663/14384*y^16 + 221/22475*y^14 - 221/206770*y^12 + 663/14473900*y^10 - 221/660009840*y^8)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-51)).div_const (560))).add ((((hasDerivAt_id x).pow 22).const_mul (153)).div_const (847))).add ((((hasDerivAt_id x).pow 20).const_mul (-663)).div_const (3410))).add ((((hasDerivAt_id x).pow 18).const_mul (221)).div_const (1798))).add ((((hasDerivAt_id x).pow 16).const_mul (-663)).div_const (14384))).add ((((hasDerivAt_id x).pow 14).const_mul (221)).div_const (22475))).add ((((hasDerivAt_id x).pow 12).const_mul (-221)).div_const (206770))).add ((((hasDerivAt_id x).pow 10).const_mul (663)).div_const (14473900))).add ((((hasDerivAt_id x).pow 8).const_mul (-221)).div_const (660009840)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 153/1750*y^25 + 306/1771*y^23 - 442/2387*y^21 + 1989/17081*y^19 - 39/899*y^17 + 3094/337125*y^15 - 102/103385*y^13 + 663/15921290*y^11 - 221/742511070*y^9)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-153)).div_const (1750))).add ((((hasDerivAt_id x).pow 23).const_mul (306)).div_const (1771))).add ((((hasDerivAt_id x).pow 21).const_mul (-442)).div_const (2387))).add ((((hasDerivAt_id x).pow 19).const_mul (1989)).div_const (17081))).add ((((hasDerivAt_id x).pow 17).const_mul (-39)).div_const (899))).add ((((hasDerivAt_id x).pow 15).const_mul (3094)).div_const (337125))).add ((((hasDerivAt_id x).pow 13).const_mul (-102)).div_const (103385))).add ((((hasDerivAt_id x).pow 11).const_mul (663)).div_const (15921290))).add ((((hasDerivAt_id x).pow 9).const_mul (-221)).div_const (742511070)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 153/1820*y^26 + 51/308*y^24 - 663/3751*y^22 + 1989/17980*y^20 - 221/5394*y^18 + 1547/179800*y^16 - 663/723695*y^14 + 221/5789560*y^12 - 221/825012300*y^10)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-153)).div_const (1820))).add ((((hasDerivAt_id x).pow 24).const_mul (51)).div_const (308))).add ((((hasDerivAt_id x).pow 22).const_mul (-663)).div_const (3751))).add ((((hasDerivAt_id x).pow 20).const_mul (1989)).div_const (17980))).add ((((hasDerivAt_id x).pow 18).const_mul (-221)).div_const (5394))).add ((((hasDerivAt_id x).pow 16).const_mul (1547)).div_const (179800))).add ((((hasDerivAt_id x).pow 14).const_mul (-663)).div_const (723695))).add ((((hasDerivAt_id x).pow 12).const_mul (221)).div_const (5789560))).add ((((hasDerivAt_id x).pow 10).const_mul (-221)).div_const (825012300)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 17/210*y^27 + 306/1925*y^25 - 1326/7843*y^23 + 663/6293*y^21 - 663/17081*y^19 + 182/22475*y^17 - 442/516925*y^15 + 51/1447390*y^13 - 221/907513530*y^11)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-17)).div_const (210))).add ((((hasDerivAt_id x).pow 25).const_mul (306)).div_const (1925))).add ((((hasDerivAt_id x).pow 23).const_mul (-1326)).div_const (7843))).add ((((hasDerivAt_id x).pow 21).const_mul (663)).div_const (6293))).add ((((hasDerivAt_id x).pow 19).const_mul (-663)).div_const (17081))).add ((((hasDerivAt_id x).pow 17).const_mul (182)).div_const (22475))).add ((((hasDerivAt_id x).pow 15).const_mul (-442)).div_const (516925))).add ((((hasDerivAt_id x).pow 13).const_mul (51)).div_const (1447390))).add ((((hasDerivAt_id x).pow 11).const_mul (-221)).div_const (907513530)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 153/1960*y^28 + 153/1001*y^26 - 221/1364*y^24 + 1989/19778*y^22 - 663/17980*y^20 + 1547/202275*y^18 - 663/827080*y^16 + 663/20263460*y^14 - 221/990014760*y^12)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-153)).div_const (1960))).add ((((hasDerivAt_id x).pow 26).const_mul (153)).div_const (1001))).add ((((hasDerivAt_id x).pow 24).const_mul (-221)).div_const (1364))).add ((((hasDerivAt_id x).pow 22).const_mul (1989)).div_const (19778))).add ((((hasDerivAt_id x).pow 20).const_mul (-663)).div_const (17980))).add ((((hasDerivAt_id x).pow 18).const_mul (1547)).div_const (202275))).add ((((hasDerivAt_id x).pow 16).const_mul (-663)).div_const (827080))).add ((((hasDerivAt_id x).pow 14).const_mul (663)).div_const (20263460))).add ((((hasDerivAt_id x).pow 12).const_mul (-221)).div_const (990014760)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 153/2030*y^29 + 34/231*y^27 - 1326/8525*y^25 + 1989/20677*y^23 - 221/6293*y^21 + 3094/427025*y^19 - 78/103385*y^17 + 221/7236950*y^15 - 17/82501230*y^13)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-153)).div_const (2030))).add ((((hasDerivAt_id x).pow 27).const_mul (34)).div_const (231))).add ((((hasDerivAt_id x).pow 25).const_mul (-1326)).div_const (8525))).add ((((hasDerivAt_id x).pow 23).const_mul (1989)).div_const (20677))).add ((((hasDerivAt_id x).pow 21).const_mul (-221)).div_const (6293))).add ((((hasDerivAt_id x).pow 19).const_mul (3094)).div_const (427025))).add ((((hasDerivAt_id x).pow 17).const_mul (-78)).div_const (103385))).add ((((hasDerivAt_id x).pow 15).const_mul (221)).div_const (7236950))).add ((((hasDerivAt_id x).pow 13).const_mul (-17)).div_const (82501230)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 51/700*y^30 + 153/1078*y^28 - 51/341*y^26 + 663/7192*y^24 - 663/19778*y^22 + 1547/224750*y^20 - 221/310155*y^18 + 663/23158240*y^16 - 221/1155017220*y^14)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-51)).div_const (700))).add ((((hasDerivAt_id x).pow 28).const_mul (153)).div_const (1078))).add ((((hasDerivAt_id x).pow 26).const_mul (-51)).div_const (341))).add ((((hasDerivAt_id x).pow 24).const_mul (663)).div_const (7192))).add ((((hasDerivAt_id x).pow 22).const_mul (-663)).div_const (19778))).add ((((hasDerivAt_id x).pow 20).const_mul (1547)).div_const (224750))).add ((((hasDerivAt_id x).pow 18).const_mul (-221)).div_const (310155))).add ((((hasDerivAt_id x).pow 16).const_mul (663)).div_const (23158240))).add ((((hasDerivAt_id x).pow 14).const_mul (-221)).div_const (1155017220)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 153/2170*y^31 + 306/2233*y^29 - 442/3069*y^27 + 1989/22475*y^25 - 663/20677*y^23 + 442/67425*y^21 - 1326/1964315*y^19 + 39/1447390*y^17 - 221/1237518450*y^15)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-153)).div_const (2170))).add ((((hasDerivAt_id x).pow 29).const_mul (306)).div_const (2233))).add ((((hasDerivAt_id x).pow 27).const_mul (-442)).div_const (3069))).add ((((hasDerivAt_id x).pow 25).const_mul (1989)).div_const (22475))).add ((((hasDerivAt_id x).pow 23).const_mul (-663)).div_const (20677))).add ((((hasDerivAt_id x).pow 21).const_mul (442)).div_const (67425))).add ((((hasDerivAt_id x).pow 19).const_mul (-1326)).div_const (1964315))).add ((((hasDerivAt_id x).pow 17).const_mul (39)).div_const (1447390))).add ((((hasDerivAt_id x).pow 15).const_mul (-221)).div_const (1237518450)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 153/2240*y^32 + 51/385*y^30 - 663/4774*y^28 + 153/1798*y^26 - 221/7192*y^24 + 1547/247225*y^22 - 663/1033850*y^20 + 221/8684340*y^18 - 221/1320019680*y^16)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-153)).div_const (2240))).add ((((hasDerivAt_id x).pow 30).const_mul (51)).div_const (385))).add ((((hasDerivAt_id x).pow 28).const_mul (-663)).div_const (4774))).add ((((hasDerivAt_id x).pow 26).const_mul (153)).div_const (1798))).add ((((hasDerivAt_id x).pow 24).const_mul (-221)).div_const (7192))).add ((((hasDerivAt_id x).pow 22).const_mul (1547)).div_const (247225))).add ((((hasDerivAt_id x).pow 20).const_mul (-663)).div_const (1033850))).add ((((hasDerivAt_id x).pow 18).const_mul (221)).div_const (8684340))).add ((((hasDerivAt_id x).pow 16).const_mul (-221)).div_const (1320019680)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 51/770*y^33 + 306/2387*y^31 - 1326/9889*y^29 + 221/2697*y^27 - 663/22475*y^25 + 3094/516925*y^23 - 442/723695*y^21 + 663/27500410*y^19 - 13/82501230*y^17)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-51)).div_const (770))).add ((((hasDerivAt_id x).pow 31).const_mul (306)).div_const (2387))).add ((((hasDerivAt_id x).pow 29).const_mul (-1326)).div_const (9889))).add ((((hasDerivAt_id x).pow 27).const_mul (221)).div_const (2697))).add ((((hasDerivAt_id x).pow 25).const_mul (-663)).div_const (22475))).add ((((hasDerivAt_id x).pow 23).const_mul (3094)).div_const (516925))).add ((((hasDerivAt_id x).pow 21).const_mul (-442)).div_const (723695))).add ((((hasDerivAt_id x).pow 19).const_mul (663)).div_const (27500410))).add ((((hasDerivAt_id x).pow 17).const_mul (-13)).div_const (82501230)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 9/140*y^34 + 153/1232*y^32 - 221/1705*y^30 + 1989/25172*y^28 - 51/1798*y^26 + 1547/269700*y^24 - 663/1137235*y^22 + 663/28947800*y^20 - 221/1485022140*y^18)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-9)).div_const (140))).add ((((hasDerivAt_id x).pow 32).const_mul (153)).div_const (1232))).add ((((hasDerivAt_id x).pow 30).const_mul (-221)).div_const (1705))).add ((((hasDerivAt_id x).pow 28).const_mul (1989)).div_const (25172))).add ((((hasDerivAt_id x).pow 26).const_mul (-51)).div_const (1798))).add ((((hasDerivAt_id x).pow 24).const_mul (1547)).div_const (269700))).add ((((hasDerivAt_id x).pow 22).const_mul (-663)).div_const (1137235))).add ((((hasDerivAt_id x).pow 20).const_mul (663)).div_const (28947800))).add ((((hasDerivAt_id x).pow 18).const_mul (-221)).div_const (1485022140)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 18 * (basis u / 2) = 4294967296/190453061649520333125 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 153/2450*y^35 + 102/847*y^33 - 1326/10571*y^31 + 1989/26071*y^29 - 221/8091*y^27 + 3094/561875*y^25 - 1326/2377855*y^23 + 221/10131730*y^21 - 221/1567523370*y^19)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-153)).div_const (2450))).add ((((hasDerivAt_id x).pow 33).const_mul (102)).div_const (847))).add ((((hasDerivAt_id x).pow 31).const_mul (-1326)).div_const (10571))).add ((((hasDerivAt_id x).pow 29).const_mul (1989)).div_const (26071))).add ((((hasDerivAt_id x).pow 27).const_mul (-221)).div_const (8091))).add ((((hasDerivAt_id x).pow 25).const_mul (3094)).div_const (561875))).add ((((hasDerivAt_id x).pow 23).const_mul (-1326)).div_const (2377855))).add ((((hasDerivAt_id x).pow 21).const_mul (221)).div_const (10131730))).add ((((hasDerivAt_id x).pow 19).const_mul (-221)).div_const (1567523370)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 17/280*y^36 + 9/77*y^34 - 663/5456*y^32 + 663/8990*y^30 - 663/25172*y^28 + 119/22475*y^26 - 221/413540*y^24 + 663/31842580*y^22 - 221/1650024600*y^20)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-17)).div_const (280))).add ((((hasDerivAt_id x).pow 34).const_mul (9)).div_const (77))).add ((((hasDerivAt_id x).pow 32).const_mul (-663)).div_const (5456))).add ((((hasDerivAt_id x).pow 30).const_mul (663)).div_const (8990))).add ((((hasDerivAt_id x).pow 28).const_mul (-663)).div_const (25172))).add ((((hasDerivAt_id x).pow 26).const_mul (119)).div_const (22475))).add ((((hasDerivAt_id x).pow 24).const_mul (-221)).div_const (413540))).add ((((hasDerivAt_id x).pow 22).const_mul (663)).div_const (31842580))).add ((((hasDerivAt_id x).pow 20).const_mul (-221)).div_const (1650024600)))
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 18 * (basis u / 2) = 4294967296/190453061649520333125 := by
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
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 19 * (basis u / 2) = -4294967296*k/30071536049924263125 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 19 * (basis u / 2))
      = fun u : ℝ => (-1/1162261467*k^19) * (u ^ 0 * (basis u / 2)) + (19/387420489*k^18) * (u ^ 1 * (basis u / 2)) + (-19/14348907*k^17) * (u ^ 2 * (basis u / 2)) + (323/14348907*k^16) * (u ^ 3 * (basis u / 2)) + (-1292/4782969*k^15) * (u ^ 4 * (basis u / 2)) + (1292/531441*k^14) * (u ^ 5 * (basis u / 2)) + (-9044/531441*k^13) * (u ^ 6 * (basis u / 2)) + (16796/177147*k^12) * (u ^ 7 * (basis u / 2)) + (-8398/19683*k^11) * (u ^ 8 * (basis u / 2)) + (92378/59049*k^10) * (u ^ 9 * (basis u / 2)) + (-92378/19683*k^9) * (u ^ 10 * (basis u / 2)) + (8398/729*k^8) * (u ^ 11 * (basis u / 2)) + (-16796/729*k^7) * (u ^ 12 * (basis u / 2)) + (9044/243*k^6) * (u ^ 13 * (basis u / 2)) + (-1292/27*k^5) * (u ^ 14 * (basis u / 2)) + (1292/27*k^4) * (u ^ 15 * (basis u / 2)) + (-323/9*k^3) * (u ^ 16 * (basis u / 2)) + (19*k^2) * (u ^ 17 * (basis u / 2)) + (-19/3*k) * (u ^ 18 * (basis u / 2)) + (1) * (u ^ 19 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19]
  ring


end

end OctadecicLegendreCap

#print axioms OctadecicLegendreCap.integral_basis_half
#print axioms OctadecicLegendreCap.integral_F
#print axioms OctadecicLegendreCap.R_pos_of_pos_sq_interval1
#print axioms OctadecicLegendreCap.R_pos_of_pos_sq_interval9
#print axioms OctadecicLegendreCap.basis_abs_le
#print axioms OctadecicLegendreCap.moment17
#print axioms OctadecicLegendreCap.moment18
#print axioms OctadecicLegendreCap.moment19
