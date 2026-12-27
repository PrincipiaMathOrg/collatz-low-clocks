import Mathlib

/-!
Trevigintic Legendre cap law (thinking-g), abstract closed forms.
Basis stated explicitly; no census/persistence/route identification claimed.
-/

namespace TreviginticLegendreCap

open intervalIntegral

noncomputable section

def basis (u : ℝ) : ℝ :=
  u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525

def F (t : ℝ) : ℝ :=
  1/48*t^24 - 23/180*t^22 + 1771/5160*t^20 - 33649/63468*t^18 + 572033/1100112*t^16 - 572033/1696006*t^14 + 572033/3913860*t^12 - 81719/1956930*t^10 + 245157/32354576*t^8 - 572033/703712028*t^6 + 572033/12666816504*t^4 - 52003/52778402100*t^2 + 2261/633340825200

def R (t : ℝ) : ℝ :=
  1/1200*t^25 - 1/180*t^23 + 253/15480*t^21 - 1771/63468*t^19 + 33649/1100112*t^17 - 572033/25440090*t^15 + 572033/50880180*t^13 - 7429/1956930*t^11 + 81719/97063728*t^9 - 81719/703712028*t^7 + 572033/63334082520*t^5 - 52003/158335206300*t^3 + 2261/633340825200*t

def D (y : ℝ) : ℝ := 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393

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
theorem basis_one : basis 1 = 524288 / 514589420475 := by unfold basis; norm_num
theorem basis_neg_one : basis (-1) = -524288 / 514589420475 := by unfold basis; norm_num
theorem basis_odd (u : ℝ) : basis (-u) = -basis u := by unfold basis; ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (basis x / 2) x := by
  unfold F basis
  have hterm := (((((((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-23)).div_const (180))).add ((((hasDerivAt_id x).pow 20).const_mul (1771)).div_const (5160))).add ((((hasDerivAt_id x).pow 18).const_mul (-33649)).div_const (63468))).add ((((hasDerivAt_id x).pow 16).const_mul (572033)).div_const (1100112))).add ((((hasDerivAt_id x).pow 14).const_mul (-572033)).div_const (1696006))).add ((((hasDerivAt_id x).pow 12).const_mul (572033)).div_const (3913860))).add ((((hasDerivAt_id x).pow 10).const_mul (-81719)).div_const (1956930))).add ((((hasDerivAt_id x).pow 8).const_mul (245157)).div_const (32354576))).add ((((hasDerivAt_id x).pow 6).const_mul (-572033)).div_const (703712028))).add ((((hasDerivAt_id x).pow 4).const_mul (572033)).div_const (12666816504))).add ((((hasDerivAt_id x).pow 2).const_mul (-52003)).div_const (52778402100))).add (hasDerivAt_const x (2261/633340825200)))
  convert hterm using 1
  · ext y
    simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp
    ring

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_R (x : ℝ) : HasDerivAt R (F x) x := by
  unfold R F
  have hterm := (((((((((((((((hasDerivAt_id x).pow 25).div_const (1200)).add ((((hasDerivAt_id x).pow 23).const_mul (-1)).div_const (180))).add ((((hasDerivAt_id x).pow 21).const_mul (253)).div_const (15480))).add ((((hasDerivAt_id x).pow 19).const_mul (-1771)).div_const (63468))).add ((((hasDerivAt_id x).pow 17).const_mul (33649)).div_const (1100112))).add ((((hasDerivAt_id x).pow 15).const_mul (-572033)).div_const (25440090))).add ((((hasDerivAt_id x).pow 13).const_mul (572033)).div_const (50880180))).add ((((hasDerivAt_id x).pow 11).const_mul (-7429)).div_const (1956930))).add ((((hasDerivAt_id x).pow 9).const_mul (81719)).div_const (97063728))).add ((((hasDerivAt_id x).pow 7).const_mul (-81719)).div_const (703712028))).add ((((hasDerivAt_id x).pow 5).const_mul (572033)).div_const (63334082520))).add ((((hasDerivAt_id x).pow 3).const_mul (-52003)).div_const (158335206300))).add ((((hasDerivAt_id x).pow 1).const_mul (2261)).div_const (633340825200)))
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
      (6861192273 * (t^2)^10 - 32018897274 * (t^2)^9 + 63665481789 * (t^2)^8
        - 70394353848 * (t^2)^7 + 47380815090 * (t^2)^6 - 19976776092 * (t^2)^5
        + 5232012786 * (t^2)^4 - 815378616 * (t^2)^3 + 69044157 * (t^2)^2
        - 2645370 * (t^2) + 29393) / 8233430727600 := by
  unfold R; ring

set_option maxHeartbeats 1600000 in
theorem R_eq_D (t : ℝ) :
    R t = t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) / 8233430727600 := by
  unfold R D; ring

/- Exact rational bracket endpoint signs for D; roots y approx
0.017887, 0.070276, 0.153445, 0.261484, 0.386716, 0.520242, 0.652576, 0.774318, 0.876831, 0.952892. -/
set_option maxHeartbeats 1600000 in
theorem D_bracket_signs :
    0 < D (178/10000 : ℝ) ∧ D (179/10000 : ℝ) < 0 ∧
    D (702/10000 : ℝ) < 0 ∧ 0 < D (703/10000 : ℝ) ∧
    0 < D (1534/10000 : ℝ) ∧ D (1535/10000 : ℝ) < 0 ∧
    D (2614/10000 : ℝ) < 0 ∧ 0 < D (2615/10000 : ℝ) ∧
    0 < D (3867/10000 : ℝ) ∧ D (3868/10000 : ℝ) < 0 ∧
    D (5202/10000 : ℝ) < 0 ∧ 0 < D (5203/10000 : ℝ) ∧
    0 < D (6525/10000 : ℝ) ∧ D (6526/10000 : ℝ) < 0 ∧
    D (7743/10000 : ℝ) < 0 ∧ 0 < D (7744/10000 : ℝ) ∧
    0 < D (8768/10000 : ℝ) ∧ D (8769/10000 : ℝ) < 0 ∧
    D (9528/10000 : ℝ) < 0 ∧ 0 < D (9529/10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold D <;> norm_num


set_option maxHeartbeats 1600000 in
theorem D_pos_interval1 {y : ℝ} (ha : (0 : ℝ) < y) (hb : y < (89/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) < (89/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (287041015625000000000000000000000000000000 * (y - (0))^0 * ((89/5000) - y)^10 + 2410570449218750000000000000000000000000000 * (y - (0))^1 * ((89/5000) - y)^9 + 8991920670936328125000000000000000000000000 * (y - (0))^2 * ((89/5000) - y)^8 + 19554843520026335625000000000000000000000000 * (y - (0))^3 * ((89/5000) - y)^7 + 27324559497828635209781250000000000000000000 * (y - (0))^4 * ((89/5000) - y)^6 + 25445311376336584727770912500000000000000000 * (y - (0))^5 * ((89/5000) - y)^5 + 15796518687056330000029188431250000000000000 * (y - (0))^6 * ((89/5000) - y)^4 + 6309189064365275067375311331801000000000000 * (y - (0))^7 * ((89/5000) - y)^3 + 1474801976045645530946355839525572725000000 * (y - (0))^8 * ((89/5000) - y)^2 + 155648453041108976218478700388918348670000 * (y - (0))^9 * ((89/5000) - y)^1 + 721015496329474383750595494420104185073 * (y - (0))^10 * ((89/5000) - y)^0) / 31181719929966183601 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval2 {y : ℝ} (ha : (179/10000 : ℝ) < y) (hb : y < (351/5000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (179/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (351/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393)) := by
    have ha := ha'
    have hb := hb'
    have hid : (112183181551918721406648223446810589245127 * (y - (179/10000))^0 * ((351/5000) - y)^10 + 444141495796151664274040752806542861088935260 * (y - (179/10000))^1 * ((351/5000) - y)^9 + 3055628286651506005336973237275039336188656460 * (y - (179/10000))^2 * ((351/5000) - y)^8 + 9184080031044594372943969899979854030014057280 * (y - (179/10000))^3 * ((351/5000) - y)^7 + 15741600979578249451902376756101124955952753120 * (y - (179/10000))^4 * ((351/5000) - y)^6 + 16825582830684790713411004429266757501431468672 * (y - (179/10000))^5 * ((351/5000) - y)^5 + 11482985362215093547061031276729472772367377280 * (y - (179/10000))^6 * ((351/5000) - y)^4 + 4886751798997738287584277105872223538096174080 * (y - (179/10000))^7 * ((351/5000) - y)^3 + 1186258261795703436578712188659158089991248640 * (y - (179/10000))^8 * ((351/5000) - y)^2 + 126209646491152553563779861627536620354984960 * (y - (179/10000))^9 * ((351/5000) - y)^1 + 180719086829245227965545312299202877160448 * (y - (179/10000))^10 * ((351/5000) - y)^0) / 1531147003165845604229778649 = -(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval3 {y : ℝ} (ha : (703/10000 : ℝ) < y) (hb : y < (767/5000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (703/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (767/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (56929663437228710241763018889312068971377 * (y - (703/10000))^0 * ((767/5000) - y)^10 + 197876725620250591097338351208150839738667060 * (y - (703/10000))^1 * ((767/5000) - y)^9 + 1629452367892949995072438301365375158752331060 * (y - (703/10000))^2 * ((767/5000) - y)^8 + 5594372097479265386929503239922891004188204480 * (y - (703/10000))^3 * ((767/5000) - y)^7 + 10607566448937600976054278303409668726603167520 * (y - (703/10000))^4 * ((767/5000) - y)^6 + 12250914237550790820041005048090125391357721472 * (y - (703/10000))^5 * ((767/5000) - y)^5 + 8870948467202615154498895260165827204523799680 * (y - (703/10000))^6 * ((767/5000) - y)^4 + 3946530115900678693641988907500737421747706880 * (y - (703/10000))^7 * ((767/5000) - y)^3 + 988715037915382452933456687374589722585898240 * (y - (703/10000))^8 * ((767/5000) - y)^2 + 107102736419938546842367721045147457771484160 * (y - (703/10000))^9 * ((767/5000) - y)^1 + 57738840451832709894909848886320190030848 * (y - (703/10000))^10 * ((767/5000) - y)^0) / 157039982371796593719713148801 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval4 {y : ℝ} (ha : (307/2000 : ℝ) < y) (hb : y < (1307/5000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (307/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1307/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393)) := by
    have ha := ha'
    have hb := hb'
    have hid : (70410646607165293133602589100605693359375 * (y - (307/2000))^0 * ((1307/5000) - y)^10 + 138934178381383552452135865981743219648437500 * (y - (307/2000))^1 * ((1307/5000) - y)^9 + 1200368028501978770248672961677144979742187500 * (y - (307/2000))^2 * ((1307/5000) - y)^8 + 4359870622220099322209413123796315641725000000 * (y - (307/2000))^3 * ((1307/5000) - y)^7 + 8721754788100420837775521078314920980207500000 * (y - (307/2000))^4 * ((1307/5000) - y)^6 + 10559752307841139043466728736149488805379600000 * (y - (307/2000))^5 * ((1307/5000) - y)^5 + 7957051248953621642271692314442714086753200000 * (y - (307/2000))^6 * ((1307/5000) - y)^4 + 3656810348170326251899434306479597899820160000 * (y - (307/2000))^7 * ((1307/5000) - y)^3 + 939858365533937168868095233286592335200224000 * (y - (307/2000))^8 * ((1307/5000) - y)^2 + 103830204593681771847473548299745587753548800 * (y - (307/2000))^9 * ((1307/5000) - y)^1 + 80143256033413510189725848665316501527552 * (y - (307/2000))^10 * ((1307/5000) - y)^0) / 2139018037535166430784055037201 = -(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval5 {y : ℝ} (ha : (523/2000 : ℝ) < y) (hb : y < (3867/10000 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (523/2000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (3867/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (15334336739501493347668386772023212890625 * (y - (523/2000))^0 * ((3867/10000) - y)^10 + 119681352076800455184391362705559356113281250 * (y - (523/2000))^1 * ((3867/10000) - y)^9 + 1063833609965725702184405674828603887720703125 * (y - (523/2000))^2 * ((3867/10000) - y)^8 + 3995144785290923021523530750281998811434375000 * (y - (523/2000))^3 * ((3867/10000) - y)^7 + 8282492750568357555951673077483810892949531250 * (y - (523/2000))^4 * ((3867/10000) - y)^6 + 10381264190525549323503004589268612126762487500 * (y - (523/2000))^5 * ((3867/10000) - y)^5 + 8071338793396623138373094037719345496860981250 * (y - (523/2000))^6 * ((3867/10000) - y)^4 + 3809491671095712940375588229094991674899895000 * (y - (523/2000))^7 * ((3867/10000) - y)^3 + 999919345870518476945410234041686288673634125 * (y - (523/2000))^8 * ((3867/10000) - y)^2 + 111966951063924955250753118289877002848495650 * (y - (523/2000))^9 * ((3867/10000) - y)^1 + 14045537549826617609200256889953048881577 * (y - (523/2000))^10 * ((3867/10000) - y)^0) / 9463314832177962530018006401024 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval6 {y : ℝ} (ha : (967/2500 : ℝ) < y) (hb : y < (2601/5000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (967/2500 : ℝ) := by linarith
  have hb' : (0:ℝ) < (2601/5000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393)) := by
    have ha := ha'
    have hb := hb'
    have hid : (73512919894188260628271410390766001152 * (y - (967/2500))^0 * ((2601/5000) - y)^10 + 117104698769659210676749545791556490593280 * (y - (967/2500))^1 * ((2601/5000) - y)^9 + 1058135490232778537457198505565646534992640 * (y - (967/2500))^2 * ((2601/5000) - y)^8 + 4068257697605999368500955873586856192322560 * (y - (967/2500))^3 * ((2601/5000) - y)^7 + 8671216855161085491989137113622152293070720 * (y - (967/2500))^4 * ((2601/5000) - y)^6 + 11195089378775050879551970739318263815770496 * (y - (967/2500))^5 * ((2601/5000) - y)^5 + 8961394019949784902529578374588093276817120 * (y - (967/2500))^6 * ((2601/5000) - y)^4 + 4344382970474750715139047174416183777760960 * (y - (967/2500))^7 * ((2601/5000) - y)^3 + 1167076403319513429265594009737853794258540 * (y - (967/2500))^8 * ((2601/5000) - y)^2 + 133223016212118372402368842486618393042180 * (y - (967/2500))^9 * ((2601/5000) - y)^1 + 41900425254694561481704609548952479727 * (y - (967/2500))^10 * ((2601/5000) - y)^0) / 17428432917974022716065643449 = -(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval7 {y : ℝ} (ha : (5203/10000 : ℝ) < y) (hb : y < (261/400 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (5203/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (261/400 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (59053676409546298791860680361505671376377 * (y - (5203/10000))^0 * ((261/400) - y)^10 + 135403902032084312651181817843962865678379750 * (y - (5203/10000))^1 * ((261/400) - y)^9 + 1245737728194277406238037262184002969478553125 * (y - (5203/10000))^2 * ((261/400) - y)^8 + 4897761725734116394376754542661190628758125000 * (y - (5203/10000))^3 * ((261/400) - y)^7 + 10719152457562581716309593787174128637800781250 * (y - (5203/10000))^4 * ((261/400) - y)^6 + 14253676404666031075124420534290140869414062500 * (y - (5203/10000))^5 * ((261/400) - y)^5 + 11767665518920084822407127631778533430175781250 * (y - (5203/10000))^6 * ((261/400) - y)^4 + 5879394748244982066798253277850257080078125000 * (y - (5203/10000))^7 * ((261/400) - y)^3 + 1623385300434289414222409138896387481689453125 * (y - (5203/10000))^8 * ((261/400) - y)^2 + 189760173117125575317644945516929626464843750 * (y - (5203/10000))^9 * ((261/400) - y)^1 + 108765136331680367121585318851470947265625 * (y - (5203/10000))^10 * ((261/400) - y)^0) / 16304765292089282749378486887424 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval8 {y : ℝ} (ha : (3263/5000 : ℝ) < y) (hb : y < (7743/10000 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (3263/5000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (7743/10000 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393)) := by
    have ha := ha'
    have hb := hb'
    have hid : (33997752502294419762070456198498787556352 * (y - (3263/5000))^0 * ((7743/10000) - y)^10 + 174137511097403301669538786217138523183631360 * (y - (3263/5000))^1 * ((7743/10000) - y)^9 + 1632576080303959166388311323357154149899068160 * (y - (3263/5000))^2 * ((7743/10000) - y)^8 + 6569630905575048653845031347433625069187015680 * (y - (3263/5000))^3 * ((7743/10000) - y)^7 + 14788440594767411463381930427254407638489729920 * (y - (3263/5000))^4 * ((7743/10000) - y)^6 + 20318113235300082011988305386950560156358943872 * (y - (3263/5000))^5 * ((7743/10000) - y)^5 + 17393266163938986372616596931525440216214522080 * (y - (3263/5000))^6 * ((7743/10000) - y)^4 + 9024792232966961498662090022536537294967599680 * (y - (3263/5000))^7 * ((7743/10000) - y)^3 + 2583426008124206954976704198293819634847707340 * (y - (3263/5000))^8 * ((7743/10000) - y)^2 + 311164957766044446428460199136134658234054860 * (y - (3263/5000))^9 * ((7743/10000) - y)^1 + 47098211093209834268913599160714084059023 * (y - (3263/5000))^10 * ((7743/10000) - y)^0) / 7126983975202027668329968664449 = -(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval9 {y : ℝ} (ha : (484/625 : ℝ) < y) (hb : y < (548/625 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (484/625 : ℝ) := by linarith
  have hb' : (0:ℝ) < (548/625 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (189485609703311398613507040473 * (y - (484/625))^0 * ((548/625) - y)^10 + 239926441646214411484676335010810 * (y - (484/625))^1 * ((548/625) - y)^9 + 2288501070778986587646409794566565 * (y - (484/625))^2 * ((548/625) - y)^8 + 9450818188332185405535104575767480 * (y - (484/625))^3 * ((548/625) - y)^7 + 21996764866579187311443978115145730 * (y - (484/625))^4 * ((548/625) - y)^6 + 31487576891904760930773627471945372 * (y - (484/625))^5 * ((548/625) - y)^5 + 28302313779971534237329364896461570 * (y - (484/625))^6 * ((548/625) - y)^4 + 15531372904968790190538171402365880 * (y - (484/625))^7 * ((548/625) - y)^3 + 4725330839915965626720454572750885 * (y - (484/625))^8 * ((548/625) - y)^2 + 603578678435118159962105153724410 * (y - (484/625))^9 * ((548/625) - y)^1 + 180972847810807787238677465177 * (y - (484/625))^10 * ((548/625) - y)^0) / 1152921504606846976 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_neg_interval10 {y : ℝ} (ha : (8769/10000 : ℝ) < y) (hb : y < (1191/1250 : ℝ)) :
    D y < 0 := by
  have ha' : (0:ℝ) < y - (8769/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1191/1250 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (-(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393)) := by
    have ha := ha'
    have hb := hb'
    have hid : (447894835711386961866628476514341768613327 * (y - (8769/10000))^0 * ((1191/1250) - y)^10 + 496013497979943722703880822000860616046608240 * (y - (8769/10000))^1 * ((1191/1250) - y)^9 + 4865043800308293064404762839527315168195680960 * (y - (8769/10000))^2 * ((1191/1250) - y)^8 + 20862862580340048808660091769981929508947742720 * (y - (8769/10000))^3 * ((1191/1250) - y)^7 + 50980633654949663381218022662824191958054789120 * (y - (8769/10000))^4 * ((1191/1250) - y)^6 + 77628901386072122749735199294798450843628208128 * (y - (8769/10000))^5 * ((1191/1250) - y)^5 + 75439072468710516537083850114302500466031329280 * (y - (8769/10000))^6 * ((1191/1250) - y)^4 + 45704287961663457470468714791657995675547729920 * (y - (8769/10000))^7 * ((1191/1250) - y)^3 + 15792623633146889981475129816403393611709808640 * (y - (8769/10000))^8 * ((1191/1250) - y)^2 + 2388614532941272734302180839918301787235287040 * (y - (8769/10000))^9 * ((1191/1250) - y)^1 + 2858071717022135955004533226349558128181248 * (y - (8769/10000))^10 * ((1191/1250) - y)^0) / 63447974007646853030203264401 = -(6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


set_option maxHeartbeats 1600000 in
theorem D_pos_interval11 {y : ℝ} (ha : (9529/10000 : ℝ) < y) (hb : y < (1 : ℝ)) :
    0 < D y := by
  have ha' : (0:ℝ) < y - (9529/10000 : ℝ) := by linarith
  have hb' : (0:ℝ) < (1 : ℝ) - y := by linarith
  have hpos : (0:ℝ) < (6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393) := by
    have ha := ha'
    have hb := hb'
    have hid : (261018420578722211217339656770088853251873 * (y - (9529/10000))^0 * ((1) - y)^10 + 1476271584380872369121993483611640120092640000 * (y - (9529/10000))^1 * ((1) - y)^9 + 15429689500462400877866906182587153028800000000 * (y - (9529/10000))^2 * ((1) - y)^8 + 71523343481054040003834126520650240000000000000 * (y - (9529/10000))^3 * ((1) - y)^7 + 192931862787488087678759736537600000000000000000 * (y - (9529/10000))^4 * ((1) - y)^6 + 333778363439721219643709030400000000000000000000 * (y - (9529/10000))^5 * ((1) - y)^5 + 384114294080051969236992000000000000000000000000 * (y - (9529/10000))^6 * ((1) - y)^4 + 294081311873036451840000000000000000000000000000 * (y - (9529/10000))^7 * ((1) - y)^3 + 144456818835456000000000000000000000000000000000 * (y - (9529/10000))^8 * ((1) - y)^2 + 41316515840000000000000000000000000000000000000 * (y - (9529/10000))^9 * ((1) - y)^1 + 5242880000000000000000000000000000000000000000 * (y - (9529/10000))^10 * ((1) - y)^0) / 537290388096475613165205201 = 6861192273*y^10 - 32018897274*y^9 + 63665481789*y^8 - 70394353848*y^7 + 47380815090*y^6 - 19976776092*y^5 + 5232012786*y^4 - 815378616*y^3 + 69044157*y^2 - 2645370*y + 29393 := by ring
    rw [← hid]
    apply div_pos _ (by norm_num)
    nlinarith [mul_pos (pow_pos ha 0) (pow_pos hb 10), mul_pos (pow_pos ha 1) (pow_pos hb 9), mul_pos (pow_pos ha 2) (pow_pos hb 8), mul_pos (pow_pos ha 3) (pow_pos hb 7), mul_pos (pow_pos ha 4) (pow_pos hb 6), mul_pos (pow_pos ha 5) (pow_pos hb 5), mul_pos (pow_pos ha 6) (pow_pos hb 4), mul_pos (pow_pos ha 7) (pow_pos hb 3), mul_pos (pow_pos ha 8) (pow_pos hb 2), mul_pos (pow_pos ha 9) (pow_pos hb 1), mul_pos (pow_pos ha 10) (pow_pos hb 0)]
  unfold D at *
  linarith


theorem R_pos_of_pos_sq_interval1 {t : ℝ}
    (ht : 0 < t) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (89/5000 : ℝ)) :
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
    (ht : t < 0) (h1 : (0 : ℝ) < t ^ 2) (h2 : t ^ 2 < (89/5000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (179/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (351/5000 : ℝ)) :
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
    (ht : t < 0) (h1 : (179/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (351/5000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (703/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (767/5000 : ℝ)) :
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
    (ht : t < 0) (h1 : (703/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (767/5000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (307/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1307/5000 : ℝ)) :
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
    (ht : t < 0) (h1 : (307/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1307/5000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (523/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (3867/10000 : ℝ)) :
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
    (ht : t < 0) (h1 : (523/2000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (3867/10000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (967/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2601/5000 : ℝ)) :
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
    (ht : t < 0) (h1 : (967/2500 : ℝ) < t ^ 2) (h2 : t ^ 2 < (2601/5000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (5203/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (261/400 : ℝ)) :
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
    (ht : t < 0) (h1 : (5203/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (261/400 : ℝ)) :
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
    (ht : 0 < t) (h1 : (3263/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (7743/10000 : ℝ)) :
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
    (ht : t < 0) (h1 : (3263/5000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (7743/10000 : ℝ)) :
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
    (ht : 0 < t) (h1 : (484/625 : ℝ) < t ^ 2) (h2 : t ^ 2 < (548/625 : ℝ)) :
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
    (ht : t < 0) (h1 : (484/625 : ℝ) < t ^ 2) (h2 : t ^ 2 < (548/625 : ℝ)) :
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


theorem R_neg_of_pos_sq_interval10 {t : ℝ}
    (ht : 0 < t) (h1 : (8769/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1191/1250 : ℝ)) :
    R t < 0 := by
  have hD := D_neg_interval10 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos ht hsq) hD
  linarith


theorem R_pos_of_neg_sq_interval10 {t : ℝ}
    (ht : t < 0) (h1 : (8769/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1191/1250 : ℝ)) :
    0 < R t := by
  have hD := D_neg_interval10 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


theorem R_pos_of_pos_sq_interval11 {t : ℝ}
    (ht : 0 < t) (h1 : (9529/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    0 < R t := by
  have hD := D_pos_interval11 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : 0 < t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) := mul_pos (mul_pos ht hsq) hD
  linarith


theorem R_neg_of_neg_sq_interval11 {t : ℝ}
    (ht : t < 0) (h1 : (9529/10000 : ℝ) < t ^ 2) (h2 : t ^ 2 < (1 : ℝ)) :
    R t < 0 := by
  have hD := D_pos_interval11 (y := t ^ 2) h1 h2
  have hsq : (0:ℝ) < (t ^ 2 - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hc
    have : t ^ 2 = 1 := by linarith
    linarith
  rw [R_eq_D]
  have hprod : t * (t ^ 2 - 1) ^ 2 * D (t ^ 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hsq) hD
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval1 {u : ℝ} (ha : (-1 : ℝ) ≤ u) (hb : u ≤ (-7/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-1 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-7/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (618970019642690137449562112 * (u - (-1))^0 * ((-7/8) - u)^23 + 3559077612945468290334982144 * (u - (-1))^1 * ((-7/8) - u)^22 + 13457762223950051972829151232 * (u - (-1))^2 * ((-7/8) - u)^21 + 208748243587407056169452175360 * (u - (-1))^3 * ((-7/8) - u)^20 + 2082715348580608140940652052480 * (u - (-1))^4 * ((-7/8) - u)^19 + 11625257428202132371424346636288 * (u - (-1))^5 * ((-7/8) - u)^18 + 42664738559116334489118028333056 * (u - (-1))^6 * ((-7/8) - u)^17 + 112870067940438585976375096639488 * (u - (-1))^7 * ((-7/8) - u)^16 + 227051154128804921979030711828480 * (u - (-1))^8 * ((-7/8) - u)^15 + 359321026385890651681466236272640 * (u - (-1))^9 * ((-7/8) - u)^14 + 458143715713398562762812903391232 * (u - (-1))^10 * ((-7/8) - u)^13 + 479440115887477568256123175174144 * (u - (-1))^11 * ((-7/8) - u)^12 + 418532723859576566867139842015232 * (u - (-1))^12 * ((-7/8) - u)^11 + 309535442077431317461670811402240 * (u - (-1))^13 * ((-7/8) - u)^10 + 196767572824188916077099315363840 * (u - (-1))^14 * ((-7/8) - u)^9 + 108656157589278750176656446455808 * (u - (-1))^15 * ((-7/8) - u)^8 + 52215073596812337548759616454656 * (u - (-1))^16 * ((-7/8) - u)^7 + 21592146412755710584865075232768 * (u - (-1))^17 * ((-7/8) - u)^6 + 7492522291006210702067900088320 * (u - (-1))^18 * ((-7/8) - u)^5 + 2101390884000073146398867783680 * (u - (-1))^19 * ((-7/8) - u)^4 + 452962928791130593380025091072 * (u - (-1))^20 * ((-7/8) - u)^3 + 69848728842522952876582220544 * (u - (-1))^21 * ((-7/8) - u)^2 + 6820401299012548877799098472 * (u - (-1))^22 * ((-7/8) - u)^1 + 315728300529318506058034605 * (u - (-1))^23 * ((-7/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval2 {u : ℝ} (ha : (-7/8 : ℝ) ≤ u) (hb : u ≤ (-3/4 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-7/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (315728300529318506058034605 * (u - (-7/8))^0 * ((-3/4) - u)^23 + 7703100525336102400870493358 * (u - (-7/8))^1 * ((-3/4) - u)^22 + 89268111821641130384152908036 * (u - (-7/8))^2 * ((-3/4) - u)^21 + 651871444206622858180295467288 * (u - (-7/8))^3 * ((-3/4) - u)^20 + 3360847575233373591344379059120 * (u - (-7/8))^4 * ((-3/4) - u)^19 + 13005342972106044972596153458720 * (u - (-7/8))^5 * ((-3/4) - u)^18 + 39231526341301699334750984974272 * (u - (-7/8))^6 * ((-3/4) - u)^17 + 94633062789764215321230355365504 * (u - (-7/8))^7 * ((-3/4) - u)^16 + 185839136828493965925221687050752 * (u - (-7/8))^8 * ((-3/4) - u)^15 + 300989825138485708028878571228160 * (u - (-7/8))^9 * ((-3/4) - u)^14 + 405862643341123856414415299389440 * (u - (-7/8))^10 * ((-3/4) - u)^13 + 458698877470910521473795733843968 * (u - (-7/8))^11 * ((-3/4) - u)^12 + 436437402132497402842100194697216 * (u - (-7/8))^12 * ((-3/4) - u)^11 + 350417062507212154414013080158208 * (u - (-7/8))^13 * ((-3/4) - u)^10 + 237475538783608805855119333621760 * (u - (-7/8))^14 * ((-3/4) - u)^9 + 135540329464940696701664029900800 * (u - (-7/8))^15 * ((-3/4) - u)^8 + 64811442225426973764664338481152 * (u - (-7/8))^16 * ((-3/4) - u)^7 + 25721597336011048409555081232384 * (u - (-7/8))^17 * ((-3/4) - u)^6 + 8344652480377678874418634555392 * (u - (-7/8))^18 * ((-3/4) - u)^5 + 2160847440046822874072017797120 * (u - (-7/8))^19 * ((-3/4) - u)^4 + 430109168295324418444209684480 * (u - (-7/8))^20 * ((-3/4) - u)^3 + 61817333778473417350995509248 * (u - (-7/8))^21 * ((-3/4) - u)^2 + 5708367546807582309792874496 * (u - (-7/8))^22 * ((-3/4) - u)^1 + 254086040414477427291455488 * (u - (-7/8))^23 * ((-3/4) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval3 {u : ℝ} (ha : (-3/4 : ℝ) ≤ u) (hb : u ≤ (-5/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-5/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (254086040414477427291455488 * (u - (-3/4))^0 * ((-5/8) - u)^23 + 5979590312258379345614077952 * (u - (-3/4))^1 * ((-5/8) - u)^22 + 67784234618390952139061985280 * (u - (-3/4))^2 * ((-5/8) - u)^21 + 491578257742669245914327023616 * (u - (-3/4))^3 * ((-5/8) - u)^20 + 2554863111405264553145057935360 * (u - (-3/4))^4 * ((-5/8) - u)^19 + 10105393626568789828918811820032 * (u - (-3/4))^5 * ((-5/8) - u)^18 + 31543498913605465219739887730688 * (u - (-3/4))^6 * ((-5/8) - u)^17 + 79556743247326002522240591790080 * (u - (-3/4))^7 * ((-5/8) - u)^16 + 164730835294500888456942763966464 * (u - (-3/4))^8 * ((-5/8) - u)^15 + 283096928739410969317671039303680 * (u - (-3/4))^9 * ((-5/8) - u)^14 + 406743962675452759154157987708928 * (u - (-3/4))^10 * ((-5/8) - u)^13 + 490767749477139955974442487324672 * (u - (-3/4))^11 * ((-5/8) - u)^12 + 498321106965981618451656414392320 * (u - (-3/4))^12 * ((-5/8) - u)^11 + 425768450229499073386903368759296 * (u - (-3/4))^13 * ((-5/8) - u)^10 + 305388987845745553393288691706880 * (u - (-3/4))^14 * ((-5/8) - u)^9 + 183006862188875612590010545239552 * (u - (-3/4))^15 * ((-5/8) - u)^8 + 90920221841269757594288697187968 * (u - (-3/4))^16 * ((-5/8) - u)^7 + 37020113454883532124527605373760 * (u - (-3/4))^17 * ((-5/8) - u)^6 + 12148712979958200161316757759264 * (u - (-3/4))^18 * ((-5/8) - u)^5 + 3135164986056237614878134358160 * (u - (-3/4))^19 * ((-5/8) - u)^4 + 612844490954661074111571962008 * (u - (-3/4))^20 * ((-5/8) - u)^3 + 85336450993646471984848352012 * (u - (-3/4))^21 * ((-5/8) - u)^2 + 7546584760494715726119901630 * (u - (-3/4))^22 * ((-5/8) - u)^1 + 318775484720746588340848991 * (u - (-3/4))^23 * ((-5/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval4 {u : ℝ} (ha : (-5/8 : ℝ) ≤ u) (hb : u ≤ (-1/2 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-5/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (318775484720746588340848991 * (u - (-5/8))^0 * ((-1/2) - u)^23 + 7117087536659627337559151956 * (u - (-5/8))^1 * ((-1/2) - u)^22 + 75887512069274527436511859184 * (u - (-5/8))^2 * ((-1/2) - u)^21 + 514653199604911081930418220864 * (u - (-5/8))^3 * ((-1/2) - u)^20 + 2494190608473310008022168531200 * (u - (-5/8))^4 * ((-1/2) - u)^19 + 9200542700522208647570121698304 * (u - (-5/8))^5 * ((-1/2) - u)^18 + 26863114422894185060378175442944 * (u - (-5/8))^6 * ((-1/2) - u)^17 + 63723719580623998287096828051456 * (u - (-5/8))^7 * ((-1/2) - u)^16 + 125055700024616999411350980919296 * (u - (-5/8))^8 * ((-1/2) - u)^15 + 205605627662055982595764663091200 * (u - (-5/8))^9 * ((-1/2) - u)^14 + 285618890658214742083971596681216 * (u - (-5/8))^10 * ((-1/2) - u)^13 + 336987071751824148781639848165376 * (u - (-5/8))^11 * ((-1/2) - u)^12 + 338472360859086474593689638273024 * (u - (-5/8))^12 * ((-1/2) - u)^11 + 289318448643967220466953521987584 * (u - (-5/8))^13 * ((-1/2) - u)^10 + 209844539046895866212319127142400 * (u - (-5/8))^14 * ((-1/2) - u)^9 + 128414729684882002281767091830784 * (u - (-5/8))^15 * ((-1/2) - u)^8 + 65718014143584756994454316908544 * (u - (-5/8))^16 * ((-1/2) - u)^7 + 27768981726296729141953708425216 * (u - (-5/8))^17 * ((-1/2) - u)^6 + 9514505527351095829858076327936 * (u - (-5/8))^18 * ((-1/2) - u)^5 + 2575648187506576732865953792000 * (u - (-5/8))^19 * ((-1/2) - u)^4 + 529891374817427962536296185856 * (u - (-5/8))^20 * ((-1/2) - u)^3 + 77810528633607026603213193216 * (u - (-5/8))^21 * ((-1/2) - u)^2 + 7261287605027101489898717184 * (u - (-5/8))^22 * ((-1/2) - u)^1 + 323487639835860097610809344 * (u - (-5/8))^23 * ((-1/2) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval5 {u : ℝ} (ha : (-1/2 : ℝ) ≤ u) (hb : u ≤ (-3/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-3/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (323487639835860097610809344 * (u - (-1/2))^0 * ((-3/8) - u)^23 + 7619143827422463000198512640 * (u - (-1/2))^1 * ((-3/8) - u)^22 + 85683365526304979829808693248 * (u - (-1/2))^2 * ((-3/8) - u)^21 + 611893961943491241082190036992 * (u - (-1/2))^3 * ((-3/8) - u)^20 + 3113502765050128852060460810240 * (u - (-1/2))^4 * ((-3/8) - u)^19 + 12006743076639778756101538840576 * (u - (-1/2))^5 * ((-3/8) - u)^18 + 36443931135019946925455069675520 * (u - (-1/2))^6 * ((-3/8) - u)^17 + 89261924938159066267687921385472 * (u - (-1/2))^7 * ((-3/8) - u)^16 + 179452401721788456014204211560448 * (u - (-1/2))^8 * ((-3/8) - u)^15 + 299633565758413816210099871416320 * (u - (-1/2))^9 * ((-3/8) - u)^14 + 418842452185394534127284785250304 * (u - (-1/2))^10 * ((-3/8) - u)^13 + 492602389439155116791606783508480 * (u - (-1/2))^11 * ((-3/8) - u)^12 + 488652315030412287980866767945728 * (u - (-1/2))^12 * ((-3/8) - u)^11 + 408910277861394905324669812867072 * (u - (-1/2))^13 * ((-3/8) - u)^10 + 288033080541176511169212168273920 * (u - (-1/2))^14 * ((-3/8) - u)^9 + 169984439053152514472858470711296 * (u - (-1/2))^15 * ((-3/8) - u)^8 + 83406201470973527205357029867520 * (u - (-1/2))^16 * ((-3/8) - u)^7 + 33637308018172321423075250860032 * (u - (-1/2))^17 * ((-3/8) - u)^6 + 10964757907457667913859737218048 * (u - (-1/2))^18 * ((-3/8) - u)^5 + 2818570330208206932264878442240 * (u - (-1/2))^19 * ((-3/8) - u)^4 + 550290342548194159234443134784 * (u - (-1/2))^20 * ((-3/8) - u)^3 + 76729912802231703269681295760 * (u - (-1/2))^21 * ((-3/8) - u)^2 + 6810948542074146854174663828 * (u - (-1/2))^22 * ((-3/8) - u)^1 + 289407660597748085080605577 * (u - (-1/2))^23 * ((-3/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval6 {u : ℝ} (ha : (-3/8 : ℝ) ≤ u) (hb : u ≤ (-1/4 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-3/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (289407660597748085080605577 * (u - (-3/8))^0 * ((-1/4) - u)^23 + 6501803845422265059533192714 * (u - (-3/8))^1 * ((-1/4) - u)^22 + 69928729475890303787568931252 * (u - (-3/8))^2 * ((-1/4) - u)^21 + 479377277617920554256801725000 * (u - (-3/8))^3 * ((-1/4) - u)^20 + 2352474697290530760207781277680 * (u - (-3/8))^4 * ((-1/4) - u)^19 + 8798017041729819546908699543648 * (u - (-3/8))^5 * ((-1/4) - u)^18 + 26061497410004387285562981971136 * (u - (-3/8))^6 * ((-1/4) - u)^17 + 62724881051355170563560638851968 * (u - (-3/8))^7 * ((-1/4) - u)^16 + 124820162000915627505704531581440 * (u - (-3/8))^8 * ((-1/4) - u)^15 + 207847186831614629577866165642240 * (u - (-3/8))^9 * ((-1/4) - u)^14 + 291934890305812795144602251855872 * (u - (-3/8))^10 * ((-1/4) - u)^13 + 347534501598710154865197035147264 * (u - (-3/8))^11 * ((-1/4) - u)^12 + 351392264467633094949491779428352 * (u - (-3/8))^12 * ((-1/4) - u)^11 + 301650403649262432710208687226880 * (u - (-3/8))^13 * ((-1/4) - u)^10 + 219230985524050358733086259773440 * (u - (-3/8))^14 * ((-1/4) - u)^9 + 134156371863741826102926708768768 * (u - (-3/8))^15 * ((-1/4) - u)^8 + 68536996571260384599410809307136 * (u - (-3/8))^16 * ((-1/4) - u)^7 + 28870464127608909228387809230848 * (u - (-3/8))^17 * ((-1/4) - u)^6 + 9851544252542622769534558535680 * (u - (-3/8))^18 * ((-1/4) - u)^5 + 2654329891718233801162167418880 * (u - (-3/8))^19 * ((-1/4) - u)^4 + 543338815191750212632903155712 * (u - (-3/8))^20 * ((-1/4) - u)^3 + 79381987181761213621090648064 * (u - (-3/8))^21 * ((-1/4) - u)^2 + 7371875741511140443571617792 * (u - (-3/8))^22 * ((-1/4) - u)^1 + 326933193270722880151224320 * (u - (-3/8))^23 * ((-1/4) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval7 {u : ℝ} (ha : (-1/4 : ℝ) ≤ u) (hb : u ≤ (-1/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (-1/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (326933193270722880151224320 * (u - (-1/4))^0 * ((-1/8) - u)^23 + 7667051148942112043384700928 * (u - (-1/4))^1 * ((-1/8) - u)^22 + 85875846145242588816978477056 * (u - (-1/4))^2 * ((-1/8) - u)^21 + 611080943545528755575275388928 * (u - (-1/4))^3 * ((-1/8) - u)^20 + 3100032203906412132585316024320 * (u - (-1/4))^4 * ((-1/8) - u)^19 + 11926699566225269701077262663680 * (u - (-1/4))^5 * ((-1/8) - u)^18 + 36141593995876773839191492657152 * (u - (-1/4))^6 * ((-1/8) - u)^17 + 88441946853827054639979306614784 * (u - (-1/4))^7 * ((-1/8) - u)^16 + 177778078111576449892848695181312 * (u - (-1/4))^8 * ((-1/8) - u)^15 + 297014870823764368831434225909760 * (u - (-1/4))^9 * ((-1/8) - u)^14 + 415724887596106449896389594234880 * (u - (-1/4))^10 * ((-1/8) - u)^13 + 489900369887955658819051731263488 * (u - (-1/4))^11 * ((-1/8) - u)^12 + 487223465140361897627774023028736 * (u - (-1/4))^12 * ((-1/8) - u)^11 + 408978707549969098210596236187648 * (u - (-1/4))^13 * ((-1/8) - u)^10 + 289099489805529561130271243535360 * (u - (-1/4))^14 * ((-1/8) - u)^9 + 171273019814464124120087461301760 * (u - (-1/4))^15 * ((-1/8) - u)^8 + 84381035950408986940555411573632 * (u - (-1/4))^16 * ((-1/8) - u)^7 + 34172030582003080185513690598464 * (u - (-1/4))^17 * ((-1/8) - u)^6 + 11184798457439955232015751910752 * (u - (-1/4))^18 * ((-1/8) - u)^5 + 2886363409902448828532439194320 * (u - (-1/4))^19 * ((-1/8) - u)^4 + 565529924059266886935546558920 * (u - (-1/4))^20 * ((-1/8) - u)^3 + 79095840135383809466645452668 * (u - (-1/4))^21 * ((-1/8) - u)^2 + 7037899306805735397615821466 * (u - (-1/4))^22 * ((-1/8) - u)^1 + 299540970114611789571531003 * (u - (-1/4))^23 * ((-1/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval8 {u : ℝ} (ha : (-1/8 : ℝ) ≤ u) (hb : u ≤ (0 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (-1/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (0 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (299540970114611789571531003 * (u - (-1/8))^0 * ((0) - u)^23 + 6740985318466406922674604672 * (u - (-1/8))^1 * ((0) - u)^22 + 72563732391918583017938683200 * (u - (-1/8))^2 * ((0) - u)^21 + 497372866722173437915994669056 * (u - (-1/8))^3 * ((0) - u)^20 + 2437717347245711550960349122560 * (u - (-1/8))^4 * ((0) - u)^19 + 9094404314121035402711719739392 * (u - (-1/8))^5 * ((0) - u)^18 + 26840099227989570076987371552768 * (u - (-1/8))^6 * ((0) - u)^17 + 64283233144545328948402779586560 * (u - (-1/8))^7 * ((0) - u)^16 + 127155735385515857145672367079424 * (u - (-1/8))^8 * ((0) - u)^15 + 210271137635573453900299401953280 * (u - (-1/8))^9 * ((0) - u)^14 + 293084209391253921647158905274368 * (u - (-1/8))^10 * ((0) - u)^13 + 346079907686467350955571325960192 * (u - (-1/8))^11 * ((0) - u)^12 + 347031800353997468172193460387840 * (u - (-1/8))^12 * ((0) - u)^11 + 295483780450788093794180436852736 * (u - (-1/8))^13 * ((0) - u)^10 + 213088157541928778483949350420480 * (u - (-1/8))^14 * ((0) - u)^9 + 129472787630763884253357080051712 * (u - (-1/8))^15 * ((0) - u)^8 + 65731346137088331757610543874048 * (u - (-1/8))^16 * ((0) - u)^7 + 27543456991979322990141049405440 * (u - (-1/8))^17 * ((0) - u)^6 + 9359815697790708040086872653824 * (u - (-1/8))^18 * ((0) - u)^5 + 2514317695080477675463492239360 * (u - (-1/8))^19 * ((0) - u)^4 + 513743461414893080974876213248 * (u - (-1/8))^20 * ((0) - u)^3 + 75007437822752818054228344832 * (u - (-1/8))^21 * ((0) - u)^2 + 6968506604888778201890816000 * (u - (-1/8))^22 * ((0) - u)^1 + 309485009821345068724781056 * (u - (-1/8))^23 * ((0) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval9 {u : ℝ} (ha : (0 : ℝ) ≤ u) (hb : u ≤ (1/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (0 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (309485009821345068724781056 * (u - (0))^0 * ((1/8) - u)^23 + 7267803846893094959449112576 * (u - (0))^1 * ((1/8) - u)^22 + 81591977146847786720510869504 * (u - (0))^2 * ((1/8) - u)^21 + 582452443372311152448298287104 * (u - (0))^3 * ((1/8) - u)^20 + 2966661828855543491652380262400 * (u - (0))^4 * ((1/8) - u)^19 + 11467906493166172394953442852864 * (u - (0))^5 * ((1/8) - u)^18 + 34939709580891318314979897114624 * (u - (0))^6 * ((1/8) - u)^17 + 86013486968454654269111754817536 * (u - (0))^7 * ((1/8) - u)^16 + 174016878580322087800087517331456 * (u - (0))^8 * ((1/8) - u)^15 + 292727952809881174938458311884800 * (u - (0))^9 * ((1/8) - u)^14 + 412658774041745840997190290374656 * (u - (0))^10 * ((1/8) - u)^13 + 489863945864451727490335580880896 * (u - (0))^11 * ((1/8) - u)^12 + 490815838531981844706957715308544 * (u - (0))^12 * ((1/8) - u)^11 + 415058345101280013144211821953024 * (u - (0))^13 * ((1/8) - u)^10 + 295544972716236499522108260352000 * (u - (0))^14 * ((1/8) - u)^9 + 176333930825570114907772230303744 * (u - (0))^15 * ((1/8) - u)^8 + 87461599960997657078319519105024 * (u - (0))^16 * ((1/8) - u)^7 + 35643067344881071228133574967296 * (u - (0))^17 * ((1/8) - u)^6 + 11733317876835845032328595767296 * (u - (0))^18 * ((1/8) - u)^5 + 3043262176690309616155523379200 * (u - (0))^19 * ((1/8) - u)^4 + 598823038065030795507179831296 * (u - (0))^20 * ((1/8) - u)^3 + 84035682577682021756800531136 * (u - (0))^21 * ((1/8) - u)^2 + 7495325133315466238665323904 * (u - (0))^22 * ((1/8) - u)^1 + 319429049528078347878031109 * (u - (0))^23 * ((1/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval10 {u : ℝ} (ha : (1/8 : ℝ) ≤ u) (hb : u ≤ (1/4 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (1/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (319429049528078347878031109 * (u - (1/8))^0 * ((1/4) - u)^23 + 7198411144976137763724107110 * (u - (1/8))^1 * ((1/4) - u)^22 + 77503574834216795308093761668 * (u - (1/8))^2 * ((1/4) - u)^21 + 530665980727937346487627941432 * (u - (1/8))^3 * ((1/4) - u)^20 + 2594616114033572338583433307440 * (u - (1/8))^4 * ((1/4) - u)^19 + 9642923733516925203024563595936 * (u - (1/8))^5 * ((1/4) - u)^18 + 28311135990867561119607255921600 * (u - (1/8))^6 * ((1/4) - u)^17 + 67363797155133999086166887117952 * (u - (1/8))^7 * ((1/4) - u)^16 + 132216646396621847933357136081408 * (u - (1/8))^8 * ((1/4) - u)^15 + 216716620546280392292136418769920 * (u - (1/8))^9 * ((1/4) - u)^14 + 299163846942564836580774491039744 * (u - (1/8))^10 * ((1/4) - u)^13 + 349672281078087298034755018240000 * (u - (1/8))^11 * ((1/4) - u)^12 + 346995376330493536843477310005248 * (u - (1/8))^12 * ((1/4) - u)^11 + 292417666896427484894981132992512 * (u - (1/8))^13 * ((1/4) - u)^10 + 208801239528045584590973436395520 * (u - (1/8))^14 * ((1/4) - u)^9 + 125711588099509522160595902201856 * (u - (1/8))^15 * ((1/4) - u)^8 + 63302886251715931386742992076800 * (u - (1/8))^16 * ((1/4) - u)^7 + 26341572576993867465929453862912 * (u - (1/8))^17 * ((1/4) - u)^6 + 8901022624731610733963052843008 * (u - (1/8))^18 * ((1/4) - u)^5 + 2380947320029609034530556477440 * (u - (1/8))^19 * ((1/4) - u)^4 + 485114961241675477847899111424 * (u - (1/8))^20 * ((1/4) - u)^3 + 70723568824358015957760737280 * (u - (1/8))^21 * ((1/4) - u)^2 + 6569259302839761117955227648 * (u - (1/8))^22 * ((1/4) - u)^1 + 292036826371967257298337792 * (u - (1/8))^23 * ((1/4) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval11 {u : ℝ} (ha : (1/4 : ℝ) ≤ u) (hb : u ≤ (3/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (1/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (292036826371967257298337792 * (u - (1/4))^0 * ((3/8) - u)^23 + 6864434710270732717768310784 * (u - (1/4))^1 * ((3/8) - u)^22 + 77217427787839391153648566272 * (u - (1/4))^2 * ((3/8) - u)^21 + 552857089595454020790271344640 * (u - (1/4))^3 * ((3/8) - u)^20 + 2826649632217787365953705082880 * (u - (1/4))^4 * ((3/8) - u)^19 + 10976177938414257665505756971008 * (u - (1/4))^5 * ((3/8) - u)^18 + 33612702445261732076733137289216 * (u - (1/4))^6 * ((3/8) - u)^17 + 83207836534282601427311489384448 * (u - (1/4))^7 * ((3/8) - u)^16 + 169333294347344145950517888614400 * (u - (1/4))^8 * ((3/8) - u)^15 + 286585124827759594689321402531840 * (u - (1/4))^9 * ((3/8) - u)^14 + 406492150843271502081162040000512 * (u - (1/4))^10 * ((3/8) - u)^13 + 485503481750816100713037261840384 * (u - (1/4))^11 * ((3/8) - u)^12 + 489361244619739040797332006121472 * (u - (1/4))^12 * ((3/8) - u)^11 + 416207664186721139646768475371520 * (u - (1/4))^13 * ((3/8) - u)^10 + 297968923520195323844541496663040 * (u - (1/4))^14 * ((3/8) - u)^9 + 178669504210170344547740065801728 * (u - (1/4))^15 * ((3/8) - u)^8 + 89019952054187815463161659839616 * (u - (1/4))^16 * ((3/8) - u)^7 + 36421669162866254019557964548928 * (u - (1/4))^17 * ((3/8) - u)^6 + 12029705149227060888131615963040 * (u - (1/4))^18 * ((3/8) - u)^5 + 3128504826645490406908091224080 * (u - (1/4))^19 * ((3/8) - u)^4 + 616818627169283679166372775352 * (u - (1/4))^20 * ((3/8) - u)^3 + 86670685493710300987170283084 * (u - (1/4))^21 * ((3/8) - u)^2 + 7734506606359608101806735862 * (u - (1/4))^22 * ((3/8) - u)^1 + 329562359044942052368956535 * (u - (1/4))^23 * ((3/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval12 {u : ℝ} (ha : (3/8 : ℝ) ≤ u) (hb : u ≤ (1/2 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (3/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1/2 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (329562359044942052368956535 * (u - (3/8))^0 * ((1/2) - u)^23 + 7425361909707726307165264748 * (u - (3/8))^1 * ((1/2) - u)^22 + 79869502167368901505057918576 * (u - (3/8))^2 * ((1/2) - u)^21 + 545905562239010074188731365568 * (u - (3/8))^3 * ((1/2) - u)^20 + 2662409193727814234850994059520 * (u - (3/8))^4 * ((1/2) - u)^19 + 9862964283499212521180578288640 * (u - (3/8))^5 * ((1/2) - u)^18 + 28845858554698319882045695660032 * (u - (3/8))^6 * ((1/2) - u)^17 + 68338631634569458821365268824064 * (u - (3/8))^7 * ((1/2) - u)^16 + 133505227157933457580586126671872 * (u - (3/8))^8 * ((1/2) - u)^15 + 217783029810633442253195494031360 * (u - (3/8))^9 * ((1/2) - u)^14 + 299232276631139029466700914360320 * (u - (3/8))^10 * ((1/2) - u)^13 + 348243431188036907681662273323008 * (u - (3/8))^11 * ((1/2) - u)^12 + 344293356779294078870922257760256 * (u - (3/8))^12 * ((1/2) - u)^11 + 289300102307139400664085941977088 * (u - (3/8))^13 * ((1/2) - u)^10 + 206182544593396137212307790888960 * (u - (3/8))^14 * ((1/2) - u)^9 + 124037264489297516039240385822720 * (u - (3/8))^15 * ((1/2) - u)^8 + 62482908167383919759034377306112 * (u - (3/8))^16 * ((1/2) - u)^7 + 26039235437850694379665876844544 * (u - (3/8))^17 * ((1/2) - u)^6 + 8820979114317101678938776666112 * (u - (3/8))^18 * ((1/2) - u)^5 + 2367476758885892315055411691520 * (u - (3/8))^19 * ((1/2) - u)^4 + 484301942843712992340984463360 * (u - (3/8))^20 * ((1/2) - u)^3 + 70916049443295624944930521088 * (u - (3/8))^21 * ((1/2) - u)^2 + 6617166624359410161141415936 * (u - (3/8))^22 * ((1/2) - u)^1 + 295482379806830039838752768 * (u - (3/8))^23 * ((1/2) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval13 {u : ℝ} (ha : (1/2 : ℝ) ≤ u) (hb : u ≤ (5/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (1/2 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (5/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (295482379806830039838752768 * (u - (1/2))^0 * ((5/8) - u)^23 + 6975022846754771671441211392 * (u - (1/2))^1 * ((5/8) - u)^22 + 78788886335993578171526021120 * (u - (1/2))^2 * ((5/8) - u)^21 + 566304529969776270886878314496 * (u - (1/2))^3 * ((5/8) - u)^20 + 2905331336429444434249918709760 * (u - (1/2))^4 * ((5/8) - u)^19 + 11313216663605784605182239178752 * (u - (1/2))^5 * ((5/8) - u)^18 + 34714184846573912163167238094848 * (u - (1/2))^6 * ((5/8) - u)^17 + 86026818961958229032267981783040 * (u - (1/2))^7 * ((5/8) - u)^16 + 175074936526203969771677505552384 * (u - (1/2))^8 * ((5/8) - u)^15 + 295971571304914087210088535162880 * (u - (1/2))^9 * ((5/8) - u)^14 + 418824105848566714324417205239808 * (u - (1/2))^10 * ((5/8) - u)^13 + 498423385359362721068839402995712 * (u - (1/2))^11 * ((5/8) - u)^12 + 499908674466625046880889193103360 * (u - (1/2))^12 * ((5/8) - u)^11 + 422523663834319192707399130546176 * (u - (1/2))^13 * ((5/8) - u)^10 + 300210482689753970826642999214080 * (u - (1/2))^14 * ((5/8) - u)^9 + 178433966186468972642093616463872 * (u - (1/2))^15 * ((5/8) - u)^8 + 88021113524918987739625470640128 * (u - (1/2))^16 * ((5/8) - u)^7 + 35620052149976456244742771077120 * (u - (1/2))^17 * ((5/8) - u)^6 + 11627179490434671787470193808384 * (u - (1/2))^18 * ((5/8) - u)^5 + 2986788915462711159093703970560 * (u - (1/2))^19 * ((5/8) - u)^4 + 581542705182293151492756279488 * (u - (1/2))^20 * ((5/8) - u)^3 + 80711902900326077338227355152 * (u - (1/2))^21 * ((5/8) - u)^2 + 7119222915122245823780776620 * (u - (1/2))^22 * ((5/8) - u)^1 + 300194534921943549108713121 * (u - (1/2))^23 * ((5/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval14 {u : ℝ} (ha : (5/8 : ℝ) ≤ u) (hb : u ≤ (3/4 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (5/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (3/4 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (300194534921943549108713121 * (u - (5/8))^0 * ((3/4) - u)^23 + 6689725691287157435220026946 * (u - (5/8))^1 * ((3/4) - u)^22 + 71262963975954132789890862324 * (u - (5/8))^2 * ((3/4) - u)^21 + 483351413832543159311602538344 * (u - (5/8))^3 * ((3/4) - u)^20 + 2345814537879783552237738143600 * (u - (5/8))^4 * ((3/4) - u)^19 + 8679009210998680273723557747424 * (u - (5/8))^5 * ((3/4) - u)^18 + 25463053117987109180593341146304 * (u - (5/8))^6 * ((3/4) - u)^17 + 60824611264273228432433601503616 * (u - (5/8))^7 * ((3/4) - u)^16 + 120482804022210359463434052143616 * (u - (5/8))^8 * ((3/4) - u)^15 + 200427122506064400029118970598400 * (u - (5/8))^9 * ((3/4) - u)^14 + 282374104263034861404467358468096 * (u - (5/8))^10 * ((3/4) - u)^13 + 338574639252467577210872626876416 * (u - (5/8))^11 * ((3/4) - u)^12 + 346127996741309239688086553944064 * (u - (5/8))^12 * ((3/4) - u)^11 + 301398591817081175637212739518464 * (u - (5/8))^13 * ((3/4) - u)^10 + 222719181612398984104736623001600 * (u - (5/8))^14 * ((3/4) - u)^9 + 138758830916585083596501833416704 * (u - (5/8))^15 * ((3/4) - u)^8 + 72188089858216983504481706901504 * (u - (5/8))^16 * ((3/4) - u)^7 + 30939667659265176085381058789376 * (u - (5/8))^17 * ((3/4) - u)^6 + 10722328564388090606121503686656 * (u - (5/8))^18 * ((3/4) - u)^5 + 2926116412530756613970814566400 * (u - (5/8))^19 * ((3/4) - u)^4 + 604617647044534987508847476736 * (u - (5/8))^20 * ((3/4) - u)^3 + 88815180351209652635677229056 * (u - (5/8))^21 * ((3/4) - u)^2 + 8256720139523493815725850624 * (u - (5/8))^22 * ((3/4) - u)^1 + 364883979228212710158106624 * (u - (5/8))^23 * ((3/4) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval15 {u : ℝ} (ha : (3/4 : ℝ) ≤ u) (hb : u ≤ (7/8 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (3/4 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (7/8 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (364883979228212710158106624 * (u - (3/4))^0 * ((7/8) - u)^23 + 8527942904974290851547054080 * (u - (3/4))^1 * ((7/8) - u)^22 + 94782081191127187423743705088 * (u - (3/4))^2 * ((7/8) - u)^21 + 666086736491879814978964815872 * (u - (3/4))^3 * ((7/8) - u)^20 + 3320132083889198293043854704640 * (u - (3/4))^4 * ((7/8) - u)^19 + 12483069710579201560621680951296 * (u - (3/4))^5 * ((7/8) - u)^18 + 36761569236859592895565865287680 * (u - (3/4))^6 * ((7/8) - u)^17 + 86933390880116012262057960210432 * (u - (3/4))^7 * ((7/8) - u)^16 + 167949336746145275351780567482368 * (u - (3/4))^8 * ((7/8) - u)^15 + 268340571568201147567288328683520 * (u - (3/4))^9 * ((7/8) - u)^14 + 357725491985321780377357647069184 * (u - (3/4))^10 * ((7/8) - u)^13 + 400458344085951792820428846571520 * (u - (3/4))^11 * ((7/8) - u)^12 + 378196868747538674188733307424768 * (u - (3/4))^12 * ((7/8) - u)^11 + 302279911151410078376955427837952 * (u - (3/4))^13 * ((7/8) - u)^10 + 204826285213324245393529091077120 * (u - (3/4))^14 * ((7/8) - u)^9 + 117650529382592006128222910332416 * (u - (3/4))^15 * ((7/8) - u)^8 + 57111770315778770705491943326080 * (u - (3/4))^16 * ((7/8) - u)^7 + 23251640231568941970369961545792 * (u - (3/4))^17 * ((7/8) - u)^6 + 7822379218850835462444162047968 * (u - (3/4))^18 * ((7/8) - u)^5 + 2120131948702647575771493442640 * (u - (3/4))^19 * ((7/8) - u)^4 + 444324460580581375242879033064 * (u - (3/4))^20 * ((7/8) - u)^3 + 67331303147959474390586306300 * (u - (3/4))^21 * ((7/8) - u)^2 + 6533209926445770760469435218 * (u - (3/4))^22 * ((7/8) - u)^1 + 303241719113371631391527507 * (u - (3/4))^23 * ((7/8) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


set_option maxHeartbeats 6400000 in
theorem basis_le_interval16 {u : ℝ} (ha : (7/8 : ℝ) ≤ u) (hb : u ≤ (1 : ℝ)) :
    basis u ≤ 524288 / 514589420475 := by
  have ha' : (0:ℝ) ≤ u - (7/8 : ℝ) := by linarith
  have hb' : (0:ℝ) ≤ (1 : ℝ) - u := by linarith
  have hgoal : (0:ℝ) ≤ 524288 / 514589420475 - basis u := by
    have hid : (303241719113371631391527507 * (u - (7/8))^0 * ((1) - u)^23 + 7415909152769324283540830104 * (u - (7/8))^1 * ((1) - u)^22 + 86750686127077651898156993792 * (u - (7/8))^2 * ((1) - u)^21 + 643232975996073640043149409280 * (u - (7/8))^3 * ((1) - u)^20 + 3379588639935948020717004718080 * (u - (7/8))^4 * ((1) - u)^19 + 13335199899950669732972415418368 * (u - (7/8))^5 * ((1) - u)^18 + 40891020160114930720255871287296 * (u - (7/8))^6 * ((1) - u)^17 + 99529759508730648477962682236928 * (u - (7/8))^7 * ((1) - u)^16 + 194833508621807221876788150927360 * (u - (7/8))^8 * ((1) - u)^15 + 309048537527621037345308346941440 * (u - (7/8))^9 * ((1) - u)^14 + 398607112415102617329699915825152 * (u - (7/8))^10 * ((1) - u)^13 + 418363022358872628795389199253504 * (u - (7/8))^11 * ((1) - u)^12 + 357455630330971627406405866094592 * (u - (7/8))^12 * ((1) - u)^11 + 249998838779135372028557823836160 * (u - (7/8))^13 * ((1) - u)^10 + 146495083965919301740941426032640 * (u - (7/8))^14 * ((1) - u)^9 + 76438512082281050074413885554688 * (u - (7/8))^15 * ((1) - u)^8 + 38874765165104400050347202052096 * (u - (7/8))^16 * ((1) - u)^7 + 19818428013754306816002918187008 * (u - (7/8))^17 * ((1) - u)^6 + 9202464762754748063615968870400 * (u - (7/8))^18 * ((1) - u)^5 + 3398264175355413026175220449280 * (u - (7/8))^19 * ((1) - u)^4 + 887447661199797177253722324992 * (u - (7/8))^20 * ((1) - u)^3 + 143141652745650552801910063104 * (u - (7/8))^21 * ((1) - u)^2 + 10677232838836404871004946432 * (u - (7/8))^22 * ((1) - u)^1 + 0 * (u - (7/8))^23 * ((1) - u)^0) / 514589420475 = 524288/514589420475 - (u^23 - 253*u^21/45 + 1771*u^19/129 - 33649*u^17/1763 + 1144066*u^15/68757 - 8008462*u^13/848003 + 1144066*u^11/326155 - 163438*u^9/195693 + 245157*u^7/2022161 - 572033*u^5/58642669 + 572033*u^3/1583352063 - 52003*u/13194600525) := by
      ring
    unfold basis
    rw [← hid]
    apply div_nonneg _ (by norm_num)
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha' _)) (pow_nonneg hb' _)
  linarith


theorem basis_le {u : ℝ} (hu : |u| ≤ 1) : basis u ≤ 524288 / 514589420475 := by
  rw [abs_le] at hu
  by_cases h1 : u ≤ (-7/8 : ℝ)
  · exact basis_le_interval1 hu.1 h1
  · by_cases h2 : u ≤ (-3/4 : ℝ)
    · exact basis_le_interval2 (by linarith) h2
    · by_cases h3 : u ≤ (-5/8 : ℝ)
      · exact basis_le_interval3 (by linarith) h3
      · by_cases h4 : u ≤ (-1/2 : ℝ)
        · exact basis_le_interval4 (by linarith) h4
        · by_cases h5 : u ≤ (-3/8 : ℝ)
          · exact basis_le_interval5 (by linarith) h5
          · by_cases h6 : u ≤ (-1/4 : ℝ)
            · exact basis_le_interval6 (by linarith) h6
            · by_cases h7 : u ≤ (-1/8 : ℝ)
              · exact basis_le_interval7 (by linarith) h7
              · by_cases h8 : u ≤ (0 : ℝ)
                · exact basis_le_interval8 (by linarith) h8
                · by_cases h9 : u ≤ (1/8 : ℝ)
                  · exact basis_le_interval9 (by linarith) h9
                  · by_cases h10 : u ≤ (1/4 : ℝ)
                    · exact basis_le_interval10 (by linarith) h10
                    · by_cases h11 : u ≤ (3/8 : ℝ)
                      · exact basis_le_interval11 (by linarith) h11
                      · by_cases h12 : u ≤ (1/2 : ℝ)
                        · exact basis_le_interval12 (by linarith) h12
                        · by_cases h13 : u ≤ (5/8 : ℝ)
                          · exact basis_le_interval13 (by linarith) h13
                          · by_cases h14 : u ≤ (3/4 : ℝ)
                            · exact basis_le_interval14 (by linarith) h14
                            · by_cases h15 : u ≤ (7/8 : ℝ)
                              · exact basis_le_interval15 (by linarith) h15
                              · exact basis_le_interval16 (by linarith) hu.2

theorem basis_ge {u : ℝ} (hu : |u| ≤ 1) : -524288 / 514589420475 ≤ basis u := by
  have h := basis_le (u := -u) (by rwa [abs_neg])
  rw [basis_odd] at h
  linarith

theorem basis_abs_le {u : ℝ} (hu : |u| ≤ 1) : |basis u| ≤ 524288 / 514589420475 :=
  abs_le.mpr ⟨by linarith [basis_ge hu], basis_le hu⟩


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/48*y^24 - 23/180*y^22 + 1771/5160*y^20 - 33649/63468*y^18 + 572033/1100112*y^16 - 572033/1696006*y^14 + 572033/3913860*y^12 - 81719/1956930*y^10 + 245157/32354576*y^8 - 572033/703712028*y^6 + 572033/12666816504*y^4 - 52003/52778402100*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 24).div_const (48)).add ((((hasDerivAt_id x).pow 22).const_mul (-23)).div_const (180))).add ((((hasDerivAt_id x).pow 20).const_mul (1771)).div_const (5160))).add ((((hasDerivAt_id x).pow 18).const_mul (-33649)).div_const (63468))).add ((((hasDerivAt_id x).pow 16).const_mul (572033)).div_const (1100112))).add ((((hasDerivAt_id x).pow 14).const_mul (-572033)).div_const (1696006))).add ((((hasDerivAt_id x).pow 12).const_mul (572033)).div_const (3913860))).add ((((hasDerivAt_id x).pow 10).const_mul (-81719)).div_const (1956930))).add ((((hasDerivAt_id x).pow 8).const_mul (245157)).div_const (32354576))).add ((((hasDerivAt_id x).pow 6).const_mul (-572033)).div_const (703712028))).add ((((hasDerivAt_id x).pow 4).const_mul (572033)).div_const (12666816504))).add ((((hasDerivAt_id x).pow 2).const_mul (-52003)).div_const (52778402100)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/50*y^25 - 11/90*y^23 + 253/774*y^21 - 1771/3526*y^19 + 33649/68757*y^17 - 4004231/12720045*y^15 + 572033/4240015*y^13 - 7429/195693*y^11 + 81719/12132966*y^9 - 81719/117285338*y^7 + 572033/15833520630*y^5 - 52003/79167603150*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 25).div_const (50)).add ((((hasDerivAt_id x).pow 23).const_mul (-11)).div_const (90))).add ((((hasDerivAt_id x).pow 21).const_mul (253)).div_const (774))).add ((((hasDerivAt_id x).pow 19).const_mul (-1771)).div_const (3526))).add ((((hasDerivAt_id x).pow 17).const_mul (33649)).div_const (68757))).add ((((hasDerivAt_id x).pow 15).const_mul (-4004231)).div_const (12720045))).add ((((hasDerivAt_id x).pow 13).const_mul (572033)).div_const (4240015))).add ((((hasDerivAt_id x).pow 11).const_mul (-7429)).div_const (195693))).add ((((hasDerivAt_id x).pow 9).const_mul (81719)).div_const (12132966))).add ((((hasDerivAt_id x).pow 7).const_mul (-81719)).div_const (117285338))).add ((((hasDerivAt_id x).pow 5).const_mul (572033)).div_const (15833520630))).add ((((hasDerivAt_id x).pow 3).const_mul (-52003)).div_const (79167603150)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/52*y^26 - 253/2160*y^24 + 161/516*y^22 - 33649/70520*y^20 + 572033/1237626*y^18 - 4004231/13568048*y^16 + 81719/652310*y^14 - 81719/2348316*y^12 + 245157/40443220*y^10 - 572033/938282704*y^8 + 572033/19000224756*y^6 - 52003/105556804200*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 26).div_const (52)).add ((((hasDerivAt_id x).pow 24).const_mul (-253)).div_const (2160))).add ((((hasDerivAt_id x).pow 22).const_mul (161)).div_const (516))).add ((((hasDerivAt_id x).pow 20).const_mul (-33649)).div_const (70520))).add ((((hasDerivAt_id x).pow 18).const_mul (572033)).div_const (1237626))).add ((((hasDerivAt_id x).pow 16).const_mul (-4004231)).div_const (13568048))).add ((((hasDerivAt_id x).pow 14).const_mul (81719)).div_const (652310))).add ((((hasDerivAt_id x).pow 12).const_mul (-81719)).div_const (2348316))).add ((((hasDerivAt_id x).pow 10).const_mul (245157)).div_const (40443220))).add ((((hasDerivAt_id x).pow 8).const_mul (-572033)).div_const (938282704))).add ((((hasDerivAt_id x).pow 6).const_mul (572033)).div_const (19000224756))).add ((((hasDerivAt_id x).pow 4).const_mul (-52003)).div_const (105556804200)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/54*y^27 - 253/2250*y^25 + 77/258*y^23 - 4807/10578*y^21 + 30107/68757*y^19 - 235543/848003*y^17 + 572033/4892325*y^15 - 81719/2544009*y^13 + 22287/4044322*y^11 - 572033/1055568042*y^9 + 81719/3166704126*y^7 - 52003/131946005250*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 27).div_const (54)).add ((((hasDerivAt_id x).pow 25).const_mul (-253)).div_const (2250))).add ((((hasDerivAt_id x).pow 23).const_mul (77)).div_const (258))).add ((((hasDerivAt_id x).pow 21).const_mul (-4807)).div_const (10578))).add ((((hasDerivAt_id x).pow 19).const_mul (30107)).div_const (68757))).add ((((hasDerivAt_id x).pow 17).const_mul (-235543)).div_const (848003))).add ((((hasDerivAt_id x).pow 15).const_mul (572033)).div_const (4892325))).add ((((hasDerivAt_id x).pow 13).const_mul (-81719)).div_const (2544009))).add ((((hasDerivAt_id x).pow 11).const_mul (22287)).div_const (4044322))).add ((((hasDerivAt_id x).pow 9).const_mul (-572033)).div_const (1055568042))).add ((((hasDerivAt_id x).pow 7).const_mul (81719)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 5).const_mul (-52003)).div_const (131946005250)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 253/2340*y^26 + 1771/6192*y^24 - 3059/7052*y^22 + 572033/1375140*y^20 - 4004231/15264054*y^18 + 572033/5218480*y^16 - 81719/2739702*y^14 + 81719/16177288*y^12 - 572033/1172853380*y^10 + 572033/25333633008*y^8 - 52003/158335206300*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-253)).div_const (2340))).add ((((hasDerivAt_id x).pow 24).const_mul (1771)).div_const (6192))).add ((((hasDerivAt_id x).pow 22).const_mul (-3059)).div_const (7052))).add ((((hasDerivAt_id x).pow 20).const_mul (572033)).div_const (1375140))).add ((((hasDerivAt_id x).pow 18).const_mul (-4004231)).div_const (15264054))).add ((((hasDerivAt_id x).pow 16).const_mul (572033)).div_const (5218480))).add ((((hasDerivAt_id x).pow 14).const_mul (-81719)).div_const (2739702))).add ((((hasDerivAt_id x).pow 12).const_mul (81719)).div_const (16177288))).add ((((hasDerivAt_id x).pow 10).const_mul (-572033)).div_const (1172853380))).add ((((hasDerivAt_id x).pow 8).const_mul (572033)).div_const (25333633008))).add ((((hasDerivAt_id x).pow 6).const_mul (-52003)).div_const (158335206300)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 253/2430*y^27 + 1771/6450*y^25 - 1463/3526*y^23 + 81719/206271*y^21 - 210749/848003*y^19 + 33649/326155*y^17 - 81719/2935395*y^15 + 245157/52576186*y^13 - 52003/117285338*y^11 + 572033/28500337134*y^9 - 7429/26389201050*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-253)).div_const (2430))).add ((((hasDerivAt_id x).pow 25).const_mul (1771)).div_const (6450))).add ((((hasDerivAt_id x).pow 23).const_mul (-1463)).div_const (3526))).add ((((hasDerivAt_id x).pow 21).const_mul (81719)).div_const (206271))).add ((((hasDerivAt_id x).pow 19).const_mul (-210749)).div_const (848003))).add ((((hasDerivAt_id x).pow 17).const_mul (33649)).div_const (326155))).add ((((hasDerivAt_id x).pow 15).const_mul (-81719)).div_const (2935395))).add ((((hasDerivAt_id x).pow 13).const_mul (245157)).div_const (52576186))).add ((((hasDerivAt_id x).pow 11).const_mul (-52003)).div_const (117285338))).add ((((hasDerivAt_id x).pow 9).const_mul (572033)).div_const (28500337134))).add ((((hasDerivAt_id x).pow 7).const_mul (-7429)).div_const (26389201050)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 253/2520*y^28 + 1771/6708*y^26 - 33649/84624*y^24 + 52003/137514*y^22 - 4004231/16960060*y^20 + 572033/5870790*y^18 - 81719/3131088*y^16 + 245157/56620508*y^14 - 572033/1407424056*y^12 + 572033/31667041260*y^10 - 52003/211113608400*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-253)).div_const (2520))).add ((((hasDerivAt_id x).pow 26).const_mul (1771)).div_const (6708))).add ((((hasDerivAt_id x).pow 24).const_mul (-33649)).div_const (84624))).add ((((hasDerivAt_id x).pow 22).const_mul (52003)).div_const (137514))).add ((((hasDerivAt_id x).pow 20).const_mul (-4004231)).div_const (16960060))).add ((((hasDerivAt_id x).pow 18).const_mul (572033)).div_const (5870790))).add ((((hasDerivAt_id x).pow 16).const_mul (-81719)).div_const (3131088))).add ((((hasDerivAt_id x).pow 14).const_mul (245157)).div_const (56620508))).add ((((hasDerivAt_id x).pow 12).const_mul (-572033)).div_const (1407424056))).add ((((hasDerivAt_id x).pow 10).const_mul (572033)).div_const (31667041260))).add ((((hasDerivAt_id x).pow 8).const_mul (-52003)).div_const (211113608400)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 253/2610*y^29 + 1771/6966*y^27 - 33649/88150*y^25 + 24871/68757*y^23 - 572033/2544009*y^21 + 30107/326155*y^19 - 4807/195693*y^17 + 81719/20221610*y^15 - 572033/1524709394*y^13 + 52003/3166704126*y^11 - 52003/237502809450*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-253)).div_const (2610))).add ((((hasDerivAt_id x).pow 27).const_mul (1771)).div_const (6966))).add ((((hasDerivAt_id x).pow 25).const_mul (-33649)).div_const (88150))).add ((((hasDerivAt_id x).pow 23).const_mul (24871)).div_const (68757))).add ((((hasDerivAt_id x).pow 21).const_mul (-572033)).div_const (2544009))).add ((((hasDerivAt_id x).pow 19).const_mul (30107)).div_const (326155))).add ((((hasDerivAt_id x).pow 17).const_mul (-4807)).div_const (195693))).add ((((hasDerivAt_id x).pow 15).const_mul (81719)).div_const (20221610))).add ((((hasDerivAt_id x).pow 13).const_mul (-572033)).div_const (1524709394))).add ((((hasDerivAt_id x).pow 11).const_mul (52003)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 9).const_mul (-52003)).div_const (237502809450)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 253/2700*y^30 + 253/1032*y^28 - 33649/91676*y^26 + 572033/1650168*y^24 - 364021/1696006*y^22 + 572033/6523100*y^20 - 81719/3522474*y^18 + 245157/64709152*y^16 - 81719/234570676*y^14 + 572033/38000449512*y^12 - 52003/263892010500*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-253)).div_const (2700))).add ((((hasDerivAt_id x).pow 28).const_mul (253)).div_const (1032))).add ((((hasDerivAt_id x).pow 26).const_mul (-33649)).div_const (91676))).add ((((hasDerivAt_id x).pow 24).const_mul (572033)).div_const (1650168))).add ((((hasDerivAt_id x).pow 22).const_mul (-364021)).div_const (1696006))).add ((((hasDerivAt_id x).pow 20).const_mul (572033)).div_const (6523100))).add ((((hasDerivAt_id x).pow 18).const_mul (-81719)).div_const (3522474))).add ((((hasDerivAt_id x).pow 16).const_mul (245157)).div_const (64709152))).add ((((hasDerivAt_id x).pow 14).const_mul (-81719)).div_const (234570676))).add ((((hasDerivAt_id x).pow 12).const_mul (572033)).div_const (38000449512))).add ((((hasDerivAt_id x).pow 10).const_mul (-52003)).div_const (263892010500)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 253/2790*y^31 + 1771/7482*y^29 - 33649/95202*y^27 + 572033/1718925*y^25 - 174097/848003*y^23 + 81719/978465*y^21 - 4301/195693*y^19 + 14421/4044322*y^17 - 572033/1759280070*y^15 + 572033/41167153638*y^13 - 52003/290281211550*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-253)).div_const (2790))).add ((((hasDerivAt_id x).pow 29).const_mul (1771)).div_const (7482))).add ((((hasDerivAt_id x).pow 27).const_mul (-33649)).div_const (95202))).add ((((hasDerivAt_id x).pow 25).const_mul (572033)).div_const (1718925))).add ((((hasDerivAt_id x).pow 23).const_mul (-174097)).div_const (848003))).add ((((hasDerivAt_id x).pow 21).const_mul (81719)).div_const (978465))).add ((((hasDerivAt_id x).pow 19).const_mul (-4301)).div_const (195693))).add ((((hasDerivAt_id x).pow 17).const_mul (14421)).div_const (4044322))).add ((((hasDerivAt_id x).pow 15).const_mul (-572033)).div_const (1759280070))).add ((((hasDerivAt_id x).pow 13).const_mul (572033)).div_const (41167153638))).add ((((hasDerivAt_id x).pow 11).const_mul (-52003)).div_const (290281211550)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 253/2880*y^32 + 1771/7740*y^30 - 4807/14104*y^28 + 572033/1787682*y^26 - 4004231/20352072*y^24 + 52003/652310*y^22 - 81719/3913860*y^20 + 81719/24265932*y^18 - 572033/1876565408*y^16 + 81719/6333408252*y^14 - 52003/316670412600*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-253)).div_const (2880))).add ((((hasDerivAt_id x).pow 30).const_mul (1771)).div_const (7740))).add ((((hasDerivAt_id x).pow 28).const_mul (-4807)).div_const (14104))).add ((((hasDerivAt_id x).pow 26).const_mul (572033)).div_const (1787682))).add ((((hasDerivAt_id x).pow 24).const_mul (-4004231)).div_const (20352072))).add ((((hasDerivAt_id x).pow 22).const_mul (52003)).div_const (652310))).add ((((hasDerivAt_id x).pow 20).const_mul (-81719)).div_const (3913860))).add ((((hasDerivAt_id x).pow 18).const_mul (81719)).div_const (24265932))).add ((((hasDerivAt_id x).pow 16).const_mul (-572033)).div_const (1876565408))).add ((((hasDerivAt_id x).pow 14).const_mul (81719)).div_const (6333408252))).add ((((hasDerivAt_id x).pow 12).const_mul (-52003)).div_const (316670412600)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 23/270*y^33 + 1771/7998*y^31 - 33649/102254*y^29 + 572033/1856439*y^27 - 4004231/21200075*y^25 + 24871/326155*y^23 - 81719/4109553*y^21 + 12903/4044322*y^19 - 33649/117285338*y^17 + 572033/47500561890*y^15 - 52003/343059613650*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-23)).div_const (270))).add ((((hasDerivAt_id x).pow 31).const_mul (1771)).div_const (7998))).add ((((hasDerivAt_id x).pow 29).const_mul (-33649)).div_const (102254))).add ((((hasDerivAt_id x).pow 27).const_mul (572033)).div_const (1856439))).add ((((hasDerivAt_id x).pow 25).const_mul (-4004231)).div_const (21200075))).add ((((hasDerivAt_id x).pow 23).const_mul (24871)).div_const (326155))).add ((((hasDerivAt_id x).pow 21).const_mul (-81719)).div_const (4109553))).add ((((hasDerivAt_id x).pow 19).const_mul (12903)).div_const (4044322))).add ((((hasDerivAt_id x).pow 17).const_mul (-33649)).div_const (117285338))).add ((((hasDerivAt_id x).pow 15).const_mul (572033)).div_const (47500561890))).add ((((hasDerivAt_id x).pow 13).const_mul (-52003)).div_const (343059613650)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 253/3060*y^34 + 1771/8256*y^32 - 33649/105780*y^30 + 81719/275028*y^28 - 4004231/22048078*y^26 + 572033/7827720*y^24 - 7429/391386*y^22 + 245157/80886440*y^20 - 572033/2111136084*y^18 + 572033/50667266016*y^16 - 7429/52778402100*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-253)).div_const (3060))).add ((((hasDerivAt_id x).pow 32).const_mul (1771)).div_const (8256))).add ((((hasDerivAt_id x).pow 30).const_mul (-33649)).div_const (105780))).add ((((hasDerivAt_id x).pow 28).const_mul (81719)).div_const (275028))).add ((((hasDerivAt_id x).pow 26).const_mul (-4004231)).div_const (22048078))).add ((((hasDerivAt_id x).pow 24).const_mul (572033)).div_const (7827720))).add ((((hasDerivAt_id x).pow 22).const_mul (-7429)).div_const (391386))).add ((((hasDerivAt_id x).pow 20).const_mul (245157)).div_const (80886440))).add ((((hasDerivAt_id x).pow 18).const_mul (-572033)).div_const (2111136084))).add ((((hasDerivAt_id x).pow 16).const_mul (572033)).div_const (50667266016))).add ((((hasDerivAt_id x).pow 14).const_mul (-7429)).div_const (52778402100)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 253/3150*y^35 + 161/774*y^33 - 33649/109306*y^31 + 572033/1993953*y^29 - 4004231/22896081*y^27 + 572033/8153875*y^25 - 3553/195693*y^23 + 81719/28310254*y^21 - 30107/117285338*y^19 + 33649/3166704126*y^17 - 52003/395838015750*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-253)).div_const (3150))).add ((((hasDerivAt_id x).pow 33).const_mul (161)).div_const (774))).add ((((hasDerivAt_id x).pow 31).const_mul (-33649)).div_const (109306))).add ((((hasDerivAt_id x).pow 29).const_mul (572033)).div_const (1993953))).add ((((hasDerivAt_id x).pow 27).const_mul (-4004231)).div_const (22896081))).add ((((hasDerivAt_id x).pow 25).const_mul (572033)).div_const (8153875))).add ((((hasDerivAt_id x).pow 23).const_mul (-3553)).div_const (195693))).add ((((hasDerivAt_id x).pow 21).const_mul (81719)).div_const (28310254))).add ((((hasDerivAt_id x).pow 19).const_mul (-30107)).div_const (117285338))).add ((((hasDerivAt_id x).pow 17).const_mul (33649)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 15).const_mul (-52003)).div_const (395838015750)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 253/3240*y^36 + 1771/8772*y^34 - 33649/112832*y^32 + 572033/2062710*y^30 - 572033/3392012*y^28 + 572033/8480030*y^26 - 81719/4696632*y^24 + 22287/8088644*y^22 - 572033/2345706760*y^20 + 572033/57000674268*y^18 - 52003/422227216800*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-253)).div_const (3240))).add ((((hasDerivAt_id x).pow 34).const_mul (1771)).div_const (8772))).add ((((hasDerivAt_id x).pow 32).const_mul (-33649)).div_const (112832))).add ((((hasDerivAt_id x).pow 30).const_mul (572033)).div_const (2062710))).add ((((hasDerivAt_id x).pow 28).const_mul (-572033)).div_const (3392012))).add ((((hasDerivAt_id x).pow 26).const_mul (572033)).div_const (8480030))).add ((((hasDerivAt_id x).pow 24).const_mul (-81719)).div_const (4696632))).add ((((hasDerivAt_id x).pow 22).const_mul (22287)).div_const (8088644))).add ((((hasDerivAt_id x).pow 20).const_mul (-572033)).div_const (2345706760))).add ((((hasDerivAt_id x).pow 18).const_mul (572033)).div_const (57000674268))).add ((((hasDerivAt_id x).pow 16).const_mul (-52003)).div_const (422227216800)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/78*y^39 - 253/3330*y^37 + 253/1290*y^35 - 3059/10578*y^33 + 572033/2131467*y^31 - 4004231/24592087*y^29 + 572033/8806185*y^27 - 81719/4892325*y^25 + 10659/4044322*y^23 - 81719/351856014*y^21 + 30107/3166704126*y^19 - 3059/26389201050*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 39).div_const (78)).add ((((hasDerivAt_id x).pow 37).const_mul (-253)).div_const (3330))).add ((((hasDerivAt_id x).pow 35).const_mul (253)).div_const (1290))).add ((((hasDerivAt_id x).pow 33).const_mul (-3059)).div_const (10578))).add ((((hasDerivAt_id x).pow 31).const_mul (572033)).div_const (2131467))).add ((((hasDerivAt_id x).pow 29).const_mul (-4004231)).div_const (24592087))).add ((((hasDerivAt_id x).pow 27).const_mul (572033)).div_const (8806185))).add ((((hasDerivAt_id x).pow 25).const_mul (-81719)).div_const (4892325))).add ((((hasDerivAt_id x).pow 23).const_mul (10659)).div_const (4044322))).add ((((hasDerivAt_id x).pow 21).const_mul (-81719)).div_const (351856014))).add ((((hasDerivAt_id x).pow 19).const_mul (30107)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 17).const_mul (-3059)).div_const (26389201050)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/80*y^40 - 253/3420*y^38 + 1771/9288*y^36 - 33649/119884*y^34 + 572033/2200224*y^32 - 4004231/25440090*y^30 + 81719/1304620*y^28 - 81719/5088018*y^26 + 81719/32354576*y^24 - 52003/234570676*y^22 + 572033/63334082520*y^20 - 52003/475005618900*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 40).div_const (80)).add ((((hasDerivAt_id x).pow 38).const_mul (-253)).div_const (3420))).add ((((hasDerivAt_id x).pow 36).const_mul (1771)).div_const (9288))).add ((((hasDerivAt_id x).pow 34).const_mul (-33649)).div_const (119884))).add ((((hasDerivAt_id x).pow 32).const_mul (572033)).div_const (2200224))).add ((((hasDerivAt_id x).pow 30).const_mul (-4004231)).div_const (25440090))).add ((((hasDerivAt_id x).pow 28).const_mul (81719)).div_const (1304620))).add ((((hasDerivAt_id x).pow 26).const_mul (-81719)).div_const (5088018))).add ((((hasDerivAt_id x).pow 24).const_mul (81719)).div_const (32354576))).add ((((hasDerivAt_id x).pow 22).const_mul (-52003)).div_const (234570676))).add ((((hasDerivAt_id x).pow 20).const_mul (572033)).div_const (63334082520))).add ((((hasDerivAt_id x).pow 18).const_mul (-52003)).div_const (475005618900)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/82*y^41 - 253/3510*y^39 + 1771/9546*y^37 - 4807/17630*y^35 + 52003/206271*y^33 - 4004231/26288093*y^31 + 572033/9458495*y^29 - 81719/5283711*y^27 + 245157/101108050*y^25 - 24871/117285338*y^23 + 81719/9500112378*y^21 - 2737/26389201050*y^19)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 41).div_const (82)).add ((((hasDerivAt_id x).pow 39).const_mul (-253)).div_const (3510))).add ((((hasDerivAt_id x).pow 37).const_mul (1771)).div_const (9546))).add ((((hasDerivAt_id x).pow 35).const_mul (-4807)).div_const (17630))).add ((((hasDerivAt_id x).pow 33).const_mul (52003)).div_const (206271))).add ((((hasDerivAt_id x).pow 31).const_mul (-4004231)).div_const (26288093))).add ((((hasDerivAt_id x).pow 29).const_mul (572033)).div_const (9458495))).add ((((hasDerivAt_id x).pow 27).const_mul (-81719)).div_const (5283711))).add ((((hasDerivAt_id x).pow 25).const_mul (245157)).div_const (101108050))).add ((((hasDerivAt_id x).pow 23).const_mul (-24871)).div_const (117285338))).add ((((hasDerivAt_id x).pow 21).const_mul (81719)).div_const (9500112378))).add ((((hasDerivAt_id x).pow 19).const_mul (-2737)).div_const (26389201050)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/84*y^42 - 253/3600*y^40 + 1771/9804*y^38 - 33649/126936*y^36 + 33649/137514*y^34 - 4004231/27136096*y^32 + 572033/9784650*y^30 - 81719/5479404*y^28 + 245157/105152372*y^26 - 572033/2814848112*y^24 + 52003/6333408252*y^22 - 52003/527784021000*y^20)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 42).div_const (84)).add ((((hasDerivAt_id x).pow 40).const_mul (-253)).div_const (3600))).add ((((hasDerivAt_id x).pow 38).const_mul (1771)).div_const (9804))).add ((((hasDerivAt_id x).pow 36).const_mul (-33649)).div_const (126936))).add ((((hasDerivAt_id x).pow 34).const_mul (33649)).div_const (137514))).add ((((hasDerivAt_id x).pow 32).const_mul (-4004231)).div_const (27136096))).add ((((hasDerivAt_id x).pow 30).const_mul (572033)).div_const (9784650))).add ((((hasDerivAt_id x).pow 28).const_mul (-81719)).div_const (5479404))).add ((((hasDerivAt_id x).pow 26).const_mul (245157)).div_const (105152372))).add ((((hasDerivAt_id x).pow 24).const_mul (-572033)).div_const (2814848112))).add ((((hasDerivAt_id x).pow 22).const_mul (52003)).div_const (6333408252))).add ((((hasDerivAt_id x).pow 20).const_mul (-52003)).div_const (527784021000)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/86*y^43 - 253/3690*y^41 + 1771/10062*y^39 - 33649/130462*y^37 + 81719/343785*y^35 - 364021/2544009*y^33 + 572033/10110805*y^31 - 81719/5675097*y^29 + 81719/36398898*y^27 - 572033/2932133450*y^25 + 24871/3166704126*y^23 - 7429/79167603150*y^21)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 43).div_const (86)).add ((((hasDerivAt_id x).pow 41).const_mul (-253)).div_const (3690))).add ((((hasDerivAt_id x).pow 39).const_mul (1771)).div_const (10062))).add ((((hasDerivAt_id x).pow 37).const_mul (-33649)).div_const (130462))).add ((((hasDerivAt_id x).pow 35).const_mul (81719)).div_const (343785))).add ((((hasDerivAt_id x).pow 33).const_mul (-364021)).div_const (2544009))).add ((((hasDerivAt_id x).pow 31).const_mul (572033)).div_const (10110805))).add ((((hasDerivAt_id x).pow 29).const_mul (-81719)).div_const (5675097))).add ((((hasDerivAt_id x).pow 27).const_mul (81719)).div_const (36398898))).add ((((hasDerivAt_id x).pow 25).const_mul (-572033)).div_const (2932133450))).add ((((hasDerivAt_id x).pow 23).const_mul (24871)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 21).const_mul (-7429)).div_const (79167603150)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/88*y^44 - 253/3780*y^42 + 1771/10320*y^40 - 1771/7052*y^38 + 572033/2475252*y^36 - 235543/1696006*y^34 + 572033/10436960*y^32 - 81719/5870790*y^30 + 245157/113241016*y^28 - 572033/3049418788*y^26 + 572033/76000899024*y^24 - 52003/580562423100*y^22)
      (x ^ 20 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 44).div_const (88)).add ((((hasDerivAt_id x).pow 42).const_mul (-253)).div_const (3780))).add ((((hasDerivAt_id x).pow 40).const_mul (1771)).div_const (10320))).add ((((hasDerivAt_id x).pow 38).const_mul (-1771)).div_const (7052))).add ((((hasDerivAt_id x).pow 36).const_mul (572033)).div_const (2475252))).add ((((hasDerivAt_id x).pow 34).const_mul (-235543)).div_const (1696006))).add ((((hasDerivAt_id x).pow 32).const_mul (572033)).div_const (10436960))).add ((((hasDerivAt_id x).pow 30).const_mul (-81719)).div_const (5870790))).add ((((hasDerivAt_id x).pow 28).const_mul (245157)).div_const (113241016))).add ((((hasDerivAt_id x).pow 26).const_mul (-572033)).div_const (3049418788))).add ((((hasDerivAt_id x).pow 24).const_mul (572033)).div_const (76000899024))).add ((((hasDerivAt_id x).pow 22).const_mul (-52003)).div_const (580562423100)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/90*y^45 - 253/3870*y^43 + 1771/10578*y^41 - 33649/137514*y^39 + 572033/2544009*y^37 - 572033/4240015*y^35 + 52003/978465*y^33 - 81719/6066483*y^31 + 245157/117285338*y^29 - 572033/3166704126*y^27 + 572033/79167603150*y^25 - 2261/26389201050*y^23)
      (x ^ 21 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 45).div_const (90)).add ((((hasDerivAt_id x).pow 43).const_mul (-253)).div_const (3870))).add ((((hasDerivAt_id x).pow 41).const_mul (1771)).div_const (10578))).add ((((hasDerivAt_id x).pow 39).const_mul (-33649)).div_const (137514))).add ((((hasDerivAt_id x).pow 37).const_mul (572033)).div_const (2544009))).add ((((hasDerivAt_id x).pow 35).const_mul (-572033)).div_const (4240015))).add ((((hasDerivAt_id x).pow 33).const_mul (52003)).div_const (978465))).add ((((hasDerivAt_id x).pow 31).const_mul (-81719)).div_const (6066483))).add ((((hasDerivAt_id x).pow 29).const_mul (245157)).div_const (117285338))).add ((((hasDerivAt_id x).pow 27).const_mul (-572033)).div_const (3166704126))).add ((((hasDerivAt_id x).pow 25).const_mul (572033)).div_const (79167603150))).add ((((hasDerivAt_id x).pow 23).const_mul (-2261)).div_const (26389201050)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment22 :
    ∫ u in (-1)..(1 : ℝ), u ^ 22 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/92*y^46 - 23/360*y^44 + 253/1548*y^42 - 33649/141040*y^40 + 30107/137514*y^38 - 4004231/30528108*y^36 + 33649/652310*y^34 - 81719/6262176*y^32 + 81719/40443220*y^30 - 81719/469141352*y^28 + 572033/82334307276*y^26 - 52003/633340825200*y^24)
      (x ^ 22 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 46).div_const (92)).add ((((hasDerivAt_id x).pow 44).const_mul (-23)).div_const (360))).add ((((hasDerivAt_id x).pow 42).const_mul (253)).div_const (1548))).add ((((hasDerivAt_id x).pow 40).const_mul (-33649)).div_const (141040))).add ((((hasDerivAt_id x).pow 38).const_mul (30107)).div_const (137514))).add ((((hasDerivAt_id x).pow 36).const_mul (-4004231)).div_const (30528108))).add ((((hasDerivAt_id x).pow 34).const_mul (33649)).div_const (652310))).add ((((hasDerivAt_id x).pow 32).const_mul (-81719)).div_const (6262176))).add ((((hasDerivAt_id x).pow 30).const_mul (81719)).div_const (40443220))).add ((((hasDerivAt_id x).pow 28).const_mul (-81719)).div_const (469141352))).add ((((hasDerivAt_id x).pow 26).const_mul (572033)).div_const (82334307276))).add ((((hasDerivAt_id x).pow 24).const_mul (-52003)).div_const (633340825200)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment23 :
    ∫ u in (-1)..(1 : ℝ), u ^ 23 * (basis u / 2) = 274877906944/12445706768245428413604375 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/94*y^47 - 253/4050*y^45 + 1771/11094*y^43 - 33649/144566*y^41 + 572033/2681523*y^39 - 4004231/31376111*y^37 + 81719/1630775*y^35 - 7429/587079*y^33 + 245157/125373982*y^31 - 572033/3401274802*y^29 + 572033/85501011402*y^27 - 52003/659730026250*y^25)
      (x ^ 23 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 47).div_const (94)).add ((((hasDerivAt_id x).pow 45).const_mul (-253)).div_const (4050))).add ((((hasDerivAt_id x).pow 43).const_mul (1771)).div_const (11094))).add ((((hasDerivAt_id x).pow 41).const_mul (-33649)).div_const (144566))).add ((((hasDerivAt_id x).pow 39).const_mul (572033)).div_const (2681523))).add ((((hasDerivAt_id x).pow 37).const_mul (-4004231)).div_const (31376111))).add ((((hasDerivAt_id x).pow 35).const_mul (81719)).div_const (1630775))).add ((((hasDerivAt_id x).pow 33).const_mul (-7429)).div_const (587079))).add ((((hasDerivAt_id x).pow 31).const_mul (245157)).div_const (125373982))).add ((((hasDerivAt_id x).pow 29).const_mul (-572033)).div_const (3401274802))).add ((((hasDerivAt_id x).pow 27).const_mul (572033)).div_const (85501011402))).add ((((hasDerivAt_id x).pow 25).const_mul (-52003)).div_const (659730026250)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment24 :
    ∫ u in (-1)..(1 : ℝ), u ^ 24 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/96*y^48 - 11/180*y^46 + 161/1032*y^44 - 4807/21156*y^42 + 572033/2750280*y^40 - 210749/1696006*y^38 + 572033/11741580*y^36 - 4807/391386*y^34 + 245157/129418304*y^32 - 572033/3518560140*y^30 + 81719/12666816504*y^28 - 52003/686119227300*y^26)
      (x ^ 24 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((hasDerivAt_id x).pow 48).div_const (96)).add ((((hasDerivAt_id x).pow 46).const_mul (-11)).div_const (180))).add ((((hasDerivAt_id x).pow 44).const_mul (161)).div_const (1032))).add ((((hasDerivAt_id x).pow 42).const_mul (-4807)).div_const (21156))).add ((((hasDerivAt_id x).pow 40).const_mul (572033)).div_const (2750280))).add ((((hasDerivAt_id x).pow 38).const_mul (-210749)).div_const (1696006))).add ((((hasDerivAt_id x).pow 36).const_mul (572033)).div_const (11741580))).add ((((hasDerivAt_id x).pow 34).const_mul (-4807)).div_const (391386))).add ((((hasDerivAt_id x).pow 32).const_mul (245157)).div_const (129418304))).add ((((hasDerivAt_id x).pow 30).const_mul (-572033)).div_const (3518560140))).add ((((hasDerivAt_id x).pow 28).const_mul (81719)).div_const (12666816504))).add ((((hasDerivAt_id x).pow 26).const_mul (-52003)).div_const (686119227300)))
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


set_option maxHeartbeats 16000000 in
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


set_option maxHeartbeats 16000000 in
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


set_option maxHeartbeats 16000000 in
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


set_option maxHeartbeats 16000000 in
theorem moment20 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 20 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 20 * (basis u / 2))
      = fun u : ℝ => (1/3486784401*k^20) * (u ^ 0 * (basis u / 2)) + (-20/1162261467*k^19) * (u ^ 1 * (basis u / 2)) + (190/387420489*k^18) * (u ^ 2 * (basis u / 2)) + (-380/43046721*k^17) * (u ^ 3 * (basis u / 2)) + (1615/14348907*k^16) * (u ^ 4 * (basis u / 2)) + (-5168/4782969*k^15) * (u ^ 5 * (basis u / 2)) + (12920/1594323*k^14) * (u ^ 6 * (basis u / 2)) + (-25840/531441*k^13) * (u ^ 7 * (basis u / 2)) + (41990/177147*k^12) * (u ^ 8 * (basis u / 2)) + (-167960/177147*k^11) * (u ^ 9 * (basis u / 2)) + (184756/59049*k^10) * (u ^ 10 * (basis u / 2)) + (-167960/19683*k^9) * (u ^ 11 * (basis u / 2)) + (41990/2187*k^8) * (u ^ 12 * (basis u / 2)) + (-25840/729*k^7) * (u ^ 13 * (basis u / 2)) + (12920/243*k^6) * (u ^ 14 * (basis u / 2)) + (-5168/81*k^5) * (u ^ 15 * (basis u / 2)) + (1615/27*k^4) * (u ^ 16 * (basis u / 2)) + (-380/9*k^3) * (u ^ 17 * (basis u / 2)) + (190/9*k^2) * (u ^ 18 * (basis u / 2)) + (-20/3*k) * (u ^ 19 * (basis u / 2)) + (1) * (u ^ 20 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20]
  ring


set_option maxHeartbeats 16000000 in
theorem moment21 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 21 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 21 * (basis u / 2))
      = fun u : ℝ => (-1/10460353203*k^21) * (u ^ 0 * (basis u / 2)) + (7/1162261467*k^20) * (u ^ 1 * (basis u / 2)) + (-70/387420489*k^19) * (u ^ 2 * (basis u / 2)) + (1330/387420489*k^18) * (u ^ 3 * (basis u / 2)) + (-665/14348907*k^17) * (u ^ 4 * (basis u / 2)) + (2261/4782969*k^16) * (u ^ 5 * (basis u / 2)) + (-18088/4782969*k^15) * (u ^ 6 * (basis u / 2)) + (12920/531441*k^14) * (u ^ 7 * (basis u / 2)) + (-22610/177147*k^13) * (u ^ 8 * (basis u / 2)) + (293930/531441*k^12) * (u ^ 9 * (basis u / 2)) + (-117572/59049*k^11) * (u ^ 10 * (basis u / 2)) + (117572/19683*k^10) * (u ^ 11 * (basis u / 2)) + (-293930/19683*k^9) * (u ^ 12 * (basis u / 2)) + (22610/729*k^8) * (u ^ 13 * (basis u / 2)) + (-12920/243*k^7) * (u ^ 14 * (basis u / 2)) + (18088/243*k^6) * (u ^ 15 * (basis u / 2)) + (-2261/27*k^5) * (u ^ 16 * (basis u / 2)) + (665/9*k^4) * (u ^ 17 * (basis u / 2)) + (-1330/27*k^3) * (u ^ 18 * (basis u / 2)) + (70/3*k^2) * (u ^ 19 * (basis u / 2)) + (-7*k) * (u ^ 20 * (basis u / 2)) + (1) * (u ^ 21 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20, basis_moment21]
  ring


set_option maxHeartbeats 16000000 in
theorem moment22 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 22 * (basis u / 2) = 0 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 22 * (basis u / 2))
      = fun u : ℝ => (1/31381059609*k^22) * (u ^ 0 * (basis u / 2)) + (-22/10460353203*k^21) * (u ^ 1 * (basis u / 2)) + (77/1162261467*k^20) * (u ^ 2 * (basis u / 2)) + (-1540/1162261467*k^19) * (u ^ 3 * (basis u / 2)) + (7315/387420489*k^18) * (u ^ 4 * (basis u / 2)) + (-2926/14348907*k^17) * (u ^ 5 * (basis u / 2)) + (24871/14348907*k^16) * (u ^ 6 * (basis u / 2)) + (-56848/4782969*k^15) * (u ^ 7 * (basis u / 2)) + (35530/531441*k^14) * (u ^ 8 * (basis u / 2)) + (-497420/1594323*k^13) * (u ^ 9 * (basis u / 2)) + (646646/531441*k^12) * (u ^ 10 * (basis u / 2)) + (-235144/59049*k^11) * (u ^ 11 * (basis u / 2)) + (646646/59049*k^10) * (u ^ 12 * (basis u / 2)) + (-497420/19683*k^9) * (u ^ 13 * (basis u / 2)) + (35530/729*k^8) * (u ^ 14 * (basis u / 2)) + (-56848/729*k^7) * (u ^ 15 * (basis u / 2)) + (24871/243*k^6) * (u ^ 16 * (basis u / 2)) + (-2926/27*k^5) * (u ^ 17 * (basis u / 2)) + (7315/81*k^4) * (u ^ 18 * (basis u / 2)) + (-1540/27*k^3) * (u ^ 19 * (basis u / 2)) + (77/3*k^2) * (u ^ 20 * (basis u / 2)) + (-22/3*k) * (u ^ 21 * (basis u / 2)) + (1) * (u ^ 22 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20, basis_moment21, basis_moment22]
  ring


set_option maxHeartbeats 16000000 in
theorem moment23 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 23 * (basis u / 2) = 274877906944/12445706768245428413604375 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 23 * (basis u / 2))
      = fun u : ℝ => (-1/94143178827*k^23) * (u ^ 0 * (basis u / 2)) + (23/31381059609*k^22) * (u ^ 1 * (basis u / 2)) + (-253/10460353203*k^21) * (u ^ 2 * (basis u / 2)) + (1771/3486784401*k^20) * (u ^ 3 * (basis u / 2)) + (-8855/1162261467*k^19) * (u ^ 4 * (basis u / 2)) + (33649/387420489*k^18) * (u ^ 5 * (basis u / 2)) + (-33649/43046721*k^17) * (u ^ 6 * (basis u / 2)) + (81719/14348907*k^16) * (u ^ 7 * (basis u / 2)) + (-163438/4782969*k^15) * (u ^ 8 * (basis u / 2)) + (817190/4782969*k^14) * (u ^ 9 * (basis u / 2)) + (-1144066/1594323*k^13) * (u ^ 10 * (basis u / 2)) + (1352078/531441*k^12) * (u ^ 11 * (basis u / 2)) + (-1352078/177147*k^11) * (u ^ 12 * (basis u / 2)) + (1144066/59049*k^10) * (u ^ 13 * (basis u / 2)) + (-817190/19683*k^9) * (u ^ 14 * (basis u / 2)) + (163438/2187*k^8) * (u ^ 15 * (basis u / 2)) + (-81719/729*k^7) * (u ^ 16 * (basis u / 2)) + (33649/243*k^6) * (u ^ 17 * (basis u / 2)) + (-33649/243*k^5) * (u ^ 18 * (basis u / 2)) + (8855/81*k^4) * (u ^ 19 * (basis u / 2)) + (-1771/27*k^3) * (u ^ 20 * (basis u / 2)) + (253/9*k^2) * (u ^ 21 * (basis u / 2)) + (-23/3*k) * (u ^ 22 * (basis u / 2)) + (1) * (u ^ 23 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20, basis_moment21, basis_moment22, basis_moment23]
  ring


set_option maxHeartbeats 16000000 in
theorem moment24 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 24 * (basis u / 2) = -2199023255552*k/12445706768245428413604375 := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ 24 * (basis u / 2))
      = fun u : ℝ => (1/282429536481*k^24) * (u ^ 0 * (basis u / 2)) + (-8/31381059609*k^23) * (u ^ 1 * (basis u / 2)) + (92/10460353203*k^22) * (u ^ 2 * (basis u / 2)) + (-2024/10460353203*k^21) * (u ^ 3 * (basis u / 2)) + (3542/1162261467*k^20) * (u ^ 4 * (basis u / 2)) + (-14168/387420489*k^19) * (u ^ 5 * (basis u / 2)) + (134596/387420489*k^18) * (u ^ 6 * (basis u / 2)) + (-38456/14348907*k^17) * (u ^ 7 * (basis u / 2)) + (81719/4782969*k^16) * (u ^ 8 * (basis u / 2)) + (-1307504/14348907*k^15) * (u ^ 9 * (basis u / 2)) + (653752/1594323*k^14) * (u ^ 10 * (basis u / 2)) + (-832048/531441*k^13) * (u ^ 11 * (basis u / 2)) + (2704156/531441*k^12) * (u ^ 12 * (basis u / 2)) + (-832048/59049*k^11) * (u ^ 13 * (basis u / 2)) + (653752/19683*k^10) * (u ^ 14 * (basis u / 2)) + (-1307504/19683*k^9) * (u ^ 15 * (basis u / 2)) + (81719/729*k^8) * (u ^ 16 * (basis u / 2)) + (-38456/243*k^7) * (u ^ 17 * (basis u / 2)) + (134596/729*k^6) * (u ^ 18 * (basis u / 2)) + (-14168/81*k^5) * (u ^ 19 * (basis u / 2)) + (3542/27*k^4) * (u ^ 20 * (basis u / 2)) + (-2024/27*k^3) * (u ^ 21 * (basis u / 2)) + (92/3*k^2) * (u ^ 22 * (basis u / 2)) + (-8*k) * (u ^ 23 * (basis u / 2)) + (1) * (u ^ 24 * (basis u / 2)) := by
    ext u
    ring
  rw [hexp]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold basis; fun_prop) (by apply Continuous.intervalIntegrable; unfold basis; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, basis_moment0, basis_moment1, basis_moment2, basis_moment3, basis_moment4, basis_moment5, basis_moment6, basis_moment7, basis_moment8, basis_moment9, basis_moment10, basis_moment11, basis_moment12, basis_moment13, basis_moment14, basis_moment15, basis_moment16, basis_moment17, basis_moment18, basis_moment19, basis_moment20, basis_moment21, basis_moment22, basis_moment23, basis_moment24]
  ring


end

end TreviginticLegendreCap

#print axioms TreviginticLegendreCap.integral_basis_half
#print axioms TreviginticLegendreCap.integral_F
#print axioms TreviginticLegendreCap.R_pos_of_pos_sq_interval1
#print axioms TreviginticLegendreCap.R_pos_of_pos_sq_interval11
#print axioms TreviginticLegendreCap.basis_abs_le
#print axioms TreviginticLegendreCap.moment22
#print axioms TreviginticLegendreCap.moment23
#print axioms TreviginticLegendreCap.moment24
