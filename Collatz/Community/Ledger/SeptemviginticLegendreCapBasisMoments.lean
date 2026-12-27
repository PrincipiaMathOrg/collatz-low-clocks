import Mathlib
import Collatz.Community.Ledger.SeptemviginticLegendreCap

/-!
Septemvigintic Legendre cap basis moments (thinking-g), abstract closed forms.
Split from SeptemviginticLegendreCap.lean for the 900s check limit; no census/persistence/route identification claimed.
-/

namespace SeptemviginticLegendreCap

open intervalIntegral

noncomputable section

set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/56*y^28 - 27/212*y^26 + 2925/7208*y^24 - 67275/88298*y^22 + 2220075/2371432*y^20 - 937365/1185716*y^18 + 2812095/5998328*y^16 - 42181425/215190017*y^14 + 14060475/245931448*y^12 - 51555075/4549731788*y^10 + 92799135/63696245032*y^8 - 255645/2274865894*y^6 + 1278225/282083370856*y^4 - 294975/4090208877412*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 28).div_const (56)).add ((((hasDerivAt_id x).pow 26).const_mul (-27)).div_const (212))).add ((((hasDerivAt_id x).pow 24).const_mul (2925)).div_const (7208))).add ((((hasDerivAt_id x).pow 22).const_mul (-67275)).div_const (88298))).add ((((hasDerivAt_id x).pow 20).const_mul (2220075)).div_const (2371432))).add ((((hasDerivAt_id x).pow 18).const_mul (-937365)).div_const (1185716))).add ((((hasDerivAt_id x).pow 16).const_mul (2812095)).div_const (5998328))).add ((((hasDerivAt_id x).pow 14).const_mul (-42181425)).div_const (215190017))).add ((((hasDerivAt_id x).pow 12).const_mul (14060475)).div_const (245931448))).add ((((hasDerivAt_id x).pow 10).const_mul (-51555075)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 8).const_mul (92799135)).div_const (63696245032))).add ((((hasDerivAt_id x).pow 6).const_mul (-255645)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 4).const_mul (1278225)).div_const (282083370856))).add ((((hasDerivAt_id x).pow 2).const_mul (-294975)).div_const (4090208877412)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/58*y^29 - 13/106*y^27 + 351/901*y^25 - 32175/44149*y^23 + 3700125/4150006*y^21 - 444015/592858*y^19 + 5624190/12746447*y^17 - 5624190/30741431*y^15 + 3244725/61482862*y^13 - 23434125/2274865894*y^11 + 10311015/7962030629*y^9 - 766935/7962030629*y^7 + 255645/70520842714*y^5 - 98325/2045104438706*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 29).div_const (58)).add ((((hasDerivAt_id x).pow 27).const_mul (-13)).div_const (106))).add ((((hasDerivAt_id x).pow 25).const_mul (351)).div_const (901))).add ((((hasDerivAt_id x).pow 23).const_mul (-32175)).div_const (44149))).add ((((hasDerivAt_id x).pow 21).const_mul (3700125)).div_const (4150006))).add ((((hasDerivAt_id x).pow 19).const_mul (-444015)).div_const (592858))).add ((((hasDerivAt_id x).pow 17).const_mul (5624190)).div_const (12746447))).add ((((hasDerivAt_id x).pow 15).const_mul (-5624190)).div_const (30741431))).add ((((hasDerivAt_id x).pow 13).const_mul (3244725)).div_const (61482862))).add ((((hasDerivAt_id x).pow 11).const_mul (-23434125)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 9).const_mul (10311015)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 7).const_mul (-766935)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 5).const_mul (255645)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 3).const_mul (-98325)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/60*y^30 - 351/2968*y^28 + 675/1802*y^26 - 246675/353192*y^24 + 1009125/1185716*y^22 - 1687257/2371432*y^20 + 312455/749791*y^18 - 42181425/245931448*y^16 + 42181425/860760068*y^14 - 85925125/9099463576*y^12 + 18559827/15924061258*y^10 - 766935/9099463576*y^8 + 426075/141041685428*y^6 - 294975/8180417754824*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 30).div_const (60)).add ((((hasDerivAt_id x).pow 28).const_mul (-351)).div_const (2968))).add ((((hasDerivAt_id x).pow 26).const_mul (675)).div_const (1802))).add ((((hasDerivAt_id x).pow 24).const_mul (-246675)).div_const (353192))).add ((((hasDerivAt_id x).pow 22).const_mul (1009125)).div_const (1185716))).add ((((hasDerivAt_id x).pow 20).const_mul (-1687257)).div_const (2371432))).add ((((hasDerivAt_id x).pow 18).const_mul (312455)).div_const (749791))).add ((((hasDerivAt_id x).pow 16).const_mul (-42181425)).div_const (245931448))).add ((((hasDerivAt_id x).pow 14).const_mul (42181425)).div_const (860760068))).add ((((hasDerivAt_id x).pow 12).const_mul (-85925125)).div_const (9099463576))).add ((((hasDerivAt_id x).pow 10).const_mul (18559827)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 8).const_mul (-766935)).div_const (9099463576))).add ((((hasDerivAt_id x).pow 6).const_mul (426075)).div_const (141041685428))).add ((((hasDerivAt_id x).pow 4).const_mul (-294975)).div_const (8180417754824)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/62*y^31 - 351/3074*y^29 + 325/901*y^27 - 29601/44149*y^25 + 482625/592858*y^23 - 2812095/4150006*y^21 + 296010/749791*y^19 - 84362850/522604327*y^17 + 2812095/61482862*y^15 - 19828875/2274865894*y^13 + 8436285/7962030629*y^11 - 85215/1137432947*y^9 + 1278225/493645898998*y^7 - 58995/2045104438706*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 31).div_const (62)).add ((((hasDerivAt_id x).pow 29).const_mul (-351)).div_const (3074))).add ((((hasDerivAt_id x).pow 27).const_mul (325)).div_const (901))).add ((((hasDerivAt_id x).pow 25).const_mul (-29601)).div_const (44149))).add ((((hasDerivAt_id x).pow 23).const_mul (482625)).div_const (592858))).add ((((hasDerivAt_id x).pow 21).const_mul (-2812095)).div_const (4150006))).add ((((hasDerivAt_id x).pow 19).const_mul (296010)).div_const (749791))).add ((((hasDerivAt_id x).pow 17).const_mul (-84362850)).div_const (522604327))).add ((((hasDerivAt_id x).pow 15).const_mul (2812095)).div_const (61482862))).add ((((hasDerivAt_id x).pow 13).const_mul (-19828875)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 11).const_mul (8436285)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 9).const_mul (-85215)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 7).const_mul (1278225)).div_const (493645898998))).add ((((hasDerivAt_id x).pow 5).const_mul (-58995)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/64*y^32 - 117/1060*y^30 + 8775/25228*y^28 - 56925/88298*y^26 + 3700125/4742864*y^24 - 766935/1185716*y^22 + 562419/1499582*y^20 - 4686825/30741431*y^18 + 42181425/983725792*y^16 - 257775375/31848122516*y^14 + 30933045/31848122516*y^12 - 153387/2274865894*y^10 + 1278225/564166741712*y^8 - 98325/4090208877412*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 32).div_const (64)).add ((((hasDerivAt_id x).pow 30).const_mul (-117)).div_const (1060))).add ((((hasDerivAt_id x).pow 28).const_mul (8775)).div_const (25228))).add ((((hasDerivAt_id x).pow 26).const_mul (-56925)).div_const (88298))).add ((((hasDerivAt_id x).pow 24).const_mul (3700125)).div_const (4742864))).add ((((hasDerivAt_id x).pow 22).const_mul (-766935)).div_const (1185716))).add ((((hasDerivAt_id x).pow 20).const_mul (562419)).div_const (1499582))).add ((((hasDerivAt_id x).pow 18).const_mul (-4686825)).div_const (30741431))).add ((((hasDerivAt_id x).pow 16).const_mul (42181425)).div_const (983725792))).add ((((hasDerivAt_id x).pow 14).const_mul (-257775375)).div_const (31848122516))).add ((((hasDerivAt_id x).pow 12).const_mul (30933045)).div_const (31848122516))).add ((((hasDerivAt_id x).pow 10).const_mul (-153387)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 8).const_mul (1278225)).div_const (564166741712))).add ((((hasDerivAt_id x).pow 6).const_mul (-98325)).div_const (4090208877412)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/66*y^33 - 351/3286*y^31 + 8775/26129*y^29 - 82225/132447*y^27 + 444015/592858*y^25 - 366795/592858*y^23 + 1874730/5248537*y^21 - 4440150/30741431*y^19 + 42181425/1045208654*y^17 - 17185025/2274865894*y^15 + 7138395/7962030629*y^13 - 766935/12511762417*y^11 + 142025/70520842714*y^9 - 294975/14315731070942*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 33).div_const (66)).add ((((hasDerivAt_id x).pow 31).const_mul (-351)).div_const (3286))).add ((((hasDerivAt_id x).pow 29).const_mul (8775)).div_const (26129))).add ((((hasDerivAt_id x).pow 27).const_mul (-82225)).div_const (132447))).add ((((hasDerivAt_id x).pow 25).const_mul (444015)).div_const (592858))).add ((((hasDerivAt_id x).pow 23).const_mul (-366795)).div_const (592858))).add ((((hasDerivAt_id x).pow 21).const_mul (1874730)).div_const (5248537))).add ((((hasDerivAt_id x).pow 19).const_mul (-4440150)).div_const (30741431))).add ((((hasDerivAt_id x).pow 17).const_mul (42181425)).div_const (1045208654))).add ((((hasDerivAt_id x).pow 15).const_mul (-17185025)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 13).const_mul (7138395)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 11).const_mul (-766935)).div_const (12511762417))).add ((((hasDerivAt_id x).pow 9).const_mul (142025)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 7).const_mul (-294975)).div_const (14315731070942)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 351/3392*y^32 + 585/1802*y^30 - 740025/1236172*y^28 + 853875/1185716*y^26 - 2812095/4742864*y^24 + 255645/749791*y^22 - 8436285/61482862*y^20 + 4686825/122965724*y^18 - 257775375/36397854304*y^16 + 92799135/111468428806*y^14 - 255645/4549731788*y^12 + 255645/141041685428*y^10 - 294975/16360835509648*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-351)).div_const (3392))).add ((((hasDerivAt_id x).pow 30).const_mul (585)).div_const (1802))).add ((((hasDerivAt_id x).pow 28).const_mul (-740025)).div_const (1236172))).add ((((hasDerivAt_id x).pow 26).const_mul (853875)).div_const (1185716))).add ((((hasDerivAt_id x).pow 24).const_mul (-2812095)).div_const (4742864))).add ((((hasDerivAt_id x).pow 22).const_mul (255645)).div_const (749791))).add ((((hasDerivAt_id x).pow 20).const_mul (-8436285)).div_const (61482862))).add ((((hasDerivAt_id x).pow 18).const_mul (4686825)).div_const (122965724))).add ((((hasDerivAt_id x).pow 16).const_mul (-257775375)).div_const (36397854304))).add ((((hasDerivAt_id x).pow 14).const_mul (92799135)).div_const (111468428806))).add ((((hasDerivAt_id x).pow 12).const_mul (-255645)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 10).const_mul (255645)).div_const (141041685428))).add ((((hasDerivAt_id x).pow 8).const_mul (-294975)).div_const (16360835509648)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 117/1166*y^33 + 8775/27931*y^31 - 740025/1280321*y^29 + 411125/592858*y^27 - 1687257/2964290*y^25 + 244530/749791*y^23 - 28120950/215190017*y^21 + 2220075/61482862*y^19 - 257775375/38672720198*y^17 + 6186609/7962030629*y^15 - 58995/1137432947*y^13 + 1278225/775729269854*y^11 - 32775/2045104438706*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-117)).div_const (1166))).add ((((hasDerivAt_id x).pow 31).const_mul (8775)).div_const (27931))).add ((((hasDerivAt_id x).pow 29).const_mul (-740025)).div_const (1280321))).add ((((hasDerivAt_id x).pow 27).const_mul (411125)).div_const (592858))).add ((((hasDerivAt_id x).pow 25).const_mul (-1687257)).div_const (2964290))).add ((((hasDerivAt_id x).pow 23).const_mul (244530)).div_const (749791))).add ((((hasDerivAt_id x).pow 21).const_mul (-28120950)).div_const (215190017))).add ((((hasDerivAt_id x).pow 19).const_mul (2220075)).div_const (61482862))).add ((((hasDerivAt_id x).pow 17).const_mul (-257775375)).div_const (38672720198))).add ((((hasDerivAt_id x).pow 15).const_mul (6186609)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 13).const_mul (-58995)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 11).const_mul (1278225)).div_const (775729269854))).add ((((hasDerivAt_id x).pow 9).const_mul (-32775)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 351/3604*y^34 + 8775/28832*y^32 - 49335/88298*y^30 + 11100375/16600024*y^28 - 648945/1185716*y^26 + 937365/2999164*y^24 - 3834675/30741431*y^22 + 8436285/245931448*y^20 - 85925125/13649195364*y^18 + 92799135/127392490064*y^16 - 766935/15924061258*y^14 + 426075/282083370856*y^12 - 58995/4090208877412*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-351)).div_const (3604))).add ((((hasDerivAt_id x).pow 32).const_mul (8775)).div_const (28832))).add ((((hasDerivAt_id x).pow 30).const_mul (-49335)).div_const (88298))).add ((((hasDerivAt_id x).pow 28).const_mul (11100375)).div_const (16600024))).add ((((hasDerivAt_id x).pow 26).const_mul (-648945)).div_const (1185716))).add ((((hasDerivAt_id x).pow 24).const_mul (937365)).div_const (2999164))).add ((((hasDerivAt_id x).pow 22).const_mul (-3834675)).div_const (30741431))).add ((((hasDerivAt_id x).pow 20).const_mul (8436285)).div_const (245931448))).add ((((hasDerivAt_id x).pow 18).const_mul (-85925125)).div_const (13649195364))).add ((((hasDerivAt_id x).pow 16).const_mul (92799135)).div_const (127392490064))).add ((((hasDerivAt_id x).pow 14).const_mul (-766935)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 12).const_mul (426075)).div_const (282083370856))).add ((((hasDerivAt_id x).pow 10).const_mul (-58995)).div_const (4090208877412)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 351/3710*y^35 + 2925/9911*y^33 - 740025/1368619*y^31 + 11100375/17192882*y^29 - 312455/592858*y^27 + 1124838/3748955*y^25 - 3667950/30741431*y^23 + 14060475/430380034*y^21 - 13567125/2274865894*y^19 + 92799135/135354520693*y^17 - 51129/1137432947*y^15 + 98325/70520842714*y^13 - 294975/22496148825766*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-351)).div_const (3710))).add ((((hasDerivAt_id x).pow 33).const_mul (2925)).div_const (9911))).add ((((hasDerivAt_id x).pow 31).const_mul (-740025)).div_const (1368619))).add ((((hasDerivAt_id x).pow 29).const_mul (11100375)).div_const (17192882))).add ((((hasDerivAt_id x).pow 27).const_mul (-312455)).div_const (592858))).add ((((hasDerivAt_id x).pow 25).const_mul (1124838)).div_const (3748955))).add ((((hasDerivAt_id x).pow 23).const_mul (-3667950)).div_const (30741431))).add ((((hasDerivAt_id x).pow 21).const_mul (14060475)).div_const (430380034))).add ((((hasDerivAt_id x).pow 19).const_mul (-13567125)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 17).const_mul (92799135)).div_const (135354520693))).add ((((hasDerivAt_id x).pow 15).const_mul (-51129)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 13).const_mul (98325)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 11).const_mul (-294975)).div_const (22496148825766)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 39/424*y^36 + 8775/30634*y^34 - 740025/1412768*y^32 + 740025/1185716*y^30 - 8436285/16600024*y^28 + 216315/749791*y^26 - 14060475/122965724*y^24 + 3834675/122965724*y^22 - 51555075/9099463576*y^20 + 10311015/15924061258*y^18 - 766935/18198927152*y^16 + 1278225/987291797996*y^14 - 98325/8180417754824*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-39)).div_const (424))).add ((((hasDerivAt_id x).pow 34).const_mul (8775)).div_const (30634))).add ((((hasDerivAt_id x).pow 32).const_mul (-740025)).div_const (1412768))).add ((((hasDerivAt_id x).pow 30).const_mul (740025)).div_const (1185716))).add ((((hasDerivAt_id x).pow 28).const_mul (-8436285)).div_const (16600024))).add ((((hasDerivAt_id x).pow 26).const_mul (216315)).div_const (749791))).add ((((hasDerivAt_id x).pow 24).const_mul (-14060475)).div_const (122965724))).add ((((hasDerivAt_id x).pow 22).const_mul (3834675)).div_const (122965724))).add ((((hasDerivAt_id x).pow 20).const_mul (-51555075)).div_const (9099463576))).add ((((hasDerivAt_id x).pow 18).const_mul (10311015)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 16).const_mul (-766935)).div_const (18198927152))).add ((((hasDerivAt_id x).pow 14).const_mul (1278225)).div_const (987291797996))).add ((((hasDerivAt_id x).pow 12).const_mul (-98325)).div_const (8180417754824)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/78*y^39 - 351/3922*y^37 + 1755/6307*y^35 - 22425/44149*y^33 + 11100375/18378598*y^31 - 8436285/17192882*y^29 + 624910/2249373*y^27 - 3374514/30741431*y^25 + 1833975/61482862*y^23 - 85925125/15924061258*y^21 + 4884165/7962030629*y^19 - 766935/19336360099*y^17 + 85215/70520842714*y^15 - 294975/26586357703178*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 39).div_const (78)).add ((((hasDerivAt_id x).pow 37).const_mul (-351)).div_const (3922))).add ((((hasDerivAt_id x).pow 35).const_mul (1755)).div_const (6307))).add ((((hasDerivAt_id x).pow 33).const_mul (-22425)).div_const (44149))).add ((((hasDerivAt_id x).pow 31).const_mul (11100375)).div_const (18378598))).add ((((hasDerivAt_id x).pow 29).const_mul (-8436285)).div_const (17192882))).add ((((hasDerivAt_id x).pow 27).const_mul (624910)).div_const (2249373))).add ((((hasDerivAt_id x).pow 25).const_mul (-3374514)).div_const (30741431))).add ((((hasDerivAt_id x).pow 23).const_mul (1833975)).div_const (61482862))).add ((((hasDerivAt_id x).pow 21).const_mul (-85925125)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 19).const_mul (4884165)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 17).const_mul (-766935)).div_const (19336360099))).add ((((hasDerivAt_id x).pow 15).const_mul (85215)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 13).const_mul (-294975)).div_const (26586357703178)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/80*y^40 - 351/4028*y^38 + 975/3604*y^36 - 740025/1501066*y^34 + 11100375/18971456*y^32 - 562419/1185716*y^30 + 2812095/10497074*y^28 - 3244725/30741431*y^26 + 14060475/491862896*y^24 - 23434125/4549731788*y^22 + 18559827/31848122516*y^20 - 85215/2274865894*y^18 + 1278225/1128333483424*y^16 - 294975/28631462141884*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 40).div_const (80)).add ((((hasDerivAt_id x).pow 38).const_mul (-351)).div_const (4028))).add ((((hasDerivAt_id x).pow 36).const_mul (975)).div_const (3604))).add ((((hasDerivAt_id x).pow 34).const_mul (-740025)).div_const (1501066))).add ((((hasDerivAt_id x).pow 32).const_mul (11100375)).div_const (18971456))).add ((((hasDerivAt_id x).pow 30).const_mul (-562419)).div_const (1185716))).add ((((hasDerivAt_id x).pow 28).const_mul (2812095)).div_const (10497074))).add ((((hasDerivAt_id x).pow 26).const_mul (-3244725)).div_const (30741431))).add ((((hasDerivAt_id x).pow 24).const_mul (14060475)).div_const (491862896))).add ((((hasDerivAt_id x).pow 22).const_mul (-23434125)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 20).const_mul (18559827)).div_const (31848122516))).add ((((hasDerivAt_id x).pow 18).const_mul (-85215)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 16).const_mul (1278225)).div_const (1128333483424))).add ((((hasDerivAt_id x).pow 14).const_mul (-294975)).div_const (28631462141884)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/82*y^41 - 9/106*y^39 + 8775/33337*y^37 - 148005/309043*y^35 + 336375/592858*y^33 - 8436285/18378598*y^31 + 5624190/21743939*y^29 - 3124550/30741431*y^27 + 1687257/61482862*y^25 - 11207625/2274865894*y^23 + 30933045/55734214403*y^21 - 40365/1137432947*y^19 + 1278225/1198854326138*y^17 - 19665/2045104438706*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 41).div_const (82)).add ((((hasDerivAt_id x).pow 39).const_mul (-9)).div_const (106))).add ((((hasDerivAt_id x).pow 37).const_mul (8775)).div_const (33337))).add ((((hasDerivAt_id x).pow 35).const_mul (-148005)).div_const (309043))).add ((((hasDerivAt_id x).pow 33).const_mul (336375)).div_const (592858))).add ((((hasDerivAt_id x).pow 31).const_mul (-8436285)).div_const (18378598))).add ((((hasDerivAt_id x).pow 29).const_mul (5624190)).div_const (21743939))).add ((((hasDerivAt_id x).pow 27).const_mul (-3124550)).div_const (30741431))).add ((((hasDerivAt_id x).pow 25).const_mul (1687257)).div_const (61482862))).add ((((hasDerivAt_id x).pow 23).const_mul (-11207625)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 21).const_mul (30933045)).div_const (55734214403))).add ((((hasDerivAt_id x).pow 19).const_mul (-40365)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 17).const_mul (1278225)).div_const (1198854326138))).add ((((hasDerivAt_id x).pow 15).const_mul (-19665)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/84*y^42 - 351/4240*y^40 + 8775/34238*y^38 - 82225/176596*y^36 + 11100375/20157172*y^34 - 8436285/18971456*y^32 + 187473/749791*y^30 - 42181425/430380034*y^28 + 3244725/122965724*y^26 - 85925125/18198927152*y^24 + 8436285/15924061258*y^22 - 153387/4549731788*y^20 + 142025/141041685428*y^18 - 294975/32721671019296*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 42).div_const (84)).add ((((hasDerivAt_id x).pow 40).const_mul (-351)).div_const (4240))).add ((((hasDerivAt_id x).pow 38).const_mul (8775)).div_const (34238))).add ((((hasDerivAt_id x).pow 36).const_mul (-82225)).div_const (176596))).add ((((hasDerivAt_id x).pow 34).const_mul (11100375)).div_const (20157172))).add ((((hasDerivAt_id x).pow 32).const_mul (-8436285)).div_const (18971456))).add ((((hasDerivAt_id x).pow 30).const_mul (187473)).div_const (749791))).add ((((hasDerivAt_id x).pow 28).const_mul (-42181425)).div_const (430380034))).add ((((hasDerivAt_id x).pow 26).const_mul (3244725)).div_const (122965724))).add ((((hasDerivAt_id x).pow 24).const_mul (-85925125)).div_const (18198927152))).add ((((hasDerivAt_id x).pow 22).const_mul (8436285)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 20).const_mul (-153387)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 18).const_mul (142025)).div_const (141041685428))).add ((((hasDerivAt_id x).pow 16).const_mul (-294975)).div_const (32721671019296)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/86*y^43 - 351/4346*y^41 + 225/901*y^39 - 740025/1633513*y^37 + 2220075/4150006*y^35 - 255645/592858*y^33 + 5624190/23243521*y^31 - 84362850/891501499*y^29 + 1562275/61482862*y^27 - 10311015/2274865894*y^25 + 4034745/7962030629*y^23 - 255645/7962030629*y^21 + 67275/70520842714*y^19 - 294975/34766775458002*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 43).div_const (86)).add ((((hasDerivAt_id x).pow 41).const_mul (-351)).div_const (4346))).add ((((hasDerivAt_id x).pow 39).const_mul (225)).div_const (901))).add ((((hasDerivAt_id x).pow 37).const_mul (-740025)).div_const (1633513))).add ((((hasDerivAt_id x).pow 35).const_mul (2220075)).div_const (4150006))).add ((((hasDerivAt_id x).pow 33).const_mul (-255645)).div_const (592858))).add ((((hasDerivAt_id x).pow 31).const_mul (5624190)).div_const (23243521))).add ((((hasDerivAt_id x).pow 29).const_mul (-84362850)).div_const (891501499))).add ((((hasDerivAt_id x).pow 27).const_mul (1562275)).div_const (61482862))).add ((((hasDerivAt_id x).pow 25).const_mul (-10311015)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 23).const_mul (4034745)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 21).const_mul (-255645)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 19).const_mul (67275)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 17).const_mul (-294975)).div_const (34766775458002)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/88*y^44 - 117/1484*y^42 + 1755/7208*y^40 - 740025/1677662*y^38 + 1233375/2371432*y^36 - 8436285/20157172*y^34 + 2812095/11996656*y^32 - 2812095/30741431*y^30 + 42181425/1721520136*y^28 - 19828875/4549731788*y^26 + 30933045/63696245032*y^24 - 766935/25023524834*y^22 + 255645/282083370856*y^20 - 32775/4090208877412*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 44).div_const (88)).add ((((hasDerivAt_id x).pow 42).const_mul (-117)).div_const (1484))).add ((((hasDerivAt_id x).pow 40).const_mul (1755)).div_const (7208))).add ((((hasDerivAt_id x).pow 38).const_mul (-740025)).div_const (1677662))).add ((((hasDerivAt_id x).pow 36).const_mul (1233375)).div_const (2371432))).add ((((hasDerivAt_id x).pow 34).const_mul (-8436285)).div_const (20157172))).add ((((hasDerivAt_id x).pow 32).const_mul (2812095)).div_const (11996656))).add ((((hasDerivAt_id x).pow 30).const_mul (-2812095)).div_const (30741431))).add ((((hasDerivAt_id x).pow 28).const_mul (42181425)).div_const (1721520136))).add ((((hasDerivAt_id x).pow 26).const_mul (-19828875)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 24).const_mul (30933045)).div_const (63696245032))).add ((((hasDerivAt_id x).pow 22).const_mul (-766935)).div_const (25023524834))).add ((((hasDerivAt_id x).pow 20).const_mul (255645)).div_const (282083370856))).add ((((hasDerivAt_id x).pow 18).const_mul (-32775)).div_const (4090208877412)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/90*y^45 - 351/4558*y^43 + 8775/36941*y^41 - 18975/44149*y^39 + 11100375/21935746*y^37 - 1687257/4150006*y^35 + 170430/749791*y^33 - 84362850/952984361*y^31 + 42181425/1783002998*y^29 - 85925125/20473793046*y^27 + 18559827/39810153145*y^25 - 33345/1137432947*y^23 + 426075/493645898998*y^21 - 15525/2045104438706*y^19)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 45).div_const (90)).add ((((hasDerivAt_id x).pow 43).const_mul (-351)).div_const (4558))).add ((((hasDerivAt_id x).pow 41).const_mul (8775)).div_const (36941))).add ((((hasDerivAt_id x).pow 39).const_mul (-18975)).div_const (44149))).add ((((hasDerivAt_id x).pow 37).const_mul (11100375)).div_const (21935746))).add ((((hasDerivAt_id x).pow 35).const_mul (-1687257)).div_const (4150006))).add ((((hasDerivAt_id x).pow 33).const_mul (170430)).div_const (749791))).add ((((hasDerivAt_id x).pow 31).const_mul (-84362850)).div_const (952984361))).add ((((hasDerivAt_id x).pow 29).const_mul (42181425)).div_const (1783002998))).add ((((hasDerivAt_id x).pow 27).const_mul (-85925125)).div_const (20473793046))).add ((((hasDerivAt_id x).pow 25).const_mul (18559827)).div_const (39810153145))).add ((((hasDerivAt_id x).pow 23).const_mul (-33345)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 21).const_mul (426075)).div_const (493645898998))).add ((((hasDerivAt_id x).pow 19).const_mul (-15525)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/92*y^46 - 351/4664*y^44 + 2925/12614*y^42 - 148005/353192*y^40 + 11100375/22528604*y^38 - 937365/2371432*y^36 + 2812095/12746447*y^34 - 42181425/491862896*y^32 + 2812095/122965724*y^30 - 257775375/63696245032*y^28 + 7138395/15924061258*y^26 - 255645/9099463576*y^24 + 1278225/1551458539708*y^22 - 58995/8180417754824*y^20)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 46).div_const (92)).add ((((hasDerivAt_id x).pow 44).const_mul (-351)).div_const (4664))).add ((((hasDerivAt_id x).pow 42).const_mul (2925)).div_const (12614))).add ((((hasDerivAt_id x).pow 40).const_mul (-148005)).div_const (353192))).add ((((hasDerivAt_id x).pow 38).const_mul (11100375)).div_const (22528604))).add ((((hasDerivAt_id x).pow 36).const_mul (-937365)).div_const (2371432))).add ((((hasDerivAt_id x).pow 34).const_mul (2812095)).div_const (12746447))).add ((((hasDerivAt_id x).pow 32).const_mul (-42181425)).div_const (491862896))).add ((((hasDerivAt_id x).pow 30).const_mul (2812095)).div_const (122965724))).add ((((hasDerivAt_id x).pow 28).const_mul (-257775375)).div_const (63696245032))).add ((((hasDerivAt_id x).pow 26).const_mul (7138395)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 24).const_mul (-255645)).div_const (9099463576))).add ((((hasDerivAt_id x).pow 22).const_mul (1278225)).div_const (1551458539708))).add ((((hasDerivAt_id x).pow 20).const_mul (-58995)).div_const (8180417754824)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/94*y^47 - 39/530*y^45 + 8775/38743*y^43 - 740025/1810109*y^41 + 284625/592858*y^39 - 8436285/21935746*y^37 + 1124838/5248537*y^35 - 2556450/30741431*y^33 + 42181425/1905968722*y^31 - 257775375/65971110926*y^29 + 3437005/7962030629*y^27 - 153387/5687164735*y^25 + 55575/70520842714*y^23 - 98325/14315731070942*y^21)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 47).div_const (94)).add ((((hasDerivAt_id x).pow 45).const_mul (-39)).div_const (530))).add ((((hasDerivAt_id x).pow 43).const_mul (8775)).div_const (38743))).add ((((hasDerivAt_id x).pow 41).const_mul (-740025)).div_const (1810109))).add ((((hasDerivAt_id x).pow 39).const_mul (284625)).div_const (592858))).add ((((hasDerivAt_id x).pow 37).const_mul (-8436285)).div_const (21935746))).add ((((hasDerivAt_id x).pow 35).const_mul (1124838)).div_const (5248537))).add ((((hasDerivAt_id x).pow 33).const_mul (-2556450)).div_const (30741431))).add ((((hasDerivAt_id x).pow 31).const_mul (42181425)).div_const (1905968722))).add ((((hasDerivAt_id x).pow 29).const_mul (-257775375)).div_const (65971110926))).add ((((hasDerivAt_id x).pow 27).const_mul (3437005)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 25).const_mul (-153387)).div_const (5687164735))).add ((((hasDerivAt_id x).pow 23).const_mul (55575)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 21).const_mul (-98325)).div_const (14315731070942)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/96*y^48 - 351/4876*y^46 + 8775/39644*y^44 - 246675/618086*y^42 + 2220075/4742864*y^40 - 444015/1185716*y^38 + 312455/1499582*y^36 - 42181425/522604327*y^34 + 42181425/1967451584*y^32 - 17185025/4549731788*y^30 + 92799135/222936857612*y^28 - 58995/2274865894*y^26 + 426075/564166741712*y^24 - 294975/44992297651532*y^22)
      (x ^ 20 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 48).div_const (96)).add ((((hasDerivAt_id x).pow 46).const_mul (-351)).div_const (4876))).add ((((hasDerivAt_id x).pow 44).const_mul (8775)).div_const (39644))).add ((((hasDerivAt_id x).pow 42).const_mul (-246675)).div_const (618086))).add ((((hasDerivAt_id x).pow 40).const_mul (2220075)).div_const (4742864))).add ((((hasDerivAt_id x).pow 38).const_mul (-444015)).div_const (1185716))).add ((((hasDerivAt_id x).pow 36).const_mul (312455)).div_const (1499582))).add ((((hasDerivAt_id x).pow 34).const_mul (-42181425)).div_const (522604327))).add ((((hasDerivAt_id x).pow 32).const_mul (42181425)).div_const (1967451584))).add ((((hasDerivAt_id x).pow 30).const_mul (-17185025)).div_const (4549731788))).add ((((hasDerivAt_id x).pow 28).const_mul (92799135)).div_const (222936857612))).add ((((hasDerivAt_id x).pow 26).const_mul (-58995)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 24).const_mul (426075)).div_const (564166741712))).add ((((hasDerivAt_id x).pow 22).const_mul (-294975)).div_const (44992297651532)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/98*y^49 - 351/4982*y^47 + 195/901*y^45 - 740025/1898407*y^43 + 11100375/24307178*y^41 - 216315/592858*y^39 + 5624190/27742267*y^37 - 16872570/215190017*y^35 + 1278225/61482862*y^33 - 257775375/70520842714*y^31 + 92799135/230898888241*y^29 - 28405/1137432947*y^27 + 51129/70520842714*y^25 - 12825/2045104438706*y^23)
      (x ^ 21 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 49).div_const (98)).add ((((hasDerivAt_id x).pow 47).const_mul (-351)).div_const (4982))).add ((((hasDerivAt_id x).pow 45).const_mul (195)).div_const (901))).add ((((hasDerivAt_id x).pow 43).const_mul (-740025)).div_const (1898407))).add ((((hasDerivAt_id x).pow 41).const_mul (11100375)).div_const (24307178))).add ((((hasDerivAt_id x).pow 39).const_mul (-216315)).div_const (592858))).add ((((hasDerivAt_id x).pow 37).const_mul (5624190)).div_const (27742267))).add ((((hasDerivAt_id x).pow 35).const_mul (-16872570)).div_const (215190017))).add ((((hasDerivAt_id x).pow 33).const_mul (1278225)).div_const (61482862))).add ((((hasDerivAt_id x).pow 31).const_mul (-257775375)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 29).const_mul (92799135)).div_const (230898888241))).add ((((hasDerivAt_id x).pow 27).const_mul (-28405)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 25).const_mul (51129)).div_const (70520842714))).add ((((hasDerivAt_id x).pow 23).const_mul (-12825)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/100*y^50 - 117/1696*y^48 + 8775/41446*y^46 - 67275/176596*y^44 + 3700125/8300012*y^42 - 1687257/4742864*y^40 + 148005/749791*y^38 - 4686825/61482862*y^36 + 42181425/2090417308*y^34 - 257775375/72795708608*y^32 + 6186609/15924061258*y^30 - 766935/31848122516*y^28 + 98325/141041685428*y^26 - 98325/16360835509648*y^24)
      (x ^ 22 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 50).div_const (100)).add ((((hasDerivAt_id x).pow 48).const_mul (-117)).div_const (1696))).add ((((hasDerivAt_id x).pow 46).const_mul (8775)).div_const (41446))).add ((((hasDerivAt_id x).pow 44).const_mul (-67275)).div_const (176596))).add ((((hasDerivAt_id x).pow 42).const_mul (3700125)).div_const (8300012))).add ((((hasDerivAt_id x).pow 40).const_mul (-1687257)).div_const (4742864))).add ((((hasDerivAt_id x).pow 38).const_mul (148005)).div_const (749791))).add ((((hasDerivAt_id x).pow 36).const_mul (-4686825)).div_const (61482862))).add ((((hasDerivAt_id x).pow 34).const_mul (42181425)).div_const (2090417308))).add ((((hasDerivAt_id x).pow 32).const_mul (-257775375)).div_const (72795708608))).add ((((hasDerivAt_id x).pow 30).const_mul (6186609)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 28).const_mul (-766935)).div_const (31848122516))).add ((((hasDerivAt_id x).pow 26).const_mul (98325)).div_const (141041685428))).add ((((hasDerivAt_id x).pow 24).const_mul (-98325)).div_const (16360835509648)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 23 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/102*y^51 - 351/5194*y^49 + 8775/42347*y^47 - 16445/44149*y^45 + 11100375/25492894*y^43 - 8436285/24307178*y^41 + 144210/749791*y^39 - 84362850/1137432947*y^37 + 8436285/430380034*y^35 - 7811375/2274865894*y^33 + 92799135/246822949499*y^31 - 766935/32985555463*y^29 + 142025/211562528142*y^27 - 11799/2045104438706*y^25)
      (x ^ 23 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 51).div_const (102)).add ((((hasDerivAt_id x).pow 49).const_mul (-351)).div_const (5194))).add ((((hasDerivAt_id x).pow 47).const_mul (8775)).div_const (42347))).add ((((hasDerivAt_id x).pow 45).const_mul (-16445)).div_const (44149))).add ((((hasDerivAt_id x).pow 43).const_mul (11100375)).div_const (25492894))).add ((((hasDerivAt_id x).pow 41).const_mul (-8436285)).div_const (24307178))).add ((((hasDerivAt_id x).pow 39).const_mul (144210)).div_const (749791))).add ((((hasDerivAt_id x).pow 37).const_mul (-84362850)).div_const (1137432947))).add ((((hasDerivAt_id x).pow 35).const_mul (8436285)).div_const (430380034))).add ((((hasDerivAt_id x).pow 33).const_mul (-7811375)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 31).const_mul (92799135)).div_const (246822949499))).add ((((hasDerivAt_id x).pow 29).const_mul (-766935)).div_const (32985555463))).add ((((hasDerivAt_id x).pow 27).const_mul (142025)).div_const (211562528142))).add ((((hasDerivAt_id x).pow 25).const_mul (-11799)).div_const (2045104438706)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/104*y^52 - 351/5300*y^50 + 2925/14416*y^48 - 32175/88298*y^46 + 1009125/2371432*y^44 - 2812095/8300012*y^42 + 562419/2999164*y^40 - 2220075/30741431*y^38 + 4686825/245931448*y^36 - 257775375/77345440396*y^34 + 92799135/254784980128*y^32 - 51129/2274865894*y^30 + 1278225/1974583595992*y^28 - 294975/53172715406356*y^26)
      (x ^ 24 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 52).div_const (104)).add ((((hasDerivAt_id x).pow 50).const_mul (-351)).div_const (5300))).add ((((hasDerivAt_id x).pow 48).const_mul (2925)).div_const (14416))).add ((((hasDerivAt_id x).pow 46).const_mul (-32175)).div_const (88298))).add ((((hasDerivAt_id x).pow 44).const_mul (1009125)).div_const (2371432))).add ((((hasDerivAt_id x).pow 42).const_mul (-2812095)).div_const (8300012))).add ((((hasDerivAt_id x).pow 40).const_mul (562419)).div_const (2999164))).add ((((hasDerivAt_id x).pow 38).const_mul (-2220075)).div_const (30741431))).add ((((hasDerivAt_id x).pow 36).const_mul (4686825)).div_const (245931448))).add ((((hasDerivAt_id x).pow 34).const_mul (-257775375)).div_const (77345440396))).add ((((hasDerivAt_id x).pow 32).const_mul (92799135)).div_const (254784980128))).add ((((hasDerivAt_id x).pow 30).const_mul (-51129)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 28).const_mul (1278225)).div_const (1974583595992))).add ((((hasDerivAt_id x).pow 26).const_mul (-294975)).div_const (53172715406356)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment25 :
    ∫ u in (-1)..(1 : ℝ), u ^ 25 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/106*y^53 - 117/1802*y^51 + 8775/44149*y^49 - 740025/2075003*y^47 + 246675/592858*y^45 - 8436285/25492894*y^43 + 5624190/30741431*y^41 - 2163150/30741431*y^39 + 42181425/2274865894*y^37 - 51555075/15924061258*y^35 + 2812095/7962030629*y^33 - 766935/35260421357*y^31 + 1278225/2045104438706*y^29 - 10925/2045104438706*y^27)
      (x ^ 25 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 53).div_const (106)).add ((((hasDerivAt_id x).pow 51).const_mul (-117)).div_const (1802))).add ((((hasDerivAt_id x).pow 49).const_mul (8775)).div_const (44149))).add ((((hasDerivAt_id x).pow 47).const_mul (-740025)).div_const (2075003))).add ((((hasDerivAt_id x).pow 45).const_mul (246675)).div_const (592858))).add ((((hasDerivAt_id x).pow 43).const_mul (-8436285)).div_const (25492894))).add ((((hasDerivAt_id x).pow 41).const_mul (5624190)).div_const (30741431))).add ((((hasDerivAt_id x).pow 39).const_mul (-2163150)).div_const (30741431))).add ((((hasDerivAt_id x).pow 37).const_mul (42181425)).div_const (2274865894))).add ((((hasDerivAt_id x).pow 35).const_mul (-51555075)).div_const (15924061258))).add ((((hasDerivAt_id x).pow 33).const_mul (2812095)).div_const (7962030629))).add ((((hasDerivAt_id x).pow 31).const_mul (-766935)).div_const (35260421357))).add ((((hasDerivAt_id x).pow 29).const_mul (1278225)).div_const (2045104438706))).add ((((hasDerivAt_id x).pow 27).const_mul (-10925)).div_const (2045104438706)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment26 :
    ∫ u in (-1)..(1 : ℝ), u ^ 26 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/108*y^54 - 27/424*y^52 + 351/1802*y^50 - 246675/706384*y^48 + 482625/1185716*y^46 - 766935/2371432*y^44 + 937365/5248537*y^42 - 8436285/122965724*y^40 + 2220075/122965724*y^38 - 85925125/27298390728*y^36 + 92799135/270709041386*y^34 - 766935/36397854304*y^32 + 85215/141041685428*y^30 - 294975/57262924283768*y^28)
      (x ^ 26 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 54).div_const (108)).add ((((hasDerivAt_id x).pow 52).const_mul (-27)).div_const (424))).add ((((hasDerivAt_id x).pow 50).const_mul (351)).div_const (1802))).add ((((hasDerivAt_id x).pow 48).const_mul (-246675)).div_const (706384))).add ((((hasDerivAt_id x).pow 46).const_mul (482625)).div_const (1185716))).add ((((hasDerivAt_id x).pow 44).const_mul (-766935)).div_const (2371432))).add ((((hasDerivAt_id x).pow 42).const_mul (937365)).div_const (5248537))).add ((((hasDerivAt_id x).pow 40).const_mul (-8436285)).div_const (122965724))).add ((((hasDerivAt_id x).pow 38).const_mul (2220075)).div_const (122965724))).add ((((hasDerivAt_id x).pow 36).const_mul (-85925125)).div_const (27298390728))).add ((((hasDerivAt_id x).pow 34).const_mul (92799135)).div_const (270709041386))).add ((((hasDerivAt_id x).pow 32).const_mul (-766935)).div_const (36397854304))).add ((((hasDerivAt_id x).pow 30).const_mul (85215)).div_const (141041685428))).add ((((hasDerivAt_id x).pow 28).const_mul (-294975)).div_const (57262924283768)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment27 :
    ∫ u in (-1)..(1 : ℝ), u ^ 27 * (basis u / 2) = 70368744177664/814380945284628956663354312695 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/110*y^55 - 351/5618*y^53 + 2925/15317*y^51 - 740025/2163301*y^49 + 11100375/27864326*y^47 - 187473/592858*y^45 + 5624190/32241013*y^43 - 84362850/1260398671*y^41 + 1081575/61482862*y^39 - 257775375/84170038078*y^37 + 18559827/55734214403*y^35 - 255645/12511762417*y^33 + 1278225/2186146124134*y^31 - 294975/59308028722474*y^29)
      (x ^ 27 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := ((((((((((((((((hasDerivAt_id x).pow 55).div_const (110)).add ((((hasDerivAt_id x).pow 53).const_mul (-351)).div_const (5618))).add ((((hasDerivAt_id x).pow 51).const_mul (2925)).div_const (15317))).add ((((hasDerivAt_id x).pow 49).const_mul (-740025)).div_const (2163301))).add ((((hasDerivAt_id x).pow 47).const_mul (11100375)).div_const (27864326))).add ((((hasDerivAt_id x).pow 45).const_mul (-187473)).div_const (592858))).add ((((hasDerivAt_id x).pow 43).const_mul (5624190)).div_const (32241013))).add ((((hasDerivAt_id x).pow 41).const_mul (-84362850)).div_const (1260398671))).add ((((hasDerivAt_id x).pow 39).const_mul (1081575)).div_const (61482862))).add ((((hasDerivAt_id x).pow 37).const_mul (-257775375)).div_const (84170038078))).add ((((hasDerivAt_id x).pow 35).const_mul (18559827)).div_const (55734214403))).add ((((hasDerivAt_id x).pow 33).const_mul (-255645)).div_const (12511762417))).add ((((hasDerivAt_id x).pow 31).const_mul (1278225)).div_const (2186146124134))).add ((((hasDerivAt_id x).pow 29).const_mul (-294975)).div_const (59308028722474)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring



end

end SeptemviginticLegendreCap

#print axioms SeptemviginticLegendreCap.basis_moment26
#print axioms SeptemviginticLegendreCap.basis_moment27
