import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapBasisMomentsLow

/-!
Tritrigintic Legendre cap basis moments (thinking-g), abstract closed forms.
Split for the 900s check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section


set_option maxHeartbeats 1600000 in
theorem basis_moment17 :
    ∫ u in (-1)..(1 : ℝ), u ^ 17 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/102*y^51 - 264/3185*y^49 + 1364/4277*y^47 - 79112/107055*y^45 + 178002/154757*y^43 - 3560040/2803621*y^41 + 909788/888953*y^39 - 81880920/134095141*y^37 + 6141069/22698893*y^35 - 827080/9346603*y^33 + 1320660/62755763*y^31 - 222456/62755763*y^29 + 29568110/72859440843*y^27 - 16376184/553192050845*y^25 + 1780020/1438299332197*y^23 - 9097880/372519527039023*y^21 + 2047023/14155742027482874*y^19)
      (x ^ 17 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 51).div_const (102)).add ((((hasDerivAt_id x).pow 49).const_mul (-264)).div_const (3185))).add ((((hasDerivAt_id x).pow 47).const_mul (1364)).div_const (4277))).add ((((hasDerivAt_id x).pow 45).const_mul (-79112)).div_const (107055))).add ((((hasDerivAt_id x).pow 43).const_mul (178002)).div_const (154757))).add ((((hasDerivAt_id x).pow 41).const_mul (-3560040)).div_const (2803621))).add ((((hasDerivAt_id x).pow 39).const_mul (909788)).div_const (888953))).add ((((hasDerivAt_id x).pow 37).const_mul (-81880920)).div_const (134095141))).add ((((hasDerivAt_id x).pow 35).const_mul (6141069)).div_const (22698893))).add ((((hasDerivAt_id x).pow 33).const_mul (-827080)).div_const (9346603))).add ((((hasDerivAt_id x).pow 31).const_mul (1320660)).div_const (62755763))).add ((((hasDerivAt_id x).pow 29).const_mul (-222456)).div_const (62755763))).add ((((hasDerivAt_id x).pow 27).const_mul (29568110)).div_const (72859440843))).add ((((hasDerivAt_id x).pow 25).const_mul (-16376184)).div_const (553192050845))).add ((((hasDerivAt_id x).pow 23).const_mul (1780020)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 21).const_mul (-9097880)).div_const (372519527039023))).add ((((hasDerivAt_id x).pow 19).const_mul (2047023)).div_const (14155742027482874)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/104*y^52 - 132/1625*y^50 + 341/1092*y^48 - 39556/54717*y^46 + 8091/7198*y^44 - 593340/478667*y^42 + 682341/683810*y^40 - 40940460/68859667*y^38 + 3411705/12970796*y^36 - 13646820/158892251*y^34 + 10235115/502046104*y^32 - 1075204/313778815*y^30 + 14784055/37778969326*y^28 - 40940460/1438299332197*y^26 + 3411705/2876598664394*y^24 - 1240620/53217075291289*y^22 + 2047023/14900781081560920*y^20)
      (x ^ 18 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 52).div_const (104)).add ((((hasDerivAt_id x).pow 50).const_mul (-132)).div_const (1625))).add ((((hasDerivAt_id x).pow 48).const_mul (341)).div_const (1092))).add ((((hasDerivAt_id x).pow 46).const_mul (-39556)).div_const (54717))).add ((((hasDerivAt_id x).pow 44).const_mul (8091)).div_const (7198))).add ((((hasDerivAt_id x).pow 42).const_mul (-593340)).div_const (478667))).add ((((hasDerivAt_id x).pow 40).const_mul (682341)).div_const (683810))).add ((((hasDerivAt_id x).pow 38).const_mul (-40940460)).div_const (68859667))).add ((((hasDerivAt_id x).pow 36).const_mul (3411705)).div_const (12970796))).add ((((hasDerivAt_id x).pow 34).const_mul (-13646820)).div_const (158892251))).add ((((hasDerivAt_id x).pow 32).const_mul (10235115)).div_const (502046104))).add ((((hasDerivAt_id x).pow 30).const_mul (-1075204)).div_const (313778815))).add ((((hasDerivAt_id x).pow 28).const_mul (14784055)).div_const (37778969326))).add ((((hasDerivAt_id x).pow 26).const_mul (-40940460)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 24).const_mul (3411705)).div_const (2876598664394))).add ((((hasDerivAt_id x).pow 22).const_mul (-1240620)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 20).const_mul (2047023)).div_const (14900781081560920)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/106*y^53 - 88/1105*y^51 + 1364/4459*y^49 - 79112/111813*y^47 + 19778/17995*y^45 - 3560040/2940383*y^43 + 2729364/2803621*y^41 - 27293640/47114509*y^39 + 30705345/119979863*y^37 - 5458728/65426221*y^35 + 1240620/62755763*y^33 - 208104/62755763*y^31 + 1019590/2698497809*y^29 - 9097880/331915230507*y^27 + 8188092/7191496660985*y^25 - 1186680/53217075291289*y^23 + 682341/5215273378546322*y^21)
      (x ^ 19 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 53).div_const (106)).add ((((hasDerivAt_id x).pow 51).const_mul (-88)).div_const (1105))).add ((((hasDerivAt_id x).pow 49).const_mul (1364)).div_const (4459))).add ((((hasDerivAt_id x).pow 47).const_mul (-79112)).div_const (111813))).add ((((hasDerivAt_id x).pow 45).const_mul (19778)).div_const (17995))).add ((((hasDerivAt_id x).pow 43).const_mul (-3560040)).div_const (2940383))).add ((((hasDerivAt_id x).pow 41).const_mul (2729364)).div_const (2803621))).add ((((hasDerivAt_id x).pow 39).const_mul (-27293640)).div_const (47114509))).add ((((hasDerivAt_id x).pow 37).const_mul (30705345)).div_const (119979863))).add ((((hasDerivAt_id x).pow 35).const_mul (-5458728)).div_const (65426221))).add ((((hasDerivAt_id x).pow 33).const_mul (1240620)).div_const (62755763))).add ((((hasDerivAt_id x).pow 31).const_mul (-208104)).div_const (62755763))).add ((((hasDerivAt_id x).pow 29).const_mul (1019590)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 27).const_mul (-9097880)).div_const (331915230507))).add ((((hasDerivAt_id x).pow 25).const_mul (8188092)).div_const (7191496660985))).add ((((hasDerivAt_id x).pow 23).const_mul (-1186680)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 21).const_mul (682341)).div_const (5215273378546322)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/108*y^54 - 66/845*y^52 + 682/2275*y^50 - 9889/14274*y^48 + 89001/82777*y^46 - 80910/68381*y^44 + 454894/478667*y^42 - 2047023/3624193*y^40 + 30705345/123222562*y^38 - 2274470/28039809*y^36 + 20470230/1066847971*y^34 - 806403/251023052*y^32 + 2956811/8095493427*y^30 - 20470230/774468871183*y^28 + 20470230/18697891318561*y^26 - 1137235/53217075291289*y^24 + 186093/1490078108156092*y^22)
      (x ^ 20 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 54).div_const (108)).add ((((hasDerivAt_id x).pow 52).const_mul (-66)).div_const (845))).add ((((hasDerivAt_id x).pow 50).const_mul (682)).div_const (2275))).add ((((hasDerivAt_id x).pow 48).const_mul (-9889)).div_const (14274))).add ((((hasDerivAt_id x).pow 46).const_mul (89001)).div_const (82777))).add ((((hasDerivAt_id x).pow 44).const_mul (-80910)).div_const (68381))).add ((((hasDerivAt_id x).pow 42).const_mul (454894)).div_const (478667))).add ((((hasDerivAt_id x).pow 40).const_mul (-2047023)).div_const (3624193))).add ((((hasDerivAt_id x).pow 38).const_mul (30705345)).div_const (123222562))).add ((((hasDerivAt_id x).pow 36).const_mul (-2274470)).div_const (28039809))).add ((((hasDerivAt_id x).pow 34).const_mul (20470230)).div_const (1066847971))).add ((((hasDerivAt_id x).pow 32).const_mul (-806403)).div_const (251023052))).add ((((hasDerivAt_id x).pow 30).const_mul (2956811)).div_const (8095493427))).add ((((hasDerivAt_id x).pow 28).const_mul (-20470230)).div_const (774468871183))).add ((((hasDerivAt_id x).pow 26).const_mul (20470230)).div_const (18697891318561))).add ((((hasDerivAt_id x).pow 24).const_mul (-1137235)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 22).const_mul (186093)).div_const (1490078108156092)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/110*y^55 - 264/3445*y^53 + 1364/4641*y^51 - 79112/116571*y^49 + 178002/169153*y^47 - 79112/68381*y^45 + 2729364/2940383*y^43 - 81880920/148591913*y^41 + 10235115/42155087*y^39 - 27293640/345824311*y^37 + 8188092/439290341*y^35 - 2150408/690313393*y^33 + 953810/2698497809*y^31 - 2823480/110638410169*y^29 + 4548940/4314897996591*y^27 - 5458728/266085376456445*y^25 + 89001/745039054078046*y^23)
      (x ^ 21 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 55).div_const (110)).add ((((hasDerivAt_id x).pow 53).const_mul (-264)).div_const (3445))).add ((((hasDerivAt_id x).pow 51).const_mul (1364)).div_const (4641))).add ((((hasDerivAt_id x).pow 49).const_mul (-79112)).div_const (116571))).add ((((hasDerivAt_id x).pow 47).const_mul (178002)).div_const (169153))).add ((((hasDerivAt_id x).pow 45).const_mul (-79112)).div_const (68381))).add ((((hasDerivAt_id x).pow 43).const_mul (2729364)).div_const (2940383))).add ((((hasDerivAt_id x).pow 41).const_mul (-81880920)).div_const (148591913))).add ((((hasDerivAt_id x).pow 39).const_mul (10235115)).div_const (42155087))).add ((((hasDerivAt_id x).pow 37).const_mul (-27293640)).div_const (345824311))).add ((((hasDerivAt_id x).pow 35).const_mul (8188092)).div_const (439290341))).add ((((hasDerivAt_id x).pow 33).const_mul (-2150408)).div_const (690313393))).add ((((hasDerivAt_id x).pow 31).const_mul (953810)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 29).const_mul (-2823480)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 27).const_mul (4548940)).div_const (4314897996591))).add ((((hasDerivAt_id x).pow 25).const_mul (-5458728)).div_const (266085376456445))).add ((((hasDerivAt_id x).pow 23).const_mul (89001)).div_const (745039054078046)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/112*y^56 - 44/585*y^54 + 341/1183*y^52 - 39556/59475*y^50 + 29667/28792*y^48 - 1780020/1572763*y^46 + 62031/68381*y^44 - 13646820/25369351*y^42 + 6141069/25941592*y^40 - 13646820/177585457*y^38 + 1137235/62755763*y^36 - 3225612/1066847971*y^34 + 14784055/43175964944*y^32 - 2729364/110638410169*y^30 + 10235115/10068095325379*y^28 - 13646820/691821978786757*y^26 + 682341/5960312432624368*y^24)
      (x ^ 22 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 56).div_const (112)).add ((((hasDerivAt_id x).pow 54).const_mul (-44)).div_const (585))).add ((((hasDerivAt_id x).pow 52).const_mul (341)).div_const (1183))).add ((((hasDerivAt_id x).pow 50).const_mul (-39556)).div_const (59475))).add ((((hasDerivAt_id x).pow 48).const_mul (29667)).div_const (28792))).add ((((hasDerivAt_id x).pow 46).const_mul (-1780020)).div_const (1572763))).add ((((hasDerivAt_id x).pow 44).const_mul (62031)).div_const (68381))).add ((((hasDerivAt_id x).pow 42).const_mul (-13646820)).div_const (25369351))).add ((((hasDerivAt_id x).pow 40).const_mul (6141069)).div_const (25941592))).add ((((hasDerivAt_id x).pow 38).const_mul (-13646820)).div_const (177585457))).add ((((hasDerivAt_id x).pow 36).const_mul (1137235)).div_const (62755763))).add ((((hasDerivAt_id x).pow 34).const_mul (-3225612)).div_const (1066847971))).add ((((hasDerivAt_id x).pow 32).const_mul (14784055)).div_const (43175964944))).add ((((hasDerivAt_id x).pow 30).const_mul (-2729364)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 28).const_mul (10235115)).div_const (10068095325379))).add ((((hasDerivAt_id x).pow 26).const_mul (-13646820)).div_const (691821978786757))).add ((((hasDerivAt_id x).pow 24).const_mul (682341)).div_const (5960312432624368)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/114*y^57 - 24/325*y^55 + 1364/4823*y^53 - 79112/121329*y^51 + 178002/176351*y^49 - 3560040/3213907*y^47 + 909788/1025715*y^45 - 81880920/155840299*y^43 + 30705345/132950659*y^41 - 9097880/121505839*y^39 + 40940460/2321963231*y^37 - 6451224/2196451705*y^35 + 2688010/8095493427*y^33 - 2641320/110638410169*y^31 + 1411740/1438299332197*y^29 - 9097880/478953677621601*y^27 + 2047023/18625976351951150*y^25)
      (x ^ 23 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 57).div_const (114)).add ((((hasDerivAt_id x).pow 55).const_mul (-24)).div_const (325))).add ((((hasDerivAt_id x).pow 53).const_mul (1364)).div_const (4823))).add ((((hasDerivAt_id x).pow 51).const_mul (-79112)).div_const (121329))).add ((((hasDerivAt_id x).pow 49).const_mul (178002)).div_const (176351))).add ((((hasDerivAt_id x).pow 47).const_mul (-3560040)).div_const (3213907))).add ((((hasDerivAt_id x).pow 45).const_mul (909788)).div_const (1025715))).add ((((hasDerivAt_id x).pow 43).const_mul (-81880920)).div_const (155840299))).add ((((hasDerivAt_id x).pow 41).const_mul (30705345)).div_const (132950659))).add ((((hasDerivAt_id x).pow 39).const_mul (-9097880)).div_const (121505839))).add ((((hasDerivAt_id x).pow 37).const_mul (40940460)).div_const (2321963231))).add ((((hasDerivAt_id x).pow 35).const_mul (-6451224)).div_const (2196451705))).add ((((hasDerivAt_id x).pow 33).const_mul (2688010)).div_const (8095493427))).add ((((hasDerivAt_id x).pow 31).const_mul (-2641320)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 29).const_mul (1411740)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 27).const_mul (-9097880)).div_const (478953677621601))).add ((((hasDerivAt_id x).pow 25).const_mul (2047023)).div_const (18625976351951150)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/116*y^58 - 33/455*y^56 + 682/2457*y^54 - 19778/30927*y^52 + 89001/89975*y^50 - 148335/136762*y^48 + 59334/68381*y^46 - 1860930/3624193*y^44 + 10235115/45397786*y^42 - 682341/9346603*y^40 + 20470230/1192359497*y^38 - 537602/188267289*y^36 + 14784055/45874462753*y^34 - 10235115/442553640676*y^32 + 1364682/1438299332197*y^30 - 6823410/372519527039023*y^28 + 2047023/19371015406029196*y^26)
      (x ^ 24 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 58).div_const (116)).add ((((hasDerivAt_id x).pow 56).const_mul (-33)).div_const (455))).add ((((hasDerivAt_id x).pow 54).const_mul (682)).div_const (2457))).add ((((hasDerivAt_id x).pow 52).const_mul (-19778)).div_const (30927))).add ((((hasDerivAt_id x).pow 50).const_mul (89001)).div_const (89975))).add ((((hasDerivAt_id x).pow 48).const_mul (-148335)).div_const (136762))).add ((((hasDerivAt_id x).pow 46).const_mul (59334)).div_const (68381))).add ((((hasDerivAt_id x).pow 44).const_mul (-1860930)).div_const (3624193))).add ((((hasDerivAt_id x).pow 42).const_mul (10235115)).div_const (45397786))).add ((((hasDerivAt_id x).pow 40).const_mul (-682341)).div_const (9346603))).add ((((hasDerivAt_id x).pow 38).const_mul (20470230)).div_const (1192359497))).add ((((hasDerivAt_id x).pow 36).const_mul (-537602)).div_const (188267289))).add ((((hasDerivAt_id x).pow 34).const_mul (14784055)).div_const (45874462753))).add ((((hasDerivAt_id x).pow 32).const_mul (-10235115)).div_const (442553640676))).add ((((hasDerivAt_id x).pow 30).const_mul (1364682)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 28).const_mul (-6823410)).div_const (372519527039023))).add ((((hasDerivAt_id x).pow 26).const_mul (2047023)).div_const (19371015406029196)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/118*y^59 - 88/1235*y^57 + 124/455*y^55 - 79112/126087*y^53 + 59334/61183*y^51 - 3560040/3350669*y^49 + 2729364/3213907*y^47 - 1819576/3624193*y^45 + 30705345/139436057*y^43 - 27293640/383210723*y^41 + 13646820/815824919*y^39 - 6451224/2321963231*y^37 + 5913622/18889484663*y^35 - 2481240/110638410169*y^33 + 1320660/1438299332197*y^31 - 941160/53217075291289*y^29 + 227447/2235117162234138*y^27)
      (x ^ 25 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 59).div_const (118)).add ((((hasDerivAt_id x).pow 57).const_mul (-88)).div_const (1235))).add ((((hasDerivAt_id x).pow 55).const_mul (124)).div_const (455))).add ((((hasDerivAt_id x).pow 53).const_mul (-79112)).div_const (126087))).add ((((hasDerivAt_id x).pow 51).const_mul (59334)).div_const (61183))).add ((((hasDerivAt_id x).pow 49).const_mul (-3560040)).div_const (3350669))).add ((((hasDerivAt_id x).pow 47).const_mul (2729364)).div_const (3213907))).add ((((hasDerivAt_id x).pow 45).const_mul (-1819576)).div_const (3624193))).add ((((hasDerivAt_id x).pow 43).const_mul (30705345)).div_const (139436057))).add ((((hasDerivAt_id x).pow 41).const_mul (-27293640)).div_const (383210723))).add ((((hasDerivAt_id x).pow 39).const_mul (13646820)).div_const (815824919))).add ((((hasDerivAt_id x).pow 37).const_mul (-6451224)).div_const (2321963231))).add ((((hasDerivAt_id x).pow 35).const_mul (5913622)).div_const (18889484663))).add ((((hasDerivAt_id x).pow 33).const_mul (-2481240)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 31).const_mul (1320660)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 29).const_mul (-941160)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 27).const_mul (227447)).div_const (2235117162234138)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/120*y^60 - 132/1885*y^58 + 341/1274*y^56 - 39556/64233*y^54 + 89001/93574*y^52 - 356004/341905*y^50 + 227447/273524*y^48 - 1780020/3624193*y^46 + 2791395/12970796*y^44 - 4548940/65426221*y^42 + 2047023/125511526*y^40 - 3225612/1192359497*y^38 + 14784055/48572960562*y^36 - 40940460/1880852972873*y^34 + 10235115/11506394657576*y^32 - 909788/53217075291289*y^30 + 2047023/20861093514185288*y^28)
      (x ^ 26 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 60).div_const (120)).add ((((hasDerivAt_id x).pow 58).const_mul (-132)).div_const (1885))).add ((((hasDerivAt_id x).pow 56).const_mul (341)).div_const (1274))).add ((((hasDerivAt_id x).pow 54).const_mul (-39556)).div_const (64233))).add ((((hasDerivAt_id x).pow 52).const_mul (89001)).div_const (93574))).add ((((hasDerivAt_id x).pow 50).const_mul (-356004)).div_const (341905))).add ((((hasDerivAt_id x).pow 48).const_mul (227447)).div_const (273524))).add ((((hasDerivAt_id x).pow 46).const_mul (-1780020)).div_const (3624193))).add ((((hasDerivAt_id x).pow 44).const_mul (2791395)).div_const (12970796))).add ((((hasDerivAt_id x).pow 42).const_mul (-4548940)).div_const (65426221))).add ((((hasDerivAt_id x).pow 40).const_mul (2047023)).div_const (125511526))).add ((((hasDerivAt_id x).pow 38).const_mul (-3225612)).div_const (1192359497))).add ((((hasDerivAt_id x).pow 36).const_mul (14784055)).div_const (48572960562))).add ((((hasDerivAt_id x).pow 34).const_mul (-40940460)).div_const (1880852972873))).add ((((hasDerivAt_id x).pow 32).const_mul (10235115)).div_const (11506394657576))).add ((((hasDerivAt_id x).pow 30).const_mul (-909788)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 28).const_mul (2047023)).div_const (20861093514185288)))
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
    ∫ u in (-1)..(1 : ℝ), u ^ 27 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/122*y^61 - 264/3835*y^59 + 1364/5187*y^57 - 7192/11895*y^55 + 178002/190747*y^53 - 1186680/1162477*y^51 + 2729364/3350669*y^49 - 81880920/170337071*y^47 + 682341/3242699*y^45 - 27293640/401903929*y^43 + 40940460/2572986283*y^41 - 165416/62755763*y^39 + 29568110/99844418933*y^37 - 16376184/774468871183*y^35 + 1240620/1438299332197*y^33 - 880440/53217075291289*y^31 + 70587/745039054078046*y^29)
      (x ^ 27 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 61).div_const (122)).add ((((hasDerivAt_id x).pow 59).const_mul (-264)).div_const (3835))).add ((((hasDerivAt_id x).pow 57).const_mul (1364)).div_const (5187))).add ((((hasDerivAt_id x).pow 55).const_mul (-7192)).div_const (11895))).add ((((hasDerivAt_id x).pow 53).const_mul (178002)).div_const (190747))).add ((((hasDerivAt_id x).pow 51).const_mul (-1186680)).div_const (1162477))).add ((((hasDerivAt_id x).pow 49).const_mul (2729364)).div_const (3350669))).add ((((hasDerivAt_id x).pow 47).const_mul (-81880920)).div_const (170337071))).add ((((hasDerivAt_id x).pow 45).const_mul (682341)).div_const (3242699))).add ((((hasDerivAt_id x).pow 43).const_mul (-27293640)).div_const (401903929))).add ((((hasDerivAt_id x).pow 41).const_mul (40940460)).div_const (2572986283))).add ((((hasDerivAt_id x).pow 39).const_mul (-165416)).div_const (62755763))).add ((((hasDerivAt_id x).pow 37).const_mul (29568110)).div_const (99844418933))).add ((((hasDerivAt_id x).pow 35).const_mul (-16376184)).div_const (774468871183))).add ((((hasDerivAt_id x).pow 33).const_mul (1240620)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 31).const_mul (-880440)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 29).const_mul (70587)).div_const (745039054078046)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment28 :
    ∫ u in (-1)..(1 : ℝ), u ^ 28 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/124*y^62 - 22/325*y^60 + 682/2639*y^58 - 9889/16653*y^56 + 9889/10797*y^54 - 890010/888953*y^52 + 1364682/1709525*y^50 - 3411705/7248386*y^48 + 1335015/6485398*y^46 - 620310/9346603*y^44 + 6823410/439290341*y^42 - 806403/313778815*y^40 + 14784055/51271458371*y^38 - 2274470/110638410169*y^36 + 20470230/24451088647349*y^34 - 3411705/212868301165156*y^32 + 682341/7450390540780460*y^30)
      (x ^ 28 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 62).div_const (124)).add ((((hasDerivAt_id x).pow 60).const_mul (-22)).div_const (325))).add ((((hasDerivAt_id x).pow 58).const_mul (682)).div_const (2639))).add ((((hasDerivAt_id x).pow 56).const_mul (-9889)).div_const (16653))).add ((((hasDerivAt_id x).pow 54).const_mul (9889)).div_const (10797))).add ((((hasDerivAt_id x).pow 52).const_mul (-890010)).div_const (888953))).add ((((hasDerivAt_id x).pow 50).const_mul (1364682)).div_const (1709525))).add ((((hasDerivAt_id x).pow 48).const_mul (-3411705)).div_const (7248386))).add ((((hasDerivAt_id x).pow 46).const_mul (1335015)).div_const (6485398))).add ((((hasDerivAt_id x).pow 44).const_mul (-620310)).div_const (9346603))).add ((((hasDerivAt_id x).pow 42).const_mul (6823410)).div_const (439290341))).add ((((hasDerivAt_id x).pow 40).const_mul (-806403)).div_const (313778815))).add ((((hasDerivAt_id x).pow 38).const_mul (14784055)).div_const (51271458371))).add ((((hasDerivAt_id x).pow 36).const_mul (-2274470)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 34).const_mul (20470230)).div_const (24451088647349))).add ((((hasDerivAt_id x).pow 32).const_mul (-3411705)).div_const (212868301165156))).add ((((hasDerivAt_id x).pow 30).const_mul (682341)).div_const (7450390540780460)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment29 :
    ∫ u in (-1)..(1 : ℝ), u ^ 29 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/126*y^63 - 264/3965*y^61 + 1364/5369*y^59 - 79112/135603*y^57 + 16182/17995*y^55 - 3560040/3624193*y^53 + 909788/1162477*y^51 - 81880920/177585457*y^49 + 30705345/152406853*y^47 - 1819576/28039809*y^45 + 40940460/2698497809*y^43 - 6451224/2572986283*y^41 + 2274470/8095493427*y^39 - 81880920/4093621176253*y^37 + 8188092/10068095325379*y^35 - 827080/53217075291289*y^33 + 66033/745039054078046*y^31)
      (x ^ 29 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 63).div_const (126)).add ((((hasDerivAt_id x).pow 61).const_mul (-264)).div_const (3965))).add ((((hasDerivAt_id x).pow 59).const_mul (1364)).div_const (5369))).add ((((hasDerivAt_id x).pow 57).const_mul (-79112)).div_const (135603))).add ((((hasDerivAt_id x).pow 55).const_mul (16182)).div_const (17995))).add ((((hasDerivAt_id x).pow 53).const_mul (-3560040)).div_const (3624193))).add ((((hasDerivAt_id x).pow 51).const_mul (909788)).div_const (1162477))).add ((((hasDerivAt_id x).pow 49).const_mul (-81880920)).div_const (177585457))).add ((((hasDerivAt_id x).pow 47).const_mul (30705345)).div_const (152406853))).add ((((hasDerivAt_id x).pow 45).const_mul (-1819576)).div_const (28039809))).add ((((hasDerivAt_id x).pow 43).const_mul (40940460)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 41).const_mul (-6451224)).div_const (2572986283))).add ((((hasDerivAt_id x).pow 39).const_mul (2274470)).div_const (8095493427))).add ((((hasDerivAt_id x).pow 37).const_mul (-81880920)).div_const (4093621176253))).add ((((hasDerivAt_id x).pow 35).const_mul (8188092)).div_const (10068095325379))).add ((((hasDerivAt_id x).pow 33).const_mul (-827080)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 31).const_mul (66033)).div_const (745039054078046)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment30 :
    ∫ u in (-1)..(1 : ℝ), u ^ 30 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/128*y^64 - 132/2015*y^62 + 341/1365*y^60 - 1364/2379*y^58 + 89001/100772*y^56 - 197780/205143*y^54 + 682341/888953*y^52 - 8188092/18120965*y^50 + 10235115/51883184*y^48 - 593340/9346603*y^46 + 930465/62755763*y^44 - 1075204/439290341*y^42 + 2956811/10793991236*y^40 - 40940460/2102129793211*y^38 + 1137235/1438299332197*y^36 - 13646820/904690279951913*y^34 + 2047023/23841249730497472*y^32)
      (x ^ 30 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 64).div_const (128)).add ((((hasDerivAt_id x).pow 62).const_mul (-132)).div_const (2015))).add ((((hasDerivAt_id x).pow 60).const_mul (341)).div_const (1365))).add ((((hasDerivAt_id x).pow 58).const_mul (-1364)).div_const (2379))).add ((((hasDerivAt_id x).pow 56).const_mul (89001)).div_const (100772))).add ((((hasDerivAt_id x).pow 54).const_mul (-197780)).div_const (205143))).add ((((hasDerivAt_id x).pow 52).const_mul (682341)).div_const (888953))).add ((((hasDerivAt_id x).pow 50).const_mul (-8188092)).div_const (18120965))).add ((((hasDerivAt_id x).pow 48).const_mul (10235115)).div_const (51883184))).add ((((hasDerivAt_id x).pow 46).const_mul (-593340)).div_const (9346603))).add ((((hasDerivAt_id x).pow 44).const_mul (930465)).div_const (62755763))).add ((((hasDerivAt_id x).pow 42).const_mul (-1075204)).div_const (439290341))).add ((((hasDerivAt_id x).pow 40).const_mul (2956811)).div_const (10793991236))).add ((((hasDerivAt_id x).pow 38).const_mul (-40940460)).div_const (2102129793211))).add ((((hasDerivAt_id x).pow 36).const_mul (1137235)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 34).const_mul (-13646820)).div_const (904690279951913))).add ((((hasDerivAt_id x).pow 32).const_mul (2047023)).div_const (23841249730497472)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment31 :
    ∫ u in (-1)..(1 : ℝ), u ^ 31 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/130*y^65 - 88/1365*y^63 + 1364/5551*y^61 - 79112/140361*y^59 + 59334/68381*y^57 - 64728/68381*y^55 + 2729364/3624193*y^53 - 27293640/61611281*y^51 + 30705345/158892251*y^49 - 27293640/439290341*y^47 + 909788/62755763*y^45 - 6451224/2698497809*y^43 + 29568110/110638410169*y^41 - 27293640/1438299332197*y^39 + 40940460/53217075291289*y^37 - 5458728/372519527039023*y^35 + 62031/745039054078046*y^33)
      (x ^ 31 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 65).div_const (130)).add ((((hasDerivAt_id x).pow 63).const_mul (-88)).div_const (1365))).add ((((hasDerivAt_id x).pow 61).const_mul (1364)).div_const (5551))).add ((((hasDerivAt_id x).pow 59).const_mul (-79112)).div_const (140361))).add ((((hasDerivAt_id x).pow 57).const_mul (59334)).div_const (68381))).add ((((hasDerivAt_id x).pow 55).const_mul (-64728)).div_const (68381))).add ((((hasDerivAt_id x).pow 53).const_mul (2729364)).div_const (3624193))).add ((((hasDerivAt_id x).pow 51).const_mul (-27293640)).div_const (61611281))).add ((((hasDerivAt_id x).pow 49).const_mul (30705345)).div_const (158892251))).add ((((hasDerivAt_id x).pow 47).const_mul (-27293640)).div_const (439290341))).add ((((hasDerivAt_id x).pow 45).const_mul (909788)).div_const (62755763))).add ((((hasDerivAt_id x).pow 43).const_mul (-6451224)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 41).const_mul (29568110)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 39).const_mul (-27293640)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 37).const_mul (40940460)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 35).const_mul (-5458728)).div_const (372519527039023))).add ((((hasDerivAt_id x).pow 33).const_mul (62031)).div_const (745039054078046)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment32 :
    ∫ u in (-1)..(1 : ℝ), u ^ 32 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/132*y^66 - 33/520*y^64 + 22/91*y^62 - 19778/35685*y^60 + 3069/3599*y^58 - 445005/478667*y^56 + 454894/615429*y^54 - 20470230/47114509*y^52 + 6141069/32426990*y^50 - 1137235/18693206*y^48 + 890010/62755763*y^46 - 1612806/690313393*y^44 + 14784055/56668453989*y^42 - 2047023/110638410169*y^40 + 20470230/27327687311743*y^38 - 2274470/159651225873867*y^36 + 2047023/25331327838653564*y^34)
      (x ^ 32 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 66).div_const (132)).add ((((hasDerivAt_id x).pow 64).const_mul (-33)).div_const (520))).add ((((hasDerivAt_id x).pow 62).const_mul (22)).div_const (91))).add ((((hasDerivAt_id x).pow 60).const_mul (-19778)).div_const (35685))).add ((((hasDerivAt_id x).pow 58).const_mul (3069)).div_const (3599))).add ((((hasDerivAt_id x).pow 56).const_mul (-445005)).div_const (478667))).add ((((hasDerivAt_id x).pow 54).const_mul (454894)).div_const (615429))).add ((((hasDerivAt_id x).pow 52).const_mul (-20470230)).div_const (47114509))).add ((((hasDerivAt_id x).pow 50).const_mul (6141069)).div_const (32426990))).add ((((hasDerivAt_id x).pow 48).const_mul (-1137235)).div_const (18693206))).add ((((hasDerivAt_id x).pow 46).const_mul (890010)).div_const (62755763))).add ((((hasDerivAt_id x).pow 44).const_mul (-1612806)).div_const (690313393))).add ((((hasDerivAt_id x).pow 42).const_mul (14784055)).div_const (56668453989))).add ((((hasDerivAt_id x).pow 40).const_mul (-2047023)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 38).const_mul (20470230)).div_const (27327687311743))).add ((((hasDerivAt_id x).pow 36).const_mul (-2274470)).div_const (159651225873867))).add ((((hasDerivAt_id x).pow 34).const_mul (2047023)).div_const (25331327838653564)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


set_option maxHeartbeats 1600000 in
theorem basis_moment33 :
    ∫ u in (-1)..(1 : ℝ), u ^ 33 * (basis u / 2) = 4611686018427387904/218253115201883182512295536369871818075 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/134*y^67 - 264/4225*y^65 + 1364/5733*y^63 - 79112/145119*y^61 + 178002/212341*y^59 - 1186680/1299239*y^57 + 248124/341905*y^55 - 81880920/192082229*y^53 + 10235115/55125883*y^51 - 27293640/457983547*y^49 + 40940460/2949520861*y^47 - 2150408/941336445*y^45 + 29568110/116035405787*y^43 - 81880920/4536174816929*y^41 + 13646820/18697891318561*y^39 - 27293640/1969031785777693*y^37 + 2047023/26076366892731610*y^35)
      (x ^ 33 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 67).div_const (134)).add ((((hasDerivAt_id x).pow 65).const_mul (-264)).div_const (4225))).add ((((hasDerivAt_id x).pow 63).const_mul (1364)).div_const (5733))).add ((((hasDerivAt_id x).pow 61).const_mul (-79112)).div_const (145119))).add ((((hasDerivAt_id x).pow 59).const_mul (178002)).div_const (212341))).add ((((hasDerivAt_id x).pow 57).const_mul (-1186680)).div_const (1299239))).add ((((hasDerivAt_id x).pow 55).const_mul (248124)).div_const (341905))).add ((((hasDerivAt_id x).pow 53).const_mul (-81880920)).div_const (192082229))).add ((((hasDerivAt_id x).pow 51).const_mul (10235115)).div_const (55125883))).add ((((hasDerivAt_id x).pow 49).const_mul (-27293640)).div_const (457983547))).add ((((hasDerivAt_id x).pow 47).const_mul (40940460)).div_const (2949520861))).add ((((hasDerivAt_id x).pow 45).const_mul (-2150408)).div_const (941336445))).add ((((hasDerivAt_id x).pow 43).const_mul (29568110)).div_const (116035405787))).add ((((hasDerivAt_id x).pow 41).const_mul (-81880920)).div_const (4536174816929))).add ((((hasDerivAt_id x).pow 39).const_mul (13646820)).div_const (18697891318561))).add ((((hasDerivAt_id x).pow 37).const_mul (-27293640)).div_const (1969031785777693))).add ((((hasDerivAt_id x).pow 35).const_mul (2047023)).div_const (26076366892731610)))
    convert hterm using 1
    · ext y
      simp [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp
      ring
  rw [integral_eq_of_deriv h (by unfold basis; fun_prop)]
  ring


end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.basis_moment33
