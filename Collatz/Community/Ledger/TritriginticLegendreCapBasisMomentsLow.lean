import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCap

/-!
Tritrigintic Legendre cap basis moments (thinking-g), abstract closed forms.
Split for the 900s check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section


set_option maxHeartbeats 1600000 in
theorem basis_moment0 :
    ∫ u in (-1)..(1 : ℝ), u ^ 0 * (basis u / 2) = 0 := by
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/68*y^34 - 33/260*y^32 + 682/1365*y^30 - 19778/16653*y^28 + 89001/46787*y^26 - 148335/68381*y^24 + 124062/68381*y^22 - 4094046/3624193*y^20 + 3411705/6485398*y^18 - 3411705/18693206*y^16 + 20470230/439290341*y^14 - 537602/62755763*y^12 + 2956811/2698497809*y^10 - 10235115/110638410169*y^8 + 6823410/1438299332197*y^6 - 6823410/53217075291289*y^4 + 2047023/1490078108156092*y^2)
      (x ^ 0 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 34).div_const (68)).add ((((hasDerivAt_id x).pow 32).const_mul (-33)).div_const (260))).add ((((hasDerivAt_id x).pow 30).const_mul (682)).div_const (1365))).add ((((hasDerivAt_id x).pow 28).const_mul (-19778)).div_const (16653))).add ((((hasDerivAt_id x).pow 26).const_mul (89001)).div_const (46787))).add ((((hasDerivAt_id x).pow 24).const_mul (-148335)).div_const (68381))).add ((((hasDerivAt_id x).pow 22).const_mul (124062)).div_const (68381))).add ((((hasDerivAt_id x).pow 20).const_mul (-4094046)).div_const (3624193))).add ((((hasDerivAt_id x).pow 18).const_mul (3411705)).div_const (6485398))).add ((((hasDerivAt_id x).pow 16).const_mul (-3411705)).div_const (18693206))).add ((((hasDerivAt_id x).pow 14).const_mul (20470230)).div_const (439290341))).add ((((hasDerivAt_id x).pow 12).const_mul (-537602)).div_const (62755763))).add ((((hasDerivAt_id x).pow 10).const_mul (2956811)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 8).const_mul (-10235115)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 6).const_mul (6823410)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 4).const_mul (-6823410)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 2).const_mul (2047023)).div_const (1490078108156092)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/70*y^35 - 8/65*y^33 + 44/91*y^31 - 2728/2379*y^29 + 19778/10797*y^27 - 712008/341905*y^25 + 118668/68381*y^23 - 27293640/25369351*y^21 + 30705345/61611281*y^19 - 27293640/158892251*y^17 + 2729364/62755763*y^15 - 496248/62755763*y^13 + 2688010/2698497809*y^11 - 9097880/110638410169*y^9 + 40940460/10068095325379*y^7 - 5458728/53217075291289*y^5 + 682341/745039054078046*y^3)
      (x ^ 1 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 35).div_const (70)).add ((((hasDerivAt_id x).pow 33).const_mul (-8)).div_const (65))).add ((((hasDerivAt_id x).pow 31).const_mul (44)).div_const (91))).add ((((hasDerivAt_id x).pow 29).const_mul (-2728)).div_const (2379))).add ((((hasDerivAt_id x).pow 27).const_mul (19778)).div_const (10797))).add ((((hasDerivAt_id x).pow 25).const_mul (-712008)).div_const (341905))).add ((((hasDerivAt_id x).pow 23).const_mul (118668)).div_const (68381))).add ((((hasDerivAt_id x).pow 21).const_mul (-27293640)).div_const (25369351))).add ((((hasDerivAt_id x).pow 19).const_mul (30705345)).div_const (61611281))).add ((((hasDerivAt_id x).pow 17).const_mul (-27293640)).div_const (158892251))).add ((((hasDerivAt_id x).pow 15).const_mul (2729364)).div_const (62755763))).add ((((hasDerivAt_id x).pow 13).const_mul (-496248)).div_const (62755763))).add ((((hasDerivAt_id x).pow 11).const_mul (2688010)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 9).const_mul (-9097880)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 7).const_mul (40940460)).div_const (10068095325379))).add ((((hasDerivAt_id x).pow 5).const_mul (-5458728)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 3).const_mul (682341)).div_const (745039054078046)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/72*y^36 - 132/1105*y^34 + 341/728*y^32 - 39556/35685*y^30 + 89001/50386*y^28 - 1780020/888953*y^26 + 227447/136762*y^24 - 3721860/3624193*y^22 + 6141069/12970796*y^20 - 4548940/28039809*y^18 + 10235115/251023052*y^16 - 3225612/439290341*y^14 + 14784055/16190986854*y^12 - 8188092/110638410169*y^10 + 10235115/2876598664394*y^8 - 4548940/53217075291289*y^6 + 2047023/2980156216312184*y^4)
      (x ^ 2 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 36).div_const (72)).add ((((hasDerivAt_id x).pow 34).const_mul (-132)).div_const (1105))).add ((((hasDerivAt_id x).pow 32).const_mul (341)).div_const (728))).add ((((hasDerivAt_id x).pow 30).const_mul (-39556)).div_const (35685))).add ((((hasDerivAt_id x).pow 28).const_mul (89001)).div_const (50386))).add ((((hasDerivAt_id x).pow 26).const_mul (-1780020)).div_const (888953))).add ((((hasDerivAt_id x).pow 24).const_mul (227447)).div_const (136762))).add ((((hasDerivAt_id x).pow 22).const_mul (-3721860)).div_const (3624193))).add ((((hasDerivAt_id x).pow 20).const_mul (6141069)).div_const (12970796))).add ((((hasDerivAt_id x).pow 18).const_mul (-4548940)).div_const (28039809))).add ((((hasDerivAt_id x).pow 16).const_mul (10235115)).div_const (251023052))).add ((((hasDerivAt_id x).pow 14).const_mul (-3225612)).div_const (439290341))).add ((((hasDerivAt_id x).pow 12).const_mul (14784055)).div_const (16190986854))).add ((((hasDerivAt_id x).pow 10).const_mul (-8188092)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 8).const_mul (10235115)).div_const (2876598664394))).add ((((hasDerivAt_id x).pow 6).const_mul (-4548940)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 4).const_mul (2047023)).div_const (2980156216312184)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/74*y^37 - 264/2275*y^35 + 124/273*y^33 - 2552/2379*y^31 + 6138/3599*y^29 - 395560/205143*y^27 + 2729364/1709525*y^25 - 3560040/3624193*y^23 + 10235115/22698893*y^21 - 27293640/177585457*y^19 + 40940460/1066847971*y^17 - 2150408/313778815*y^15 + 2274470/2698497809*y^13 - 7443720/110638410169*y^11 + 4548940/1438299332197*y^9 - 27293640/372519527039023*y^7 + 2047023/3725195270390230*y^5)
      (x ^ 3 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 37).div_const (74)).add ((((hasDerivAt_id x).pow 35).const_mul (-264)).div_const (2275))).add ((((hasDerivAt_id x).pow 33).const_mul (124)).div_const (273))).add ((((hasDerivAt_id x).pow 31).const_mul (-2552)).div_const (2379))).add ((((hasDerivAt_id x).pow 29).const_mul (6138)).div_const (3599))).add ((((hasDerivAt_id x).pow 27).const_mul (-395560)).div_const (205143))).add ((((hasDerivAt_id x).pow 25).const_mul (2729364)).div_const (1709525))).add ((((hasDerivAt_id x).pow 23).const_mul (-3560040)).div_const (3624193))).add ((((hasDerivAt_id x).pow 21).const_mul (10235115)).div_const (22698893))).add ((((hasDerivAt_id x).pow 19).const_mul (-27293640)).div_const (177585457))).add ((((hasDerivAt_id x).pow 17).const_mul (40940460)).div_const (1066847971))).add ((((hasDerivAt_id x).pow 15).const_mul (-2150408)).div_const (313778815))).add ((((hasDerivAt_id x).pow 13).const_mul (2274470)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 11).const_mul (-7443720)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 9).const_mul (4548940)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 7).const_mul (-27293640)).div_const (372519527039023))).add ((((hasDerivAt_id x).pow 5).const_mul (2047023)).div_const (3725195270390230)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/76*y^38 - 22/195*y^36 + 682/1547*y^34 - 9889/9516*y^32 + 29667/17995*y^30 - 890010/478667*y^28 + 1364682/888953*y^26 - 3411705/3624193*y^24 + 2791395/6485398*y^22 - 1364682/9346603*y^20 + 2274470/62755763*y^18 - 806403/125511526*y^16 + 14784055/18889484663*y^14 - 6823410/110638410169*y^12 + 4094046/1438299332197*y^10 - 3411705/53217075291289*y^8 + 682341/1490078108156092*y^6)
      (x ^ 4 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 38).div_const (76)).add ((((hasDerivAt_id x).pow 36).const_mul (-22)).div_const (195))).add ((((hasDerivAt_id x).pow 34).const_mul (682)).div_const (1547))).add ((((hasDerivAt_id x).pow 32).const_mul (-9889)).div_const (9516))).add ((((hasDerivAt_id x).pow 30).const_mul (29667)).div_const (17995))).add ((((hasDerivAt_id x).pow 28).const_mul (-890010)).div_const (478667))).add ((((hasDerivAt_id x).pow 26).const_mul (1364682)).div_const (888953))).add ((((hasDerivAt_id x).pow 24).const_mul (-3411705)).div_const (3624193))).add ((((hasDerivAt_id x).pow 22).const_mul (2791395)).div_const (6485398))).add ((((hasDerivAt_id x).pow 20).const_mul (-1364682)).div_const (9346603))).add ((((hasDerivAt_id x).pow 18).const_mul (2274470)).div_const (62755763))).add ((((hasDerivAt_id x).pow 16).const_mul (-806403)).div_const (125511526))).add ((((hasDerivAt_id x).pow 14).const_mul (14784055)).div_const (18889484663))).add ((((hasDerivAt_id x).pow 12).const_mul (-6823410)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 10).const_mul (4094046)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 8).const_mul (-3411705)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 6).const_mul (682341)).div_const (1490078108156092)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/78*y^39 - 264/2405*y^37 + 1364/3185*y^35 - 7192/7137*y^33 + 5742/3599*y^31 - 122760/68381*y^29 + 909788/615429*y^27 - 16376184/18120965*y^25 + 1335015/3242699*y^23 - 9097880/65426221*y^21 + 40940460/1192359497*y^19 - 6451224/1066847971*y^17 + 5913622/8095493427*y^15 - 81880920/1438299332197*y^13 + 3721860/1438299332197*y^11 - 9097880/159651225873867*y^9 + 2047023/5215273378546322*y^7)
      (x ^ 5 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 39).div_const (78)).add ((((hasDerivAt_id x).pow 37).const_mul (-264)).div_const (2405))).add ((((hasDerivAt_id x).pow 35).const_mul (1364)).div_const (3185))).add ((((hasDerivAt_id x).pow 33).const_mul (-7192)).div_const (7137))).add ((((hasDerivAt_id x).pow 31).const_mul (5742)).div_const (3599))).add ((((hasDerivAt_id x).pow 29).const_mul (-122760)).div_const (68381))).add ((((hasDerivAt_id x).pow 27).const_mul (909788)).div_const (615429))).add ((((hasDerivAt_id x).pow 25).const_mul (-16376184)).div_const (18120965))).add ((((hasDerivAt_id x).pow 23).const_mul (1335015)).div_const (3242699))).add ((((hasDerivAt_id x).pow 21).const_mul (-9097880)).div_const (65426221))).add ((((hasDerivAt_id x).pow 19).const_mul (40940460)).div_const (1192359497))).add ((((hasDerivAt_id x).pow 17).const_mul (-6451224)).div_const (1066847971))).add ((((hasDerivAt_id x).pow 15).const_mul (5913622)).div_const (8095493427))).add ((((hasDerivAt_id x).pow 13).const_mul (-81880920)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 11).const_mul (3721860)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 9).const_mul (-9097880)).div_const (159651225873867))).add ((((hasDerivAt_id x).pow 7).const_mul (2047023)).div_const (5215273378546322)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/80*y^40 - 132/1235*y^38 + 341/819*y^36 - 39556/40443*y^34 + 89001/57584*y^32 - 118668/68381*y^30 + 682341/478667*y^28 - 40940460/47114509*y^26 + 10235115/25941592*y^24 - 1240620/9346603*y^22 + 2047023/62755763*y^20 - 1075204/188267289*y^18 + 14784055/21587982472*y^16 - 40940460/774468871183*y^14 + 3411705/1438299332197*y^12 - 2729364/53217075291289*y^10 + 2047023/5960312432624368*y^8)
      (x ^ 6 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 40).div_const (80)).add ((((hasDerivAt_id x).pow 38).const_mul (-132)).div_const (1235))).add ((((hasDerivAt_id x).pow 36).const_mul (341)).div_const (819))).add ((((hasDerivAt_id x).pow 34).const_mul (-39556)).div_const (40443))).add ((((hasDerivAt_id x).pow 32).const_mul (89001)).div_const (57584))).add ((((hasDerivAt_id x).pow 30).const_mul (-118668)).div_const (68381))).add ((((hasDerivAt_id x).pow 28).const_mul (682341)).div_const (478667))).add ((((hasDerivAt_id x).pow 26).const_mul (-40940460)).div_const (47114509))).add ((((hasDerivAt_id x).pow 24).const_mul (10235115)).div_const (25941592))).add ((((hasDerivAt_id x).pow 22).const_mul (-1240620)).div_const (9346603))).add ((((hasDerivAt_id x).pow 20).const_mul (2047023)).div_const (62755763))).add ((((hasDerivAt_id x).pow 18).const_mul (-1075204)).div_const (188267289))).add ((((hasDerivAt_id x).pow 16).const_mul (14784055)).div_const (21587982472))).add ((((hasDerivAt_id x).pow 14).const_mul (-40940460)).div_const (774468871183))).add ((((hasDerivAt_id x).pow 12).const_mul (3411705)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 10).const_mul (-2729364)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 8).const_mul (2047023)).div_const (5960312432624368)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/82*y^41 - 88/845*y^39 + 1364/3367*y^37 - 79112/83265*y^35 + 5394/3599*y^33 - 114840/68381*y^31 + 94116/68381*y^29 - 9097880/10872579*y^27 + 6141069/16213495*y^25 - 1186680/9346603*y^23 + 13646820/439290341*y^21 - 6451224/1192359497*y^19 + 29568110/45874462753*y^17 - 5458728/110638410169*y^15 + 40940460/18697891318561*y^13 - 2481240/53217075291289*y^11 + 227447/745039054078046*y^9)
      (x ^ 7 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 41).div_const (82)).add ((((hasDerivAt_id x).pow 39).const_mul (-88)).div_const (845))).add ((((hasDerivAt_id x).pow 37).const_mul (1364)).div_const (3367))).add ((((hasDerivAt_id x).pow 35).const_mul (-79112)).div_const (83265))).add ((((hasDerivAt_id x).pow 33).const_mul (5394)).div_const (3599))).add ((((hasDerivAt_id x).pow 31).const_mul (-114840)).div_const (68381))).add ((((hasDerivAt_id x).pow 29).const_mul (94116)).div_const (68381))).add ((((hasDerivAt_id x).pow 27).const_mul (-9097880)).div_const (10872579))).add ((((hasDerivAt_id x).pow 25).const_mul (6141069)).div_const (16213495))).add ((((hasDerivAt_id x).pow 23).const_mul (-1186680)).div_const (9346603))).add ((((hasDerivAt_id x).pow 21).const_mul (13646820)).div_const (439290341))).add ((((hasDerivAt_id x).pow 19).const_mul (-6451224)).div_const (1192359497))).add ((((hasDerivAt_id x).pow 17).const_mul (29568110)).div_const (45874462753))).add ((((hasDerivAt_id x).pow 15).const_mul (-5458728)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 13).const_mul (40940460)).div_const (18697891318561))).add ((((hasDerivAt_id x).pow 11).const_mul (-2481240)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 9).const_mul (227447)).div_const (745039054078046)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/84*y^42 - 33/325*y^40 + 682/1729*y^38 - 19778/21411*y^36 + 89001/61183*y^34 - 445005/273524*y^32 + 454894/341905*y^30 - 20470230/25369351*y^28 + 30705345/84310174*y^26 - 1137235/9346603*y^24 + 1860930/62755763*y^22 - 1612806/313778815*y^20 + 14784055/24286480281*y^18 - 10235115/221276820338*y^16 + 20470230/10068095325379*y^14 - 2274470/53217075291289*y^12 + 2047023/7450390540780460*y^10)
      (x ^ 8 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 42).div_const (84)).add ((((hasDerivAt_id x).pow 40).const_mul (-33)).div_const (325))).add ((((hasDerivAt_id x).pow 38).const_mul (682)).div_const (1729))).add ((((hasDerivAt_id x).pow 36).const_mul (-19778)).div_const (21411))).add ((((hasDerivAt_id x).pow 34).const_mul (89001)).div_const (61183))).add ((((hasDerivAt_id x).pow 32).const_mul (-445005)).div_const (273524))).add ((((hasDerivAt_id x).pow 30).const_mul (454894)).div_const (341905))).add ((((hasDerivAt_id x).pow 28).const_mul (-20470230)).div_const (25369351))).add ((((hasDerivAt_id x).pow 26).const_mul (30705345)).div_const (84310174))).add ((((hasDerivAt_id x).pow 24).const_mul (-1137235)).div_const (9346603))).add ((((hasDerivAt_id x).pow 22).const_mul (1860930)).div_const (62755763))).add ((((hasDerivAt_id x).pow 20).const_mul (-1612806)).div_const (313778815))).add ((((hasDerivAt_id x).pow 18).const_mul (14784055)).div_const (24286480281))).add ((((hasDerivAt_id x).pow 16).const_mul (-10235115)).div_const (221276820338))).add ((((hasDerivAt_id x).pow 14).const_mul (20470230)).div_const (10068095325379))).add ((((hasDerivAt_id x).pow 12).const_mul (-2274470)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 10).const_mul (2047023)).div_const (7450390540780460)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/86*y^43 - 264/2665*y^41 + 1364/3549*y^39 - 79112/88023*y^37 + 178002/125965*y^35 - 107880/68381*y^33 + 88044/68381*y^31 - 2823480/3624193*y^29 + 1137235/3242699*y^27 - 5458728/46733015*y^25 + 1780020/62755763*y^23 - 2150408/439290341*y^21 + 29568110/51271458371*y^19 - 81880920/1880852972873*y^17 + 2729364/1438299332197*y^15 - 27293640/691821978786757*y^13 + 186093/745039054078046*y^11)
      (x ^ 9 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 43).div_const (86)).add ((((hasDerivAt_id x).pow 41).const_mul (-264)).div_const (2665))).add ((((hasDerivAt_id x).pow 39).const_mul (1364)).div_const (3549))).add ((((hasDerivAt_id x).pow 37).const_mul (-79112)).div_const (88023))).add ((((hasDerivAt_id x).pow 35).const_mul (178002)).div_const (125965))).add ((((hasDerivAt_id x).pow 33).const_mul (-107880)).div_const (68381))).add ((((hasDerivAt_id x).pow 31).const_mul (88044)).div_const (68381))).add ((((hasDerivAt_id x).pow 29).const_mul (-2823480)).div_const (3624193))).add ((((hasDerivAt_id x).pow 27).const_mul (1137235)).div_const (3242699))).add ((((hasDerivAt_id x).pow 25).const_mul (-5458728)).div_const (46733015))).add ((((hasDerivAt_id x).pow 23).const_mul (1780020)).div_const (62755763))).add ((((hasDerivAt_id x).pow 21).const_mul (-2150408)).div_const (439290341))).add ((((hasDerivAt_id x).pow 19).const_mul (29568110)).div_const (51271458371))).add ((((hasDerivAt_id x).pow 17).const_mul (-81880920)).div_const (1880852972873))).add ((((hasDerivAt_id x).pow 15).const_mul (2729364)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 13).const_mul (-27293640)).div_const (691821978786757))).add ((((hasDerivAt_id x).pow 11).const_mul (186093)).div_const (745039054078046)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/88*y^44 - 44/455*y^42 + 341/910*y^40 - 39556/45201*y^38 + 9889/7198*y^36 - 1780020/1162477*y^34 + 682341/547048*y^32 - 2729364/3624193*y^30 + 30705345/90795572*y^28 - 13646820/121505839*y^26 + 3411705/125511526*y^24 - 3225612/690313393*y^22 + 2956811/5396995618*y^20 - 4548940/110638410169*y^18 + 10235115/5753197328788*y^16 - 13646820/372519527039023*y^14 + 682341/2980156216312184*y^12)
      (x ^ 10 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 44).div_const (88)).add ((((hasDerivAt_id x).pow 42).const_mul (-44)).div_const (455))).add ((((hasDerivAt_id x).pow 40).const_mul (341)).div_const (910))).add ((((hasDerivAt_id x).pow 38).const_mul (-39556)).div_const (45201))).add ((((hasDerivAt_id x).pow 36).const_mul (9889)).div_const (7198))).add ((((hasDerivAt_id x).pow 34).const_mul (-1780020)).div_const (1162477))).add ((((hasDerivAt_id x).pow 32).const_mul (682341)).div_const (547048))).add ((((hasDerivAt_id x).pow 30).const_mul (-2729364)).div_const (3624193))).add ((((hasDerivAt_id x).pow 28).const_mul (30705345)).div_const (90795572))).add ((((hasDerivAt_id x).pow 26).const_mul (-13646820)).div_const (121505839))).add ((((hasDerivAt_id x).pow 24).const_mul (3411705)).div_const (125511526))).add ((((hasDerivAt_id x).pow 22).const_mul (-3225612)).div_const (690313393))).add ((((hasDerivAt_id x).pow 20).const_mul (2956811)).div_const (5396995618))).add ((((hasDerivAt_id x).pow 18).const_mul (-4548940)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 16).const_mul (10235115)).div_const (5753197328788))).add ((((hasDerivAt_id x).pow 14).const_mul (-13646820)).div_const (372519527039023))).add ((((hasDerivAt_id x).pow 12).const_mul (682341)).div_const (2980156216312184)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/90*y^45 - 264/2795*y^43 + 1364/3731*y^41 - 79112/92781*y^39 + 178002/133163*y^37 - 712008/478667*y^35 + 82708/68381*y^33 - 2641320/3624193*y^31 + 1058805/3242699*y^29 - 9097880/84119427*y^27 + 8188092/313778815*y^25 - 280488/62755763*y^23 + 29568110/56668453989*y^21 - 81880920/2102129793211*y^19 + 40940460/24451088647349*y^17 - 1819576/53217075291289*y^15 + 2047023/9685507703014598*y^13)
      (x ^ 11 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 45).div_const (90)).add ((((hasDerivAt_id x).pow 43).const_mul (-264)).div_const (2795))).add ((((hasDerivAt_id x).pow 41).const_mul (1364)).div_const (3731))).add ((((hasDerivAt_id x).pow 39).const_mul (-79112)).div_const (92781))).add ((((hasDerivAt_id x).pow 37).const_mul (178002)).div_const (133163))).add ((((hasDerivAt_id x).pow 35).const_mul (-712008)).div_const (478667))).add ((((hasDerivAt_id x).pow 33).const_mul (82708)).div_const (68381))).add ((((hasDerivAt_id x).pow 31).const_mul (-2641320)).div_const (3624193))).add ((((hasDerivAt_id x).pow 29).const_mul (1058805)).div_const (3242699))).add ((((hasDerivAt_id x).pow 27).const_mul (-9097880)).div_const (84119427))).add ((((hasDerivAt_id x).pow 25).const_mul (8188092)).div_const (313778815))).add ((((hasDerivAt_id x).pow 23).const_mul (-280488)).div_const (62755763))).add ((((hasDerivAt_id x).pow 21).const_mul (29568110)).div_const (56668453989))).add ((((hasDerivAt_id x).pow 19).const_mul (-81880920)).div_const (2102129793211))).add ((((hasDerivAt_id x).pow 17).const_mul (40940460)).div_const (24451088647349))).add ((((hasDerivAt_id x).pow 15).const_mul (-1819576)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 13).const_mul (2047023)).div_const (9685507703014598)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/92*y^46 - 6/65*y^44 + 682/1911*y^42 - 9889/11895*y^40 + 89001/68381*y^38 - 98890/68381*y^36 + 1364682/1162477*y^34 - 10235115/14496772*y^32 + 2047023/6485398*y^30 - 6823410/65426221*y^28 + 20470230/815824919*y^26 - 268801/62755763*y^24 + 1344005/2698497809*y^22 - 4094046/110638410169*y^20 + 2274470/1438299332197*y^18 - 3411705/106434150582578*y^16 + 2047023/10430546757092644*y^14)
      (x ^ 12 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 46).div_const (92)).add ((((hasDerivAt_id x).pow 44).const_mul (-6)).div_const (65))).add ((((hasDerivAt_id x).pow 42).const_mul (682)).div_const (1911))).add ((((hasDerivAt_id x).pow 40).const_mul (-9889)).div_const (11895))).add ((((hasDerivAt_id x).pow 38).const_mul (89001)).div_const (68381))).add ((((hasDerivAt_id x).pow 36).const_mul (-98890)).div_const (68381))).add ((((hasDerivAt_id x).pow 34).const_mul (1364682)).div_const (1162477))).add ((((hasDerivAt_id x).pow 32).const_mul (-10235115)).div_const (14496772))).add ((((hasDerivAt_id x).pow 30).const_mul (2047023)).div_const (6485398))).add ((((hasDerivAt_id x).pow 28).const_mul (-6823410)).div_const (65426221))).add ((((hasDerivAt_id x).pow 26).const_mul (20470230)).div_const (815824919))).add ((((hasDerivAt_id x).pow 24).const_mul (-268801)).div_const (62755763))).add ((((hasDerivAt_id x).pow 22).const_mul (1344005)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 20).const_mul (-4094046)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 18).const_mul (2274470)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 16).const_mul (-3411705)).div_const (106434150582578))).add ((((hasDerivAt_id x).pow 14).const_mul (2047023)).div_const (10430546757092644)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/94*y^47 - 88/975*y^45 + 1364/3913*y^43 - 79112/97539*y^41 + 59334/46787*y^39 - 3560040/2530097*y^37 + 2729364/2393335*y^35 - 2481240/3624193*y^33 + 990495/3242699*y^31 - 941160/9346603*y^29 + 4548940/188267289*y^27 - 6451224/1568894075*y^25 + 1285570/2698497809*y^23 - 27293640/774468871183*y^21 + 40940460/27327687311743*y^19 - 27293640/904690279951913*y^17 + 682341/3725195270390230*y^15)
      (x ^ 13 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 47).div_const (94)).add ((((hasDerivAt_id x).pow 45).const_mul (-88)).div_const (975))).add ((((hasDerivAt_id x).pow 43).const_mul (1364)).div_const (3913))).add ((((hasDerivAt_id x).pow 41).const_mul (-79112)).div_const (97539))).add ((((hasDerivAt_id x).pow 39).const_mul (59334)).div_const (46787))).add ((((hasDerivAt_id x).pow 37).const_mul (-3560040)).div_const (2530097))).add ((((hasDerivAt_id x).pow 35).const_mul (2729364)).div_const (2393335))).add ((((hasDerivAt_id x).pow 33).const_mul (-2481240)).div_const (3624193))).add ((((hasDerivAt_id x).pow 31).const_mul (990495)).div_const (3242699))).add ((((hasDerivAt_id x).pow 29).const_mul (-941160)).div_const (9346603))).add ((((hasDerivAt_id x).pow 27).const_mul (4548940)).div_const (188267289))).add ((((hasDerivAt_id x).pow 25).const_mul (-6451224)).div_const (1568894075))).add ((((hasDerivAt_id x).pow 23).const_mul (1285570)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 21).const_mul (-27293640)).div_const (774468871183))).add ((((hasDerivAt_id x).pow 19).const_mul (40940460)).div_const (27327687311743))).add ((((hasDerivAt_id x).pow 17).const_mul (-27293640)).div_const (904690279951913))).add ((((hasDerivAt_id x).pow 15).const_mul (682341)).div_const (3725195270390230)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/96*y^48 - 132/1495*y^46 + 31/91*y^44 - 39556/49959*y^42 + 89001/71980*y^40 - 1780020/1299239*y^38 + 227447/205143*y^36 - 40940460/61611281*y^34 + 30705345/103766368*y^32 - 909788/9346603*y^30 + 10235115/439290341*y^28 - 248124/62755763*y^26 + 14784055/32381973708*y^24 - 3721860/110638410169*y^22 + 2047023/1438299332197*y^20 - 4548940/159651225873867*y^18 + 2047023/11920624865248736*y^16)
      (x ^ 14 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 48).div_const (96)).add ((((hasDerivAt_id x).pow 46).const_mul (-132)).div_const (1495))).add ((((hasDerivAt_id x).pow 44).const_mul (31)).div_const (91))).add ((((hasDerivAt_id x).pow 42).const_mul (-39556)).div_const (49959))).add ((((hasDerivAt_id x).pow 40).const_mul (89001)).div_const (71980))).add ((((hasDerivAt_id x).pow 38).const_mul (-1780020)).div_const (1299239))).add ((((hasDerivAt_id x).pow 36).const_mul (227447)).div_const (205143))).add ((((hasDerivAt_id x).pow 34).const_mul (-40940460)).div_const (61611281))).add ((((hasDerivAt_id x).pow 32).const_mul (30705345)).div_const (103766368))).add ((((hasDerivAt_id x).pow 30).const_mul (-909788)).div_const (9346603))).add ((((hasDerivAt_id x).pow 28).const_mul (10235115)).div_const (439290341))).add ((((hasDerivAt_id x).pow 26).const_mul (-248124)).div_const (62755763))).add ((((hasDerivAt_id x).pow 24).const_mul (14784055)).div_const (32381973708))).add ((((hasDerivAt_id x).pow 22).const_mul (-3721860)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 20).const_mul (2047023)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 18).const_mul (-4548940)).div_const (159651225873867))).add ((((hasDerivAt_id x).pow 16).const_mul (2047023)).div_const (11920624865248736)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/98*y^49 - 264/3055*y^47 + 1364/4095*y^45 - 79112/102297*y^43 + 178002/147559*y^41 - 1186680/888953*y^39 + 2729364/2530097*y^37 - 16376184/25369351*y^35 + 930465/3242699*y^33 - 880440/9346603*y^31 + 1411740/62755763*y^29 - 2150408/564801867*y^27 + 5913622/13492489045*y^25 - 3560040/110638410169*y^23 + 13646820/10068095325379*y^21 - 27293640/1011124430534491*y^19 + 2047023/12665663919326782*y^17)
      (x ^ 15 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 49).div_const (98)).add ((((hasDerivAt_id x).pow 47).const_mul (-264)).div_const (3055))).add ((((hasDerivAt_id x).pow 45).const_mul (1364)).div_const (4095))).add ((((hasDerivAt_id x).pow 43).const_mul (-79112)).div_const (102297))).add ((((hasDerivAt_id x).pow 41).const_mul (178002)).div_const (147559))).add ((((hasDerivAt_id x).pow 39).const_mul (-1186680)).div_const (888953))).add ((((hasDerivAt_id x).pow 37).const_mul (2729364)).div_const (2530097))).add ((((hasDerivAt_id x).pow 35).const_mul (-16376184)).div_const (25369351))).add ((((hasDerivAt_id x).pow 33).const_mul (930465)).div_const (3242699))).add ((((hasDerivAt_id x).pow 31).const_mul (-880440)).div_const (9346603))).add ((((hasDerivAt_id x).pow 29).const_mul (1411740)).div_const (62755763))).add ((((hasDerivAt_id x).pow 27).const_mul (-2150408)).div_const (564801867))).add ((((hasDerivAt_id x).pow 25).const_mul (5913622)).div_const (13492489045))).add ((((hasDerivAt_id x).pow 23).const_mul (-3560040)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 21).const_mul (13646820)).div_const (10068095325379))).add ((((hasDerivAt_id x).pow 19).const_mul (-27293640)).div_const (1011124430534491))).add ((((hasDerivAt_id x).pow 17).const_mul (2047023)).div_const (12665663919326782)))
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
  have h : ∀ x, HasDerivAt (fun y : ℝ => 1/100*y^50 - 11/130*y^48 + 682/2093*y^46 - 1798/2379*y^44 + 29667/25193*y^42 - 89001/68381*y^40 + 1364682/1299239*y^38 - 2274470/3624193*y^36 + 30705345/110251766*y^34 - 3411705/37386412*y^32 + 1364682/62755763*y^30 - 1612806/439290341*y^28 + 1137235/2698497809*y^26 - 3411705/110638410169*y^24 + 1860930/1438299332197*y^22 - 1364682/53217075291289*y^20 + 227447/1490078108156092*y^18)
      (x ^ 16 * (basis x / 2)) x := by
    intro x
    unfold basis
    have hterm := (((((((((((((((((((hasDerivAt_id x).pow 50).div_const (100)).add ((((hasDerivAt_id x).pow 48).const_mul (-11)).div_const (130))).add ((((hasDerivAt_id x).pow 46).const_mul (682)).div_const (2093))).add ((((hasDerivAt_id x).pow 44).const_mul (-1798)).div_const (2379))).add ((((hasDerivAt_id x).pow 42).const_mul (29667)).div_const (25193))).add ((((hasDerivAt_id x).pow 40).const_mul (-89001)).div_const (68381))).add ((((hasDerivAt_id x).pow 38).const_mul (1364682)).div_const (1299239))).add ((((hasDerivAt_id x).pow 36).const_mul (-2274470)).div_const (3624193))).add ((((hasDerivAt_id x).pow 34).const_mul (30705345)).div_const (110251766))).add ((((hasDerivAt_id x).pow 32).const_mul (-3411705)).div_const (37386412))).add ((((hasDerivAt_id x).pow 30).const_mul (1364682)).div_const (62755763))).add ((((hasDerivAt_id x).pow 28).const_mul (-1612806)).div_const (439290341))).add ((((hasDerivAt_id x).pow 26).const_mul (1137235)).div_const (2698497809))).add ((((hasDerivAt_id x).pow 24).const_mul (-3411705)).div_const (110638410169))).add ((((hasDerivAt_id x).pow 22).const_mul (1860930)).div_const (1438299332197))).add ((((hasDerivAt_id x).pow 20).const_mul (-1364682)).div_const (53217075291289))).add ((((hasDerivAt_id x).pow 18).const_mul (227447)).div_const (1490078108156092)))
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

#print axioms TritriginticLegendreCap.basis_moment16
