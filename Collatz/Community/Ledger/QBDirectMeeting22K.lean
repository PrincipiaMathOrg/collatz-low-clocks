import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, K: new classes mod 65536

lean-e, 2026-12-16. Shard K of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22K

open CollatzConjecture.QBDirectMeeting

theorem meet22_33609 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (33609 + 65536 * k)) = 1594323 * k + 817625 ∧
    shortcutStep^[22] (9 * (82 + 576 * (33609 + 65536 * k)) - 1) = 1594323 * k + 817625 := by
  constructor
  · have arg_eq : 82 + 576 * (33609 + 65536 * k) = 37748736 * k + 19358866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19358866) = 18874368 * k + 9679433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9679433) = 28311552 * k + 14519150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14519150) = 14155776 * k + 7259575 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7259575) = 21233664 * k + 10889363 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10889363) = 31850496 * k + 16334045 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16334045) = 47775744 * k + 24501068 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 24501068) = 23887872 * k + 12250534 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12250534) = 11943936 * k + 6125267 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6125267) = 17915904 * k + 9187901 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9187901) = 26873856 * k + 13781852 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13781852) = 13436928 * k + 6890926 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6890926) = 6718464 * k + 3445463 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3445463) = 10077696 * k + 5168195 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5168195) = 15116544 * k + 7752293 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7752293) = 22674816 * k + 11628440 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11628440) = 11337408 * k + 5814220 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5814220) = 5668704 * k + 2907110 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2907110) = 2834352 * k + 1453555 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1453555) = 4251528 * k + 2180333 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2180333) = 6377292 * k + 3270500 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3270500) = 3188646 * k + 1635250 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1635250) = 1594323 * k + 817625 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (33609 + 65536 * k)) - 1 = 339738624 * k + 174229793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 174229793) = 509607936 * k + 261344690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 261344690) = 254803968 * k + 130672345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 130672345) = 382205952 * k + 196008518 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 196008518) = 191102976 * k + 98004259 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 98004259) = 286654464 * k + 147006389 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 147006389) = 429981696 * k + 220509584 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 220509584) = 214990848 * k + 110254792 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 110254792) = 107495424 * k + 55127396 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 55127396) = 53747712 * k + 27563698 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 27563698) = 26873856 * k + 13781849 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13781849) = 40310784 * k + 20672774 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20672774) = 20155392 * k + 10336387 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10336387) = 30233088 * k + 15504581 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15504581) = 45349632 * k + 23256872 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 23256872) = 22674816 * k + 11628436 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11628436) = 11337408 * k + 5814218 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5814218) = 5668704 * k + 2907109 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2907109) = 8503056 * k + 4360664 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4360664) = 4251528 * k + 2180332 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2180332) = 2125764 * k + 1090166 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1090166) = 1062882 * k + 545083 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 545083) = 1594323 * k + 817625 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_34313 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (34313 + 65536 * k)) = 1594323 * k + 834752 ∧
    shortcutStep^[22] (9 * (82 + 576 * (34313 + 65536 * k)) - 1) = 1594323 * k + 834752 := by
  constructor
  · have arg_eq : 82 + 576 * (34313 + 65536 * k) = 37748736 * k + 19764370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19764370) = 18874368 * k + 9882185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9882185) = 28311552 * k + 14823278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14823278) = 14155776 * k + 7411639 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7411639) = 21233664 * k + 11117459 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11117459) = 31850496 * k + 16676189 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16676189) = 47775744 * k + 25014284 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 25014284) = 23887872 * k + 12507142 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12507142) = 11943936 * k + 6253571 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6253571) = 17915904 * k + 9380357 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9380357) = 26873856 * k + 14070536 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14070536) = 13436928 * k + 7035268 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 7035268) = 6718464 * k + 3517634 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3517634) = 3359232 * k + 1758817 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1758817) = 5038848 * k + 2638226 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2638226) = 2519424 * k + 1319113 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1319113) = 3779136 * k + 1978670 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1978670) = 1889568 * k + 989335 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 989335) = 2834352 * k + 1484003 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1484003) = 4251528 * k + 2226005 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2226005) = 6377292 * k + 3339008 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3339008) = 3188646 * k + 1669504 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1669504) = 1594323 * k + 834752 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (34313 + 65536 * k)) - 1 = 339738624 * k + 177879329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 177879329) = 509607936 * k + 266818994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 266818994) = 254803968 * k + 133409497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 133409497) = 382205952 * k + 200114246 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 200114246) = 191102976 * k + 100057123 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 100057123) = 286654464 * k + 150085685 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 150085685) = 429981696 * k + 225128528 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 225128528) = 214990848 * k + 112564264 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 112564264) = 107495424 * k + 56282132 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 56282132) = 53747712 * k + 28141066 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 28141066) = 26873856 * k + 14070533 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14070533) = 40310784 * k + 21105800 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 21105800) = 20155392 * k + 10552900 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10552900) = 10077696 * k + 5276450 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5276450) = 5038848 * k + 2638225 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2638225) = 7558272 * k + 3957338 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3957338) = 3779136 * k + 1978669 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1978669) = 5668704 * k + 2968004 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2968004) = 2834352 * k + 1484002 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1484002) = 1417176 * k + 742001 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 742001) = 2125764 * k + 1113002 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1113002) = 1062882 * k + 556501 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 556501) = 1594323 * k + 834752 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_35132 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (35132 + 65536 * k)) = 14348907 * k + 7692077 ∧
    shortcutStep^[22] (9 * (82 + 576 * (35132 + 65536 * k)) - 1) = 14348907 * k + 7692077 := by
  constructor
  · have arg_eq : 82 + 576 * (35132 + 65536 * k) = 37748736 * k + 20236114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20236114) = 18874368 * k + 10118057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10118057) = 28311552 * k + 15177086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15177086) = 14155776 * k + 7588543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7588543) = 21233664 * k + 11382815 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11382815) = 31850496 * k + 17074223 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17074223) = 47775744 * k + 25611335 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 25611335) = 71663616 * k + 38417003 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 38417003) = 107495424 * k + 57625505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 57625505) = 161243136 * k + 86438258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 86438258) = 80621568 * k + 43219129 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 43219129) = 120932352 * k + 64828694 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 64828694) = 60466176 * k + 32414347 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 32414347) = 90699264 * k + 48621521 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 48621521) = 136048896 * k + 72932282 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 72932282) = 68024448 * k + 36466141 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 36466141) = 102036672 * k + 54699212 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 54699212) = 51018336 * k + 27349606 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 27349606) = 25509168 * k + 13674803 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 13674803) = 38263752 * k + 20512205 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 20512205) = 57395628 * k + 30768308 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 30768308) = 28697814 * k + 15384154 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 15384154) = 14348907 * k + 7692077 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (35132 + 65536 * k)) - 1 = 339738624 * k + 182125025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 182125025) = 509607936 * k + 273187538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 273187538) = 254803968 * k + 136593769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 136593769) = 382205952 * k + 204890654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 204890654) = 191102976 * k + 102445327 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 102445327) = 286654464 * k + 153667991 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 153667991) = 429981696 * k + 230501987 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 230501987) = 644972544 * k + 345752981 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 345752981) = 967458816 * k + 518629472 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 518629472) = 483729408 * k + 259314736 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 259314736) = 241864704 * k + 129657368 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 129657368) = 120932352 * k + 64828684 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 64828684) = 60466176 * k + 32414342 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 32414342) = 30233088 * k + 16207171 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16207171) = 45349632 * k + 24310757 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24310757) = 68024448 * k + 36466136 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 36466136) = 34012224 * k + 18233068 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18233068) = 17006112 * k + 9116534 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9116534) = 8503056 * k + 4558267 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4558267) = 12754584 * k + 6837401 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6837401) = 19131876 * k + 10256102 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10256102) = 9565938 * k + 5128051 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5128051) = 14348907 * k + 7692077 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_35454 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (35454 + 65536 * k)) = 4782969 * k + 2587526 ∧
    shortcutStep^[22] (9 * (82 + 576 * (35454 + 65536 * k)) - 1) = 4782969 * k + 2587526 := by
  constructor
  · have arg_eq : 82 + 576 * (35454 + 65536 * k) = 37748736 * k + 20421586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20421586) = 18874368 * k + 10210793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10210793) = 28311552 * k + 15316190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15316190) = 14155776 * k + 7658095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7658095) = 21233664 * k + 11487143 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11487143) = 31850496 * k + 17230715 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17230715) = 47775744 * k + 25846073 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 25846073) = 71663616 * k + 38769110 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 38769110) = 35831808 * k + 19384555 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 19384555) = 53747712 * k + 29076833 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29076833) = 80621568 * k + 43615250 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 43615250) = 40310784 * k + 21807625 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 21807625) = 60466176 * k + 32711438 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 32711438) = 30233088 * k + 16355719 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16355719) = 45349632 * k + 24533579 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24533579) = 68024448 * k + 36800369 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 36800369) = 102036672 * k + 55200554 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 55200554) = 51018336 * k + 27600277 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 27600277) = 76527504 * k + 41400416 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 41400416) = 38263752 * k + 20700208 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 20700208) = 19131876 * k + 10350104 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10350104) = 9565938 * k + 5175052 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5175052) = 4782969 * k + 2587526 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (35454 + 65536 * k)) - 1 = 339738624 * k + 183794273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 183794273) = 509607936 * k + 275691410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 275691410) = 254803968 * k + 137845705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 137845705) = 382205952 * k + 206768558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 206768558) = 191102976 * k + 103384279 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 103384279) = 286654464 * k + 155076419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 155076419) = 429981696 * k + 232614629 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 232614629) = 644972544 * k + 348921944 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 348921944) = 322486272 * k + 174460972 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 174460972) = 161243136 * k + 87230486 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 87230486) = 80621568 * k + 43615243 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 43615243) = 120932352 * k + 65422865 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 65422865) = 181398528 * k + 98134298 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 98134298) = 90699264 * k + 49067149 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 49067149) = 136048896 * k + 73600724 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 73600724) = 68024448 * k + 36800362 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 36800362) = 34012224 * k + 18400181 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18400181) = 51018336 * k + 27600272 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 27600272) = 25509168 * k + 13800136 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 13800136) = 12754584 * k + 6900068 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6900068) = 6377292 * k + 3450034 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3450034) = 3188646 * k + 1725017 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1725017) = 4782969 * k + 2587526 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_35686 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (35686 + 65536 * k)) = 4782969 * k + 2604458 ∧
    shortcutStep^[22] (9 * (82 + 576 * (35686 + 65536 * k)) - 1) = 4782969 * k + 2604458 := by
  constructor
  · have arg_eq : 82 + 576 * (35686 + 65536 * k) = 37748736 * k + 20555218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20555218) = 18874368 * k + 10277609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10277609) = 28311552 * k + 15416414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15416414) = 14155776 * k + 7708207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7708207) = 21233664 * k + 11562311 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11562311) = 31850496 * k + 17343467 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17343467) = 47775744 * k + 26015201 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26015201) = 71663616 * k + 39022802 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 39022802) = 35831808 * k + 19511401 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 19511401) = 53747712 * k + 29267102 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29267102) = 26873856 * k + 14633551 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14633551) = 40310784 * k + 21950327 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 21950327) = 60466176 * k + 32925491 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 32925491) = 90699264 * k + 49388237 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 49388237) = 136048896 * k + 74082356 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 74082356) = 68024448 * k + 37041178 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 37041178) = 34012224 * k + 18520589 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18520589) = 51018336 * k + 27780884 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 27780884) = 25509168 * k + 13890442 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 13890442) = 12754584 * k + 6945221 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6945221) = 19131876 * k + 10417832 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10417832) = 9565938 * k + 5208916 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5208916) = 4782969 * k + 2604458 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (35686 + 65536 * k)) - 1 = 339738624 * k + 184996961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 184996961) = 509607936 * k + 277495442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 277495442) = 254803968 * k + 138747721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 138747721) = 382205952 * k + 208121582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 208121582) = 191102976 * k + 104060791 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 104060791) = 286654464 * k + 156091187 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 156091187) = 429981696 * k + 234136781 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 234136781) = 644972544 * k + 351205172 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 351205172) = 322486272 * k + 175602586 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 175602586) = 161243136 * k + 87801293 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 87801293) = 241864704 * k + 131701940 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 131701940) = 120932352 * k + 65850970 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 65850970) = 60466176 * k + 32925485 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 32925485) = 90699264 * k + 49388228 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 49388228) = 45349632 * k + 24694114 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24694114) = 22674816 * k + 12347057 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12347057) = 34012224 * k + 18520586 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18520586) = 17006112 * k + 9260293 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9260293) = 25509168 * k + 13890440 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 13890440) = 12754584 * k + 6945220 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6945220) = 6377292 * k + 3472610 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3472610) = 3188646 * k + 1736305 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1736305) = 4782969 * k + 2604458 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_36080 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (36080 + 65536 * k)) = 4782969 * k + 2633213 ∧
    shortcutStep^[22] (9 * (82 + 576 * (36080 + 65536 * k)) - 1) = 4782969 * k + 2633213 := by
  constructor
  · have arg_eq : 82 + 576 * (36080 + 65536 * k) = 37748736 * k + 20782162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20782162) = 18874368 * k + 10391081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10391081) = 28311552 * k + 15586622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15586622) = 14155776 * k + 7793311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7793311) = 21233664 * k + 11689967 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11689967) = 31850496 * k + 17534951 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17534951) = 47775744 * k + 26302427 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26302427) = 71663616 * k + 39453641 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 39453641) = 107495424 * k + 59180462 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 59180462) = 53747712 * k + 29590231 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29590231) = 80621568 * k + 44385347 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 44385347) = 120932352 * k + 66578021 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 66578021) = 181398528 * k + 99867032 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 99867032) = 90699264 * k + 49933516 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 49933516) = 45349632 * k + 24966758 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24966758) = 22674816 * k + 12483379 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12483379) = 34012224 * k + 18725069 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18725069) = 51018336 * k + 28087604 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 28087604) = 25509168 * k + 14043802 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14043802) = 12754584 * k + 7021901 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7021901) = 19131876 * k + 10532852 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10532852) = 9565938 * k + 5266426 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5266426) = 4782969 * k + 2633213 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (36080 + 65536 * k)) - 1 = 339738624 * k + 187039457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 187039457) = 509607936 * k + 280559186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 280559186) = 254803968 * k + 140279593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 140279593) = 382205952 * k + 210419390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 210419390) = 191102976 * k + 105209695 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 105209695) = 286654464 * k + 157814543 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 157814543) = 429981696 * k + 236721815 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 236721815) = 644972544 * k + 355082723 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 355082723) = 967458816 * k + 532624085 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 532624085) = 1451188224 * k + 798936128 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 798936128) = 725594112 * k + 399468064 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 399468064) = 362797056 * k + 199734032 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 199734032) = 181398528 * k + 99867016 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 99867016) = 90699264 * k + 49933508 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 49933508) = 45349632 * k + 24966754 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24966754) = 22674816 * k + 12483377 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12483377) = 34012224 * k + 18725066 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 18725066) = 17006112 * k + 9362533 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9362533) = 25509168 * k + 14043800 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14043800) = 12754584 * k + 7021900 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7021900) = 6377292 * k + 3510950 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3510950) = 3188646 * k + 1755475 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1755475) = 4782969 * k + 2633213 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_36121 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (36121 + 65536 * k)) = 14348907 * k + 7908617 ∧
    shortcutStep^[22] (9 * (82 + 576 * (36121 + 65536 * k)) - 1) = 14348907 * k + 7908617 := by
  constructor
  · have arg_eq : 82 + 576 * (36121 + 65536 * k) = 37748736 * k + 20805778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20805778) = 18874368 * k + 10402889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10402889) = 28311552 * k + 15604334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15604334) = 14155776 * k + 7802167 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7802167) = 21233664 * k + 11703251 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11703251) = 31850496 * k + 17554877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17554877) = 47775744 * k + 26332316 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26332316) = 23887872 * k + 13166158 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 13166158) = 11943936 * k + 6583079 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6583079) = 17915904 * k + 9874619 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9874619) = 26873856 * k + 14811929 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14811929) = 40310784 * k + 22217894 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22217894) = 20155392 * k + 11108947 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11108947) = 30233088 * k + 16663421 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16663421) = 45349632 * k + 24995132 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24995132) = 22674816 * k + 12497566 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12497566) = 11337408 * k + 6248783 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6248783) = 17006112 * k + 9373175 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9373175) = 25509168 * k + 14059763 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14059763) = 38263752 * k + 21089645 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 21089645) = 57395628 * k + 31634468 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 31634468) = 28697814 * k + 15817234 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 15817234) = 14348907 * k + 7908617 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (36121 + 65536 * k)) - 1 = 339738624 * k + 187252001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 187252001) = 509607936 * k + 280878002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 280878002) = 254803968 * k + 140439001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 140439001) = 382205952 * k + 210658502 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 210658502) = 191102976 * k + 105329251 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 105329251) = 286654464 * k + 157993877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 157993877) = 429981696 * k + 236990816 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 236990816) = 214990848 * k + 118495408 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 118495408) = 107495424 * k + 59247704 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 59247704) = 53747712 * k + 29623852 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29623852) = 26873856 * k + 14811926 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14811926) = 13436928 * k + 7405963 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 7405963) = 20155392 * k + 11108945 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11108945) = 30233088 * k + 16663418 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16663418) = 15116544 * k + 8331709 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8331709) = 22674816 * k + 12497564 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12497564) = 11337408 * k + 6248782 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6248782) = 5668704 * k + 3124391 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3124391) = 8503056 * k + 4686587 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4686587) = 12754584 * k + 7029881 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7029881) = 19131876 * k + 10544822 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10544822) = 9565938 * k + 5272411 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5272411) = 14348907 * k + 7908617 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_36313 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (36313 + 65536 * k)) = 14348907 * k + 7950656 ∧
    shortcutStep^[22] (9 * (82 + 576 * (36313 + 65536 * k)) - 1) = 14348907 * k + 7950656 := by
  constructor
  · have arg_eq : 82 + 576 * (36313 + 65536 * k) = 37748736 * k + 20916370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20916370) = 18874368 * k + 10458185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10458185) = 28311552 * k + 15687278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15687278) = 14155776 * k + 7843639 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7843639) = 21233664 * k + 11765459 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11765459) = 31850496 * k + 17648189 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17648189) = 47775744 * k + 26472284 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26472284) = 23887872 * k + 13236142 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 13236142) = 11943936 * k + 6618071 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6618071) = 17915904 * k + 9927107 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9927107) = 26873856 * k + 14890661 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14890661) = 40310784 * k + 22335992 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22335992) = 20155392 * k + 11167996 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11167996) = 10077696 * k + 5583998 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5583998) = 5038848 * k + 2791999 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2791999) = 7558272 * k + 4187999 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4187999) = 11337408 * k + 6281999 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6281999) = 17006112 * k + 9422999 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9422999) = 25509168 * k + 14134499 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14134499) = 38263752 * k + 21201749 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 21201749) = 57395628 * k + 31802624 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 31802624) = 28697814 * k + 15901312 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 15901312) = 14348907 * k + 7950656 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (36313 + 65536 * k)) - 1 = 339738624 * k + 188247329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 188247329) = 509607936 * k + 282370994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 282370994) = 254803968 * k + 141185497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 141185497) = 382205952 * k + 211778246 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 211778246) = 191102976 * k + 105889123 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 105889123) = 286654464 * k + 158833685 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 158833685) = 429981696 * k + 238250528 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 238250528) = 214990848 * k + 119125264 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 119125264) = 107495424 * k + 59562632 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 59562632) = 53747712 * k + 29781316 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29781316) = 26873856 * k + 14890658 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14890658) = 13436928 * k + 7445329 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 7445329) = 20155392 * k + 11167994 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11167994) = 10077696 * k + 5583997 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5583997) = 15116544 * k + 8375996 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8375996) = 7558272 * k + 4187998 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4187998) = 3779136 * k + 2093999 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2093999) = 5668704 * k + 3140999 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3140999) = 8503056 * k + 4711499 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4711499) = 12754584 * k + 7067249 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7067249) = 19131876 * k + 10600874 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10600874) = 9565938 * k + 5300437 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5300437) = 14348907 * k + 7950656 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_36446 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (36446 + 65536 * k)) = 4782969 * k + 2659925 ∧
    shortcutStep^[22] (9 * (82 + 576 * (36446 + 65536 * k)) - 1) = 4782969 * k + 2659925 := by
  constructor
  · have arg_eq : 82 + 576 * (36446 + 65536 * k) = 37748736 * k + 20992978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20992978) = 18874368 * k + 10496489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10496489) = 28311552 * k + 15744734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15744734) = 14155776 * k + 7872367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7872367) = 21233664 * k + 11808551 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11808551) = 31850496 * k + 17712827 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17712827) = 47775744 * k + 26569241 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26569241) = 71663616 * k + 39853862 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 39853862) = 35831808 * k + 19926931 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 19926931) = 53747712 * k + 29890397 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 29890397) = 80621568 * k + 44835596 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 44835596) = 40310784 * k + 22417798 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22417798) = 20155392 * k + 11208899 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11208899) = 30233088 * k + 16813349 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16813349) = 45349632 * k + 25220024 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 25220024) = 22674816 * k + 12610012 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12610012) = 11337408 * k + 6305006 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6305006) = 5668704 * k + 3152503 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3152503) = 8503056 * k + 4728755 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4728755) = 12754584 * k + 7093133 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7093133) = 19131876 * k + 10639700 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10639700) = 9565938 * k + 5319850 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5319850) = 4782969 * k + 2659925 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (36446 + 65536 * k)) - 1 = 339738624 * k + 188936801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 188936801) = 509607936 * k + 283405202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 283405202) = 254803968 * k + 141702601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 141702601) = 382205952 * k + 212553902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 212553902) = 191102976 * k + 106276951 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 106276951) = 286654464 * k + 159415427 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 159415427) = 429981696 * k + 239123141 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 239123141) = 644972544 * k + 358684712 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 358684712) = 322486272 * k + 179342356 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 179342356) = 161243136 * k + 89671178 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 89671178) = 80621568 * k + 44835589 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 44835589) = 120932352 * k + 67253384 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 67253384) = 60466176 * k + 33626692 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 33626692) = 30233088 * k + 16813346 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16813346) = 15116544 * k + 8406673 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8406673) = 22674816 * k + 12610010 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12610010) = 11337408 * k + 6305005 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6305005) = 17006112 * k + 9457508 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9457508) = 8503056 * k + 4728754 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4728754) = 4251528 * k + 2364377 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2364377) = 6377292 * k + 3546566 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3546566) = 3188646 * k + 1773283 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1773283) = 4782969 * k + 2659925 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_36868 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (36868 + 65536 * k)) = 4782969 * k + 2690723 ∧
    shortcutStep^[22] (9 * (82 + 576 * (36868 + 65536 * k)) - 1) = 4782969 * k + 2690723 := by
  constructor
  · have arg_eq : 82 + 576 * (36868 + 65536 * k) = 37748736 * k + 21236050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21236050) = 18874368 * k + 10618025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10618025) = 28311552 * k + 15927038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15927038) = 14155776 * k + 7963519 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7963519) = 21233664 * k + 11945279 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11945279) = 31850496 * k + 17917919 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17917919) = 47775744 * k + 26876879 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 26876879) = 71663616 * k + 40315319 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 40315319) = 107495424 * k + 60472979 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 60472979) = 161243136 * k + 90709469 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 90709469) = 241864704 * k + 136064204 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 136064204) = 120932352 * k + 68032102 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 68032102) = 60466176 * k + 34016051 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34016051) = 90699264 * k + 51024077 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 51024077) = 136048896 * k + 76536116 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 76536116) = 68024448 * k + 38268058 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 38268058) = 34012224 * k + 19134029 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 19134029) = 51018336 * k + 28701044 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 28701044) = 25509168 * k + 14350522 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14350522) = 12754584 * k + 7175261 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7175261) = 19131876 * k + 10762892 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10762892) = 9565938 * k + 5381446 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5381446) = 4782969 * k + 2690723 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (36868 + 65536 * k)) - 1 = 339738624 * k + 191124449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 191124449) = 509607936 * k + 286686674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 286686674) = 254803968 * k + 143343337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 143343337) = 382205952 * k + 215015006 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 215015006) = 191102976 * k + 107507503 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 107507503) = 286654464 * k + 161261255 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 161261255) = 429981696 * k + 241891883 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 241891883) = 644972544 * k + 362837825 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 362837825) = 967458816 * k + 544256738 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 544256738) = 483729408 * k + 272128369 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 272128369) = 725594112 * k + 408192554 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 408192554) = 362797056 * k + 204096277 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 204096277) = 544195584 * k + 306144416 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 306144416) = 272097792 * k + 153072208 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 153072208) = 136048896 * k + 76536104 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 76536104) = 68024448 * k + 38268052 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 38268052) = 34012224 * k + 19134026 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 19134026) = 17006112 * k + 9567013 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9567013) = 25509168 * k + 14350520 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14350520) = 12754584 * k + 7175260 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7175260) = 6377292 * k + 3587630 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3587630) = 3188646 * k + 1793815 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1793815) = 4782969 * k + 2690723 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_37094 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (37094 + 65536 * k)) = 4782969 * k + 2707217 ∧
    shortcutStep^[22] (9 * (82 + 576 * (37094 + 65536 * k)) - 1) = 4782969 * k + 2707217 := by
  constructor
  · have arg_eq : 82 + 576 * (37094 + 65536 * k) = 37748736 * k + 21366226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21366226) = 18874368 * k + 10683113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10683113) = 28311552 * k + 16024670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16024670) = 14155776 * k + 8012335 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8012335) = 21233664 * k + 12018503 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12018503) = 31850496 * k + 18027755 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18027755) = 47775744 * k + 27041633 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 27041633) = 71663616 * k + 40562450 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 40562450) = 35831808 * k + 20281225 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 20281225) = 53747712 * k + 30421838 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 30421838) = 26873856 * k + 15210919 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 15210919) = 40310784 * k + 22816379 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22816379) = 60466176 * k + 34224569 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34224569) = 90699264 * k + 51336854 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 51336854) = 45349632 * k + 25668427 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 25668427) = 68024448 * k + 38502641 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 38502641) = 102036672 * k + 57753962 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 57753962) = 51018336 * k + 28876981 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 28876981) = 76527504 * k + 43315472 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 43315472) = 38263752 * k + 21657736 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 21657736) = 19131876 * k + 10828868 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10828868) = 9565938 * k + 5414434 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5414434) = 4782969 * k + 2707217 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (37094 + 65536 * k)) - 1 = 339738624 * k + 192296033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 192296033) = 509607936 * k + 288444050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 288444050) = 254803968 * k + 144222025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 144222025) = 382205952 * k + 216333038 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 216333038) = 191102976 * k + 108166519 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 108166519) = 286654464 * k + 162249779 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 162249779) = 429981696 * k + 243374669 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 243374669) = 644972544 * k + 365062004 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 365062004) = 322486272 * k + 182531002 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 182531002) = 161243136 * k + 91265501 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 91265501) = 241864704 * k + 136898252 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 136898252) = 120932352 * k + 68449126 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 68449126) = 60466176 * k + 34224563 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34224563) = 90699264 * k + 51336845 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 51336845) = 136048896 * k + 77005268 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 77005268) = 68024448 * k + 38502634 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 38502634) = 34012224 * k + 19251317 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 19251317) = 51018336 * k + 28876976 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 28876976) = 25509168 * k + 14438488 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14438488) = 12754584 * k + 7219244 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7219244) = 6377292 * k + 3609622 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3609622) = 3188646 * k + 1804811 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1804811) = 4782969 * k + 2707217 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_37308 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (37308 + 65536 * k)) = 43046721 * k + 24505517 ∧
    shortcutStep^[22] (9 * (82 + 576 * (37308 + 65536 * k)) - 1) = 43046721 * k + 24505517 := by
  constructor
  · have arg_eq : 82 + 576 * (37308 + 65536 * k) = 37748736 * k + 21489490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21489490) = 18874368 * k + 10744745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10744745) = 28311552 * k + 16117118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16117118) = 14155776 * k + 8058559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8058559) = 21233664 * k + 12087839 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12087839) = 31850496 * k + 18131759 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18131759) = 47775744 * k + 27197639 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 27197639) = 71663616 * k + 40796459 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 40796459) = 107495424 * k + 61194689 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 61194689) = 161243136 * k + 91792034 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 91792034) = 80621568 * k + 45896017 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 45896017) = 120932352 * k + 68844026 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 68844026) = 60466176 * k + 34422013 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34422013) = 90699264 * k + 51633020 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 51633020) = 45349632 * k + 25816510 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 25816510) = 22674816 * k + 12908255 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12908255) = 34012224 * k + 19362383 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 19362383) = 51018336 * k + 29043575 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 29043575) = 76527504 * k + 43565363 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 43565363) = 114791256 * k + 65348045 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 65348045) = 172186884 * k + 98022068 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (172186884 * k + 98022068) = 86093442 * k + 49011034 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (86093442 * k + 49011034) = 43046721 * k + 24505517 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (37308 + 65536 * k)) - 1 = 339738624 * k + 193405409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 193405409) = 509607936 * k + 290108114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 290108114) = 254803968 * k + 145054057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 145054057) = 382205952 * k + 217581086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 217581086) = 191102976 * k + 108790543 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 108790543) = 286654464 * k + 163185815 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 163185815) = 429981696 * k + 244778723 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 244778723) = 644972544 * k + 367168085 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 367168085) = 967458816 * k + 550752128 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 550752128) = 483729408 * k + 275376064 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 275376064) = 241864704 * k + 137688032 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 137688032) = 120932352 * k + 68844016 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 68844016) = 60466176 * k + 34422008 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34422008) = 30233088 * k + 17211004 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 17211004) = 15116544 * k + 8605502 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8605502) = 7558272 * k + 4302751 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4302751) = 11337408 * k + 6454127 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6454127) = 17006112 * k + 9681191 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9681191) = 25509168 * k + 14521787 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 14521787) = 38263752 * k + 21782681 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 21782681) = 57395628 * k + 32674022 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 32674022) = 28697814 * k + 16337011 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 16337011) = 43046721 * k + 24505517 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_37329 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (37329 + 65536 * k)) = 531441 * k + 302708 ∧
    shortcutStep^[22] (9 * (82 + 576 * (37329 + 65536 * k)) - 1) = 531441 * k + 302708 := by
  constructor
  · have arg_eq : 82 + 576 * (37329 + 65536 * k) = 37748736 * k + 21501586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21501586) = 18874368 * k + 10750793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10750793) = 28311552 * k + 16126190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16126190) = 14155776 * k + 8063095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8063095) = 21233664 * k + 12094643 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12094643) = 31850496 * k + 18141965 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18141965) = 47775744 * k + 27212948 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 27212948) = 23887872 * k + 13606474 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 13606474) = 11943936 * k + 6803237 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6803237) = 17915904 * k + 10204856 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 10204856) = 8957952 * k + 5102428 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5102428) = 4478976 * k + 2551214 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2551214) = 2239488 * k + 1275607 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1275607) = 3359232 * k + 1913411 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1913411) = 5038848 * k + 2870117 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2870117) = 7558272 * k + 4305176 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4305176) = 3779136 * k + 2152588 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2152588) = 1889568 * k + 1076294 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1076294) = 944784 * k + 538147 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 538147) = 1417176 * k + 807221 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 807221) = 2125764 * k + 1210832 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1210832) = 1062882 * k + 605416 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 605416) = 531441 * k + 302708 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (37329 + 65536 * k)) - 1 = 339738624 * k + 193514273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 193514273) = 509607936 * k + 290271410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 290271410) = 254803968 * k + 145135705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 145135705) = 382205952 * k + 217703558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 217703558) = 191102976 * k + 108851779 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 108851779) = 286654464 * k + 163277669 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 163277669) = 429981696 * k + 244916504 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 244916504) = 214990848 * k + 122458252 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 122458252) = 107495424 * k + 61229126 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 61229126) = 53747712 * k + 30614563 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 30614563) = 80621568 * k + 45921845 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 45921845) = 120932352 * k + 68882768 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 68882768) = 60466176 * k + 34441384 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34441384) = 30233088 * k + 17220692 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 17220692) = 15116544 * k + 8610346 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8610346) = 7558272 * k + 4305173 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4305173) = 11337408 * k + 6457760 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6457760) = 5668704 * k + 3228880 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3228880) = 2834352 * k + 1614440 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1614440) = 1417176 * k + 807220 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 807220) = 708588 * k + 403610 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 403610) = 354294 * k + 201805 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 201805) = 531441 * k + 302708 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_37628 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (37628 + 65536 * k)) = 4782969 * k + 2746190 ∧
    shortcutStep^[22] (9 * (82 + 576 * (37628 + 65536 * k)) - 1) = 4782969 * k + 2746190 := by
  constructor
  · have arg_eq : 82 + 576 * (37628 + 65536 * k) = 37748736 * k + 21673810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21673810) = 18874368 * k + 10836905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10836905) = 28311552 * k + 16255358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16255358) = 14155776 * k + 8127679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8127679) = 21233664 * k + 12191519 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12191519) = 31850496 * k + 18287279 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18287279) = 47775744 * k + 27430919 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 27430919) = 71663616 * k + 41146379 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 41146379) = 107495424 * k + 61719569 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 61719569) = 161243136 * k + 92579354 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 92579354) = 80621568 * k + 46289677 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 46289677) = 120932352 * k + 69434516 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 69434516) = 60466176 * k + 34717258 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34717258) = 30233088 * k + 17358629 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 17358629) = 45349632 * k + 26037944 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 26037944) = 22674816 * k + 13018972 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13018972) = 11337408 * k + 6509486 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6509486) = 5668704 * k + 3254743 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3254743) = 8503056 * k + 4882115 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4882115) = 12754584 * k + 7323173 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7323173) = 19131876 * k + 10984760 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 10984760) = 9565938 * k + 5492380 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5492380) = 4782969 * k + 2746190 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (37628 + 65536 * k)) - 1 = 339738624 * k + 195064289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 195064289) = 509607936 * k + 292596434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 292596434) = 254803968 * k + 146298217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 146298217) = 382205952 * k + 219447326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 219447326) = 191102976 * k + 109723663 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 109723663) = 286654464 * k + 164585495 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 164585495) = 429981696 * k + 246878243 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 246878243) = 644972544 * k + 370317365 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 370317365) = 967458816 * k + 555476048 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 555476048) = 483729408 * k + 277738024 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 277738024) = 241864704 * k + 138869012 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 138869012) = 120932352 * k + 69434506 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 69434506) = 60466176 * k + 34717253 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 34717253) = 90699264 * k + 52075880 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 52075880) = 45349632 * k + 26037940 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 26037940) = 22674816 * k + 13018970 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13018970) = 11337408 * k + 6509485 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6509485) = 17006112 * k + 9764228 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 9764228) = 8503056 * k + 4882114 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4882114) = 4251528 * k + 2441057 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2441057) = 6377292 * k + 3661586 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3661586) = 3188646 * k + 1830793 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1830793) = 4782969 * k + 2746190 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_37773 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (37773 + 65536 * k)) = 4782969 * k + 2756774 ∧
    shortcutStep^[22] (9 * (82 + 576 * (37773 + 65536 * k)) - 1) = 4782969 * k + 2756774 := by
  constructor
  · have arg_eq : 82 + 576 * (37773 + 65536 * k) = 37748736 * k + 21757330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21757330) = 18874368 * k + 10878665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10878665) = 28311552 * k + 16317998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16317998) = 14155776 * k + 8158999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8158999) = 21233664 * k + 12238499 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12238499) = 31850496 * k + 18357749 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18357749) = 47775744 * k + 27536624 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 27536624) = 23887872 * k + 13768312 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 13768312) = 11943936 * k + 6884156 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6884156) = 5971968 * k + 3442078 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3442078) = 2985984 * k + 1721039 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 1721039) = 4478976 * k + 2581559 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2581559) = 6718464 * k + 3872339 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3872339) = 10077696 * k + 5808509 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5808509) = 15116544 * k + 8712764 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8712764) = 7558272 * k + 4356382 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4356382) = 3779136 * k + 2178191 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2178191) = 5668704 * k + 3267287 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3267287) = 8503056 * k + 4900931 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4900931) = 12754584 * k + 7351397 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7351397) = 19131876 * k + 11027096 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11027096) = 9565938 * k + 5513548 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5513548) = 4782969 * k + 2756774 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (37773 + 65536 * k)) - 1 = 339738624 * k + 195815969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 195815969) = 509607936 * k + 293723954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 293723954) = 254803968 * k + 146861977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 146861977) = 382205952 * k + 220292966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 220292966) = 191102976 * k + 110146483 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 110146483) = 286654464 * k + 165219725 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 165219725) = 429981696 * k + 247829588 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 247829588) = 214990848 * k + 123914794 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 123914794) = 107495424 * k + 61957397 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 61957397) = 161243136 * k + 92936096 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 92936096) = 80621568 * k + 46468048 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 46468048) = 40310784 * k + 23234024 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 23234024) = 20155392 * k + 11617012 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11617012) = 10077696 * k + 5808506 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5808506) = 5038848 * k + 2904253 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2904253) = 7558272 * k + 4356380 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4356380) = 3779136 * k + 2178190 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2178190) = 1889568 * k + 1089095 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1089095) = 2834352 * k + 1633643 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1633643) = 4251528 * k + 2450465 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2450465) = 6377292 * k + 3675698 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3675698) = 3188646 * k + 1837849 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1837849) = 4782969 * k + 2756774 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22K
