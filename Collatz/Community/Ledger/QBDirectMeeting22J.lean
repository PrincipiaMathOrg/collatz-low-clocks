import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, J: new classes mod 65536

lean-e, 2026-12-16. Shard J of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22J

open CollatzConjecture.QBDirectMeeting

theorem meet22_30366 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30366 + 65536 * k)) = 1594323 * k + 738731 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30366 + 65536 * k)) - 1) = 1594323 * k + 738731 := by
  constructor
  · have arg_eq : 82 + 576 * (30366 + 65536 * k) = 37748736 * k + 17490898 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17490898) = 18874368 * k + 8745449 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8745449) = 28311552 * k + 13118174 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13118174) = 14155776 * k + 6559087 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6559087) = 21233664 * k + 9838631 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9838631) = 31850496 * k + 14757947 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14757947) = 47775744 * k + 22136921 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22136921) = 71663616 * k + 33205382 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 33205382) = 35831808 * k + 16602691 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16602691) = 53747712 * k + 24904037 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24904037) = 80621568 * k + 37356056 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37356056) = 40310784 * k + 18678028 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18678028) = 20155392 * k + 9339014 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9339014) = 10077696 * k + 4669507 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4669507) = 15116544 * k + 7004261 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7004261) = 22674816 * k + 10506392 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10506392) = 11337408 * k + 5253196 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5253196) = 5668704 * k + 2626598 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2626598) = 2834352 * k + 1313299 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1313299) = 4251528 * k + 1969949 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1969949) = 6377292 * k + 2954924 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2954924) = 3188646 * k + 1477462 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1477462) = 1594323 * k + 738731 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30366 + 65536 * k)) - 1 = 339738624 * k + 157418081 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 157418081) = 509607936 * k + 236127122 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 236127122) = 254803968 * k + 118063561 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 118063561) = 382205952 * k + 177095342 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 177095342) = 191102976 * k + 88547671 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 88547671) = 286654464 * k + 132821507 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 132821507) = 429981696 * k + 199232261 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 199232261) = 644972544 * k + 298848392 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 298848392) = 322486272 * k + 149424196 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 149424196) = 161243136 * k + 74712098 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 74712098) = 80621568 * k + 37356049 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37356049) = 120932352 * k + 56034074 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 56034074) = 60466176 * k + 28017037 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28017037) = 90699264 * k + 42025556 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 42025556) = 45349632 * k + 21012778 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21012778) = 22674816 * k + 10506389 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10506389) = 34012224 * k + 15759584 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15759584) = 17006112 * k + 7879792 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7879792) = 8503056 * k + 3939896 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3939896) = 4251528 * k + 1969948 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1969948) = 2125764 * k + 984974 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 984974) = 1062882 * k + 492487 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 492487) = 1594323 * k + 738731 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30457 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30457 + 65536 * k)) = 1594323 * k + 740945 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30457 + 65536 * k)) - 1) = 1594323 * k + 740945 := by
  constructor
  · have arg_eq : 82 + 576 * (30457 + 65536 * k) = 37748736 * k + 17543314 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17543314) = 18874368 * k + 8771657 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8771657) = 28311552 * k + 13157486 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13157486) = 14155776 * k + 6578743 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6578743) = 21233664 * k + 9868115 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9868115) = 31850496 * k + 14802173 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14802173) = 47775744 * k + 22203260 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22203260) = 23887872 * k + 11101630 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11101630) = 11943936 * k + 5550815 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5550815) = 17915904 * k + 8326223 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8326223) = 26873856 * k + 12489335 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12489335) = 40310784 * k + 18734003 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18734003) = 60466176 * k + 28101005 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28101005) = 90699264 * k + 42151508 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 42151508) = 45349632 * k + 21075754 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21075754) = 22674816 * k + 10537877 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10537877) = 34012224 * k + 15806816 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15806816) = 17006112 * k + 7903408 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7903408) = 8503056 * k + 3951704 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3951704) = 4251528 * k + 1975852 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1975852) = 2125764 * k + 987926 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 987926) = 1062882 * k + 493963 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 493963) = 1594323 * k + 740945 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30457 + 65536 * k)) - 1 = 339738624 * k + 157889825 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 157889825) = 509607936 * k + 236834738 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 236834738) = 254803968 * k + 118417369 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 118417369) = 382205952 * k + 177626054 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 177626054) = 191102976 * k + 88813027 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 88813027) = 286654464 * k + 133219541 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 133219541) = 429981696 * k + 199829312 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 199829312) = 214990848 * k + 99914656 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 99914656) = 107495424 * k + 49957328 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 49957328) = 53747712 * k + 24978664 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24978664) = 26873856 * k + 12489332 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12489332) = 13436928 * k + 6244666 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6244666) = 6718464 * k + 3122333 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3122333) = 10077696 * k + 4683500 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4683500) = 5038848 * k + 2341750 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2341750) = 2519424 * k + 1170875 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1170875) = 3779136 * k + 1756313 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1756313) = 5668704 * k + 2634470 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2634470) = 2834352 * k + 1317235 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1317235) = 4251528 * k + 1975853 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1975853) = 6377292 * k + 2963780 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2963780) = 3188646 * k + 1481890 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1481890) = 1594323 * k + 740945 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30595 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30595 + 65536 * k)) = 1594323 * k + 744302 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30595 + 65536 * k)) - 1) = 1594323 * k + 744302 := by
  constructor
  · have arg_eq : 82 + 576 * (30595 + 65536 * k) = 37748736 * k + 17622802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17622802) = 18874368 * k + 8811401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8811401) = 28311552 * k + 13217102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13217102) = 14155776 * k + 6608551 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6608551) = 21233664 * k + 9912827 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9912827) = 31850496 * k + 14869241 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14869241) = 47775744 * k + 22303862 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22303862) = 23887872 * k + 11151931 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11151931) = 35831808 * k + 16727897 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16727897) = 53747712 * k + 25091846 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 25091846) = 26873856 * k + 12545923 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12545923) = 40310784 * k + 18818885 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18818885) = 60466176 * k + 28228328 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28228328) = 30233088 * k + 14114164 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14114164) = 15116544 * k + 7057082 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7057082) = 7558272 * k + 3528541 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3528541) = 11337408 * k + 5292812 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5292812) = 5668704 * k + 2646406 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2646406) = 2834352 * k + 1323203 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1323203) = 4251528 * k + 1984805 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1984805) = 6377292 * k + 2977208 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2977208) = 3188646 * k + 1488604 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1488604) = 1594323 * k + 744302 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30595 + 65536 * k)) - 1 = 339738624 * k + 158605217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 158605217) = 509607936 * k + 237907826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 237907826) = 254803968 * k + 118953913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 118953913) = 382205952 * k + 178430870 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 178430870) = 191102976 * k + 89215435 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 89215435) = 286654464 * k + 133823153 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 133823153) = 429981696 * k + 200734730 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 200734730) = 214990848 * k + 100367365 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 100367365) = 322486272 * k + 150551048 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 150551048) = 161243136 * k + 75275524 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 75275524) = 80621568 * k + 37637762 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37637762) = 40310784 * k + 18818881 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18818881) = 60466176 * k + 28228322 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28228322) = 30233088 * k + 14114161 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14114161) = 45349632 * k + 21171242 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21171242) = 22674816 * k + 10585621 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10585621) = 34012224 * k + 15878432 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15878432) = 17006112 * k + 7939216 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7939216) = 8503056 * k + 3969608 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3969608) = 4251528 * k + 1984804 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1984804) = 2125764 * k + 992402 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 992402) = 1062882 * k + 496201 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 496201) = 1594323 * k + 744302 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30766 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30766 + 65536 * k)) = 4782969 * k + 2245385 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30766 + 65536 * k)) - 1) = 4782969 * k + 2245385 := by
  constructor
  · have arg_eq : 82 + 576 * (30766 + 65536 * k) = 37748736 * k + 17721298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17721298) = 18874368 * k + 8860649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8860649) = 28311552 * k + 13290974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13290974) = 14155776 * k + 6645487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6645487) = 21233664 * k + 9968231 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9968231) = 31850496 * k + 14952347 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14952347) = 47775744 * k + 22428521 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22428521) = 71663616 * k + 33642782 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 33642782) = 35831808 * k + 16821391 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16821391) = 53747712 * k + 25232087 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 25232087) = 80621568 * k + 37848131 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37848131) = 120932352 * k + 56772197 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 56772197) = 181398528 * k + 85158296 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 85158296) = 90699264 * k + 42579148 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 42579148) = 45349632 * k + 21289574 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21289574) = 22674816 * k + 10644787 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10644787) = 34012224 * k + 15967181 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15967181) = 51018336 * k + 23950772 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 23950772) = 25509168 * k + 11975386 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 11975386) = 12754584 * k + 5987693 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5987693) = 19131876 * k + 8981540 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8981540) = 9565938 * k + 4490770 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4490770) = 4782969 * k + 2245385 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30766 + 65536 * k)) - 1 = 339738624 * k + 159491681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 159491681) = 509607936 * k + 239237522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 239237522) = 254803968 * k + 119618761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 119618761) = 382205952 * k + 179428142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 179428142) = 191102976 * k + 89714071 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 89714071) = 286654464 * k + 134571107 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 134571107) = 429981696 * k + 201856661 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 201856661) = 644972544 * k + 302784992 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 302784992) = 322486272 * k + 151392496 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 151392496) = 161243136 * k + 75696248 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 75696248) = 80621568 * k + 37848124 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37848124) = 40310784 * k + 18924062 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18924062) = 20155392 * k + 9462031 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9462031) = 30233088 * k + 14193047 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14193047) = 45349632 * k + 21289571 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21289571) = 68024448 * k + 31934357 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 31934357) = 102036672 * k + 47901536 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 47901536) = 51018336 * k + 23950768 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 23950768) = 25509168 * k + 11975384 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 11975384) = 12754584 * k + 5987692 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5987692) = 6377292 * k + 2993846 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2993846) = 3188646 * k + 1496923 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1496923) = 4782969 * k + 2245385 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30928 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30928 + 65536 * k)) = 4782969 * k + 2257208 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30928 + 65536 * k)) - 1) = 4782969 * k + 2257208 := by
  constructor
  · have arg_eq : 82 + 576 * (30928 + 65536 * k) = 37748736 * k + 17814610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17814610) = 18874368 * k + 8907305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8907305) = 28311552 * k + 13360958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13360958) = 14155776 * k + 6680479 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6680479) = 21233664 * k + 10020719 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10020719) = 31850496 * k + 15031079 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15031079) = 47775744 * k + 22546619 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22546619) = 71663616 * k + 33819929 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 33819929) = 107495424 * k + 50729894 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 50729894) = 53747712 * k + 25364947 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 25364947) = 80621568 * k + 38047421 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 38047421) = 120932352 * k + 57071132 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 57071132) = 60466176 * k + 28535566 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28535566) = 30233088 * k + 14267783 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14267783) = 45349632 * k + 21401675 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21401675) = 68024448 * k + 32102513 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 32102513) = 102036672 * k + 48153770 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 48153770) = 51018336 * k + 24076885 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 24076885) = 76527504 * k + 36115328 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 36115328) = 38263752 * k + 18057664 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 18057664) = 19131876 * k + 9028832 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9028832) = 9565938 * k + 4514416 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4514416) = 4782969 * k + 2257208 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30928 + 65536 * k)) - 1 = 339738624 * k + 160331489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 160331489) = 509607936 * k + 240497234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 240497234) = 254803968 * k + 120248617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 120248617) = 382205952 * k + 180372926 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 180372926) = 191102976 * k + 90186463 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 90186463) = 286654464 * k + 135279695 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 135279695) = 429981696 * k + 202919543 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 202919543) = 644972544 * k + 304379315 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 304379315) = 967458816 * k + 456568973 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 456568973) = 1451188224 * k + 684853460 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 684853460) = 725594112 * k + 342426730 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 342426730) = 362797056 * k + 171213365 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 171213365) = 544195584 * k + 256820048 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 256820048) = 272097792 * k + 128410024 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 128410024) = 136048896 * k + 64205012 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 64205012) = 68024448 * k + 32102506 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 32102506) = 34012224 * k + 16051253 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 16051253) = 51018336 * k + 24076880 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 24076880) = 25509168 * k + 12038440 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 12038440) = 12754584 * k + 6019220 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6019220) = 6377292 * k + 3009610 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3009610) = 3188646 * k + 1504805 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1504805) = 4782969 * k + 2257208 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30969 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30969 + 65536 * k)) = 1594323 * k + 753401 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30969 + 65536 * k)) - 1) = 1594323 * k + 753401 := by
  constructor
  · have arg_eq : 82 + 576 * (30969 + 65536 * k) = 37748736 * k + 17838226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17838226) = 18874368 * k + 8919113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8919113) = 28311552 * k + 13378670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13378670) = 14155776 * k + 6689335 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6689335) = 21233664 * k + 10034003 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10034003) = 31850496 * k + 15051005 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15051005) = 47775744 * k + 22576508 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22576508) = 23887872 * k + 11288254 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11288254) = 11943936 * k + 5644127 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5644127) = 17915904 * k + 8466191 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8466191) = 26873856 * k + 12699287 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12699287) = 40310784 * k + 19048931 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 19048931) = 60466176 * k + 28573397 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28573397) = 90699264 * k + 42860096 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 42860096) = 45349632 * k + 21430048 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21430048) = 22674816 * k + 10715024 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10715024) = 11337408 * k + 5357512 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5357512) = 5668704 * k + 2678756 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2678756) = 2834352 * k + 1339378 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1339378) = 1417176 * k + 669689 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 669689) = 2125764 * k + 1004534 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1004534) = 1062882 * k + 502267 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 502267) = 1594323 * k + 753401 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30969 + 65536 * k)) - 1 = 339738624 * k + 160544033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 160544033) = 509607936 * k + 240816050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 240816050) = 254803968 * k + 120408025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 120408025) = 382205952 * k + 180612038 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 180612038) = 191102976 * k + 90306019 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 90306019) = 286654464 * k + 135459029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 135459029) = 429981696 * k + 203188544 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 203188544) = 214990848 * k + 101594272 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 101594272) = 107495424 * k + 50797136 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 50797136) = 53747712 * k + 25398568 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 25398568) = 26873856 * k + 12699284 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12699284) = 13436928 * k + 6349642 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6349642) = 6718464 * k + 3174821 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3174821) = 10077696 * k + 4762232 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4762232) = 5038848 * k + 2381116 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2381116) = 2519424 * k + 1190558 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1190558) = 1259712 * k + 595279 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 595279) = 1889568 * k + 892919 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 892919) = 2834352 * k + 1339379 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1339379) = 4251528 * k + 2009069 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2009069) = 6377292 * k + 3013604 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3013604) = 3188646 * k + 1506802 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1506802) = 1594323 * k + 753401 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_31178 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (31178 + 65536 * k)) = 4782969 * k + 2275454 ∧
    shortcutStep^[22] (9 * (82 + 576 * (31178 + 65536 * k)) - 1) = 4782969 * k + 2275454 := by
  constructor
  · have arg_eq : 82 + 576 * (31178 + 65536 * k) = 37748736 * k + 17958610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17958610) = 18874368 * k + 8979305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8979305) = 28311552 * k + 13468958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13468958) = 14155776 * k + 6734479 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6734479) = 21233664 * k + 10101719 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10101719) = 31850496 * k + 15152579 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15152579) = 47775744 * k + 22728869 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22728869) = 71663616 * k + 34093304 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 34093304) = 35831808 * k + 17046652 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 17046652) = 17915904 * k + 8523326 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8523326) = 8957952 * k + 4261663 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4261663) = 13436928 * k + 6392495 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6392495) = 20155392 * k + 9588743 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9588743) = 30233088 * k + 14383115 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14383115) = 45349632 * k + 21574673 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21574673) = 68024448 * k + 32362010 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 32362010) = 34012224 * k + 16181005 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 16181005) = 51018336 * k + 24271508 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 24271508) = 25509168 * k + 12135754 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 12135754) = 12754584 * k + 6067877 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6067877) = 19131876 * k + 9101816 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9101816) = 9565938 * k + 4550908 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4550908) = 4782969 * k + 2275454 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (31178 + 65536 * k)) - 1 = 339738624 * k + 161627489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 161627489) = 509607936 * k + 242441234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 242441234) = 254803968 * k + 121220617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 121220617) = 382205952 * k + 181830926 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 181830926) = 191102976 * k + 90915463 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 90915463) = 286654464 * k + 136373195 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 136373195) = 429981696 * k + 204559793 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 204559793) = 644972544 * k + 306839690 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 306839690) = 322486272 * k + 153419845 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 153419845) = 483729408 * k + 230129768 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 230129768) = 241864704 * k + 115064884 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 115064884) = 120932352 * k + 57532442 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 57532442) = 60466176 * k + 28766221 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 28766221) = 90699264 * k + 43149332 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 43149332) = 45349632 * k + 21574666 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21574666) = 22674816 * k + 10787333 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10787333) = 34012224 * k + 16181000 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 16181000) = 17006112 * k + 8090500 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8090500) = 8503056 * k + 4045250 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4045250) = 4251528 * k + 2022625 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2022625) = 6377292 * k + 3033938 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3033938) = 3188646 * k + 1516969 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1516969) = 4782969 * k + 2275454 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_31526 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (31526 + 65536 * k)) = 4782969 * k + 2300852 ∧
    shortcutStep^[22] (9 * (82 + 576 * (31526 + 65536 * k)) - 1) = 4782969 * k + 2300852 := by
  constructor
  · have arg_eq : 82 + 576 * (31526 + 65536 * k) = 37748736 * k + 18159058 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 18159058) = 18874368 * k + 9079529 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9079529) = 28311552 * k + 13619294 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13619294) = 14155776 * k + 6809647 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6809647) = 21233664 * k + 10214471 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10214471) = 31850496 * k + 15321707 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15321707) = 47775744 * k + 22982561 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22982561) = 71663616 * k + 34473842 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 34473842) = 35831808 * k + 17236921 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 17236921) = 53747712 * k + 25855382 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 25855382) = 26873856 * k + 12927691 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12927691) = 40310784 * k + 19391537 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 19391537) = 60466176 * k + 29087306 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29087306) = 30233088 * k + 14543653 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14543653) = 45349632 * k + 21815480 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 21815480) = 22674816 * k + 10907740 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10907740) = 11337408 * k + 5453870 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5453870) = 5668704 * k + 2726935 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2726935) = 8503056 * k + 4090403 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4090403) = 12754584 * k + 6135605 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6135605) = 19131876 * k + 9203408 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9203408) = 9565938 * k + 4601704 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4601704) = 4782969 * k + 2300852 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (31526 + 65536 * k)) - 1 = 339738624 * k + 163431521 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 163431521) = 509607936 * k + 245147282 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 245147282) = 254803968 * k + 122573641 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 122573641) = 382205952 * k + 183860462 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 183860462) = 191102976 * k + 91930231 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 91930231) = 286654464 * k + 137895347 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 137895347) = 429981696 * k + 206843021 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 206843021) = 644972544 * k + 310264532 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 310264532) = 322486272 * k + 155132266 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 155132266) = 161243136 * k + 77566133 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 77566133) = 241864704 * k + 116349200 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 116349200) = 120932352 * k + 58174600 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 58174600) = 60466176 * k + 29087300 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29087300) = 30233088 * k + 14543650 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14543650) = 15116544 * k + 7271825 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7271825) = 22674816 * k + 10907738 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10907738) = 11337408 * k + 5453869 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5453869) = 17006112 * k + 8180804 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8180804) = 8503056 * k + 4090402 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4090402) = 4251528 * k + 2045201 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2045201) = 6377292 * k + 3067802 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3067802) = 3188646 * k + 1533901 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1533901) = 4782969 * k + 2300852 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_32067 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (32067 + 65536 * k)) = 4782969 * k + 2340335 ∧
    shortcutStep^[22] (9 * (82 + 576 * (32067 + 65536 * k)) - 1) = 4782969 * k + 2340335 := by
  constructor
  · have arg_eq : 82 + 576 * (32067 + 65536 * k) = 37748736 * k + 18470674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 18470674) = 18874368 * k + 9235337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9235337) = 28311552 * k + 13853006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13853006) = 14155776 * k + 6926503 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6926503) = 21233664 * k + 10389755 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10389755) = 31850496 * k + 15584633 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15584633) = 47775744 * k + 23376950 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 23376950) = 23887872 * k + 11688475 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11688475) = 35831808 * k + 17532713 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 17532713) = 53747712 * k + 26299070 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 26299070) = 26873856 * k + 13149535 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13149535) = 40310784 * k + 19724303 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 19724303) = 60466176 * k + 29586455 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29586455) = 90699264 * k + 44379683 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 44379683) = 136048896 * k + 66569525 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 66569525) = 204073344 * k + 99854288 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 99854288) = 102036672 * k + 49927144 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 49927144) = 51018336 * k + 24963572 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 24963572) = 25509168 * k + 12481786 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 12481786) = 12754584 * k + 6240893 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6240893) = 19131876 * k + 9361340 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9361340) = 9565938 * k + 4680670 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4680670) = 4782969 * k + 2340335 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (32067 + 65536 * k)) - 1 = 339738624 * k + 166236065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 166236065) = 509607936 * k + 249354098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 249354098) = 254803968 * k + 124677049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 124677049) = 382205952 * k + 187015574 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 187015574) = 191102976 * k + 93507787 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 93507787) = 286654464 * k + 140261681 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 140261681) = 429981696 * k + 210392522 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 210392522) = 214990848 * k + 105196261 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 105196261) = 322486272 * k + 157794392 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 157794392) = 161243136 * k + 78897196 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 78897196) = 80621568 * k + 39448598 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 39448598) = 40310784 * k + 19724299 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 19724299) = 60466176 * k + 29586449 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29586449) = 90699264 * k + 44379674 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 44379674) = 45349632 * k + 22189837 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 22189837) = 68024448 * k + 33284756 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 33284756) = 34012224 * k + 16642378 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 16642378) = 17006112 * k + 8321189 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8321189) = 25509168 * k + 12481784 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 12481784) = 12754584 * k + 6240892 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6240892) = 6377292 * k + 3120446 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3120446) = 3188646 * k + 1560223 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1560223) = 4782969 * k + 2340335 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_32319 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (32319 + 65536 * k)) = 14348907 * k + 7076180 ∧
    shortcutStep^[22] (9 * (82 + 576 * (32319 + 65536 * k)) - 1) = 14348907 * k + 7076180 := by
  constructor
  · have arg_eq : 82 + 576 * (32319 + 65536 * k) = 37748736 * k + 18615826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 18615826) = 18874368 * k + 9307913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9307913) = 28311552 * k + 13961870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13961870) = 14155776 * k + 6980935 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6980935) = 21233664 * k + 10471403 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10471403) = 31850496 * k + 15707105 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15707105) = 47775744 * k + 23560658 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 23560658) = 23887872 * k + 11780329 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11780329) = 35831808 * k + 17670494 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 17670494) = 17915904 * k + 8835247 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8835247) = 26873856 * k + 13252871 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13252871) = 40310784 * k + 19879307 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 19879307) = 60466176 * k + 29818961 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29818961) = 90699264 * k + 44728442 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 44728442) = 45349632 * k + 22364221 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 22364221) = 68024448 * k + 33546332 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 33546332) = 34012224 * k + 16773166 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 16773166) = 17006112 * k + 8386583 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8386583) = 25509168 * k + 12579875 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 12579875) = 38263752 * k + 18869813 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 18869813) = 57395628 * k + 28304720 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 28304720) = 28697814 * k + 14152360 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 14152360) = 14348907 * k + 7076180 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (32319 + 65536 * k)) - 1 = 339738624 * k + 167542433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 167542433) = 509607936 * k + 251313650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 251313650) = 254803968 * k + 125656825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 125656825) = 382205952 * k + 188485238 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 188485238) = 191102976 * k + 94242619 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 94242619) = 286654464 * k + 141363929 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 141363929) = 429981696 * k + 212045894 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 212045894) = 214990848 * k + 106022947 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 106022947) = 322486272 * k + 159034421 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 159034421) = 483729408 * k + 238551632 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 238551632) = 241864704 * k + 119275816 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 119275816) = 120932352 * k + 59637908 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 59637908) = 60466176 * k + 29818954 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 29818954) = 30233088 * k + 14909477 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 14909477) = 45349632 * k + 22364216 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 22364216) = 22674816 * k + 11182108 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11182108) = 11337408 * k + 5591054 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5591054) = 5668704 * k + 2795527 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2795527) = 8503056 * k + 4193291 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4193291) = 12754584 * k + 6289937 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6289937) = 19131876 * k + 9434906 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9434906) = 9565938 * k + 4717453 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4717453) = 14348907 * k + 7076180 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_32545 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (32545 + 65536 * k)) = 1594323 * k + 791741 ∧
    shortcutStep^[22] (9 * (82 + 576 * (32545 + 65536 * k)) - 1) = 1594323 * k + 791741 := by
  constructor
  · have arg_eq : 82 + 576 * (32545 + 65536 * k) = 37748736 * k + 18746002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 18746002) = 18874368 * k + 9373001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9373001) = 28311552 * k + 14059502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14059502) = 14155776 * k + 7029751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7029751) = 21233664 * k + 10544627 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10544627) = 31850496 * k + 15816941 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 15816941) = 47775744 * k + 23725412 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 23725412) = 23887872 * k + 11862706 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11862706) = 11943936 * k + 5931353 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5931353) = 17915904 * k + 8897030 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8897030) = 8957952 * k + 4448515 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4448515) = 13436928 * k + 6672773 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6672773) = 20155392 * k + 10009160 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10009160) = 10077696 * k + 5004580 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5004580) = 5038848 * k + 2502290 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2502290) = 2519424 * k + 1251145 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1251145) = 3779136 * k + 1876718 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1876718) = 1889568 * k + 938359 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 938359) = 2834352 * k + 1407539 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1407539) = 4251528 * k + 2111309 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2111309) = 6377292 * k + 3166964 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3166964) = 3188646 * k + 1583482 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1583482) = 1594323 * k + 791741 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (32545 + 65536 * k)) - 1 = 339738624 * k + 168714017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 168714017) = 509607936 * k + 253071026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 253071026) = 254803968 * k + 126535513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 126535513) = 382205952 * k + 189803270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 189803270) = 191102976 * k + 94901635 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 94901635) = 286654464 * k + 142352453 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 142352453) = 429981696 * k + 213528680 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 213528680) = 214990848 * k + 106764340 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 106764340) = 107495424 * k + 53382170 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 53382170) = 53747712 * k + 26691085 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 26691085) = 80621568 * k + 40036628 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 40036628) = 40310784 * k + 20018314 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20018314) = 20155392 * k + 10009157 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10009157) = 30233088 * k + 15013736 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15013736) = 15116544 * k + 7506868 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7506868) = 7558272 * k + 3753434 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3753434) = 3779136 * k + 1876717 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1876717) = 5668704 * k + 2815076 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2815076) = 2834352 * k + 1407538 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1407538) = 1417176 * k + 703769 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 703769) = 2125764 * k + 1055654 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1055654) = 1062882 * k + 527827 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 527827) = 1594323 * k + 791741 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_33001 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (33001 + 65536 * k)) = 4782969 * k + 2408501 ∧
    shortcutStep^[22] (9 * (82 + 576 * (33001 + 65536 * k)) - 1) = 4782969 * k + 2408501 := by
  constructor
  · have arg_eq : 82 + 576 * (33001 + 65536 * k) = 37748736 * k + 19008658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19008658) = 18874368 * k + 9504329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9504329) = 28311552 * k + 14256494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14256494) = 14155776 * k + 7128247 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7128247) = 21233664 * k + 10692371 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10692371) = 31850496 * k + 16038557 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16038557) = 47775744 * k + 24057836 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 24057836) = 23887872 * k + 12028918 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12028918) = 11943936 * k + 6014459 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6014459) = 17915904 * k + 9021689 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9021689) = 26873856 * k + 13532534 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13532534) = 13436928 * k + 6766267 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6766267) = 20155392 * k + 10149401 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10149401) = 30233088 * k + 15224102 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15224102) = 15116544 * k + 7612051 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7612051) = 22674816 * k + 11418077 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11418077) = 34012224 * k + 17127116 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 17127116) = 17006112 * k + 8563558 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8563558) = 8503056 * k + 4281779 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4281779) = 12754584 * k + 6422669 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6422669) = 19131876 * k + 9634004 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9634004) = 9565938 * k + 4817002 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4817002) = 4782969 * k + 2408501 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (33001 + 65536 * k)) - 1 = 339738624 * k + 171077921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 171077921) = 509607936 * k + 256616882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 256616882) = 254803968 * k + 128308441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 128308441) = 382205952 * k + 192462662 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 192462662) = 191102976 * k + 96231331 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 96231331) = 286654464 * k + 144346997 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 144346997) = 429981696 * k + 216520496 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 216520496) = 214990848 * k + 108260248 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 108260248) = 107495424 * k + 54130124 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 54130124) = 53747712 * k + 27065062 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 27065062) = 26873856 * k + 13532531 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13532531) = 40310784 * k + 20298797 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20298797) = 60466176 * k + 30448196 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 30448196) = 30233088 * k + 15224098 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15224098) = 15116544 * k + 7612049 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7612049) = 22674816 * k + 11418074 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11418074) = 11337408 * k + 5709037 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5709037) = 17006112 * k + 8563556 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8563556) = 8503056 * k + 4281778 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4281778) = 4251528 * k + 2140889 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2140889) = 6377292 * k + 3211334 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3211334) = 3188646 * k + 1605667 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1605667) = 4782969 * k + 2408501 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_33023 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (33023 + 65536 * k)) = 1594323 * k + 803369 ∧
    shortcutStep^[22] (9 * (82 + 576 * (33023 + 65536 * k)) - 1) = 1594323 * k + 803369 := by
  constructor
  · have arg_eq : 82 + 576 * (33023 + 65536 * k) = 37748736 * k + 19021330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19021330) = 18874368 * k + 9510665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9510665) = 28311552 * k + 14265998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14265998) = 14155776 * k + 7132999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7132999) = 21233664 * k + 10699499 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10699499) = 31850496 * k + 16049249 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16049249) = 47775744 * k + 24073874 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 24073874) = 23887872 * k + 12036937 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12036937) = 35831808 * k + 18055406 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 18055406) = 17915904 * k + 9027703 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9027703) = 26873856 * k + 13541555 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13541555) = 40310784 * k + 20312333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20312333) = 60466176 * k + 30468500 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 30468500) = 30233088 * k + 15234250 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15234250) = 15116544 * k + 7617125 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7617125) = 22674816 * k + 11425688 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11425688) = 11337408 * k + 5712844 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5712844) = 5668704 * k + 2856422 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2856422) = 2834352 * k + 1428211 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1428211) = 4251528 * k + 2142317 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2142317) = 6377292 * k + 3213476 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3213476) = 3188646 * k + 1606738 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1606738) = 1594323 * k + 803369 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (33023 + 65536 * k)) - 1 = 339738624 * k + 171191969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 171191969) = 509607936 * k + 256787954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 256787954) = 254803968 * k + 128393977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 128393977) = 382205952 * k + 192590966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 192590966) = 191102976 * k + 96295483 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 96295483) = 286654464 * k + 144443225 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 144443225) = 429981696 * k + 216664838 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 216664838) = 214990848 * k + 108332419 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 108332419) = 322486272 * k + 162498629 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 162498629) = 483729408 * k + 243747944 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 243747944) = 241864704 * k + 121873972 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 121873972) = 120932352 * k + 60936986 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 60936986) = 60466176 * k + 30468493 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 30468493) = 90699264 * k + 45702740 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 45702740) = 45349632 * k + 22851370 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 22851370) = 22674816 * k + 11425685 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11425685) = 34012224 * k + 17138528 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 17138528) = 17006112 * k + 8569264 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8569264) = 8503056 * k + 4284632 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4284632) = 4251528 * k + 2142316 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2142316) = 2125764 * k + 1071158 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1071158) = 1062882 * k + 535579 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 535579) = 1594323 * k + 803369 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_33257 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (33257 + 65536 * k)) = 4782969 * k + 2427185 ∧
    shortcutStep^[22] (9 * (82 + 576 * (33257 + 65536 * k)) - 1) = 4782969 * k + 2427185 := by
  constructor
  · have arg_eq : 82 + 576 * (33257 + 65536 * k) = 37748736 * k + 19156114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19156114) = 18874368 * k + 9578057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9578057) = 28311552 * k + 14367086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14367086) = 14155776 * k + 7183543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7183543) = 21233664 * k + 10775315 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10775315) = 31850496 * k + 16162973 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16162973) = 47775744 * k + 24244460 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 24244460) = 23887872 * k + 12122230 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12122230) = 11943936 * k + 6061115 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6061115) = 17915904 * k + 9091673 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9091673) = 26873856 * k + 13637510 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13637510) = 13436928 * k + 6818755 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6818755) = 20155392 * k + 10228133 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10228133) = 30233088 * k + 15342200 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15342200) = 15116544 * k + 7671100 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7671100) = 7558272 * k + 3835550 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3835550) = 3779136 * k + 1917775 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1917775) = 5668704 * k + 2876663 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2876663) = 8503056 * k + 4314995 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4314995) = 12754584 * k + 6472493 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6472493) = 19131876 * k + 9708740 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9708740) = 9565938 * k + 4854370 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4854370) = 4782969 * k + 2427185 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (33257 + 65536 * k)) - 1 = 339738624 * k + 172405025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 172405025) = 509607936 * k + 258607538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 258607538) = 254803968 * k + 129303769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 129303769) = 382205952 * k + 193955654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 193955654) = 191102976 * k + 96977827 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 96977827) = 286654464 * k + 145466741 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 145466741) = 429981696 * k + 218200112 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 218200112) = 214990848 * k + 109100056 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 109100056) = 107495424 * k + 54550028 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 54550028) = 53747712 * k + 27275014 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 27275014) = 26873856 * k + 13637507 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13637507) = 40310784 * k + 20456261 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20456261) = 60466176 * k + 30684392 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 30684392) = 30233088 * k + 15342196 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15342196) = 15116544 * k + 7671098 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7671098) = 7558272 * k + 3835549 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3835549) = 11337408 * k + 5753324 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5753324) = 5668704 * k + 2876662 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2876662) = 2834352 * k + 1438331 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1438331) = 4251528 * k + 2157497 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2157497) = 6377292 * k + 3236246 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3236246) = 3188646 * k + 1618123 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1618123) = 4782969 * k + 2427185 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_33331 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (33331 + 65536 * k)) = 4782969 * k + 2432585 ∧
    shortcutStep^[22] (9 * (82 + 576 * (33331 + 65536 * k)) - 1) = 4782969 * k + 2432585 := by
  constructor
  · have arg_eq : 82 + 576 * (33331 + 65536 * k) = 37748736 * k + 19198738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19198738) = 18874368 * k + 9599369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9599369) = 28311552 * k + 14399054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14399054) = 14155776 * k + 7199527 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7199527) = 21233664 * k + 10799291 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10799291) = 31850496 * k + 16198937 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16198937) = 47775744 * k + 24298406 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 24298406) = 23887872 * k + 12149203 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 12149203) = 35831808 * k + 18223805 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 18223805) = 53747712 * k + 27335708 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 27335708) = 26873856 * k + 13667854 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13667854) = 13436928 * k + 6833927 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6833927) = 20155392 * k + 10250891 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10250891) = 30233088 * k + 15376337 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15376337) = 45349632 * k + 23064506 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 23064506) = 22674816 * k + 11532253 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11532253) = 34012224 * k + 17298380 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 17298380) = 17006112 * k + 8649190 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8649190) = 8503056 * k + 4324595 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4324595) = 12754584 * k + 6486893 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6486893) = 19131876 * k + 9730340 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9730340) = 9565938 * k + 4865170 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4865170) = 4782969 * k + 2432585 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (33331 + 65536 * k)) - 1 = 339738624 * k + 172788641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 172788641) = 509607936 * k + 259182962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 259182962) = 254803968 * k + 129591481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 129591481) = 382205952 * k + 194387222 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 194387222) = 191102976 * k + 97193611 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 97193611) = 286654464 * k + 145790417 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 145790417) = 429981696 * k + 218685626 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 218685626) = 214990848 * k + 109342813 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 109342813) = 322486272 * k + 164014220 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 164014220) = 161243136 * k + 82007110 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 82007110) = 80621568 * k + 41003555 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 41003555) = 120932352 * k + 61505333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 61505333) = 181398528 * k + 92258000 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 92258000) = 90699264 * k + 46129000 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 46129000) = 45349632 * k + 23064500 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 23064500) = 22674816 * k + 11532250 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11532250) = 11337408 * k + 5766125 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5766125) = 17006112 * k + 8649188 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8649188) = 8503056 * k + 4324594 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4324594) = 4251528 * k + 2162297 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2162297) = 6377292 * k + 3243446 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3243446) = 3188646 * k + 1621723 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1621723) = 4782969 * k + 2432585 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22J
