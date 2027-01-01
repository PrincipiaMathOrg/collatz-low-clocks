import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, P: new classes mod 65536

lean-e, 2026-12-16. Shard P of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22P

open CollatzConjecture.QBDirectMeeting

theorem meet22_58096 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (58096 + 65536 * k)) = 4782969 * k + 4239992 ∧
    shortcutStep^[22] (9 * (82 + 576 * (58096 + 65536 * k)) - 1) = 4782969 * k + 4239992 := by
  constructor
  · have arg_eq : 82 + 576 * (58096 + 65536 * k) = 37748736 * k + 33463378 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33463378) = 18874368 * k + 16731689 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16731689) = 28311552 * k + 25097534 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25097534) = 14155776 * k + 12548767 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12548767) = 21233664 * k + 18823151 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18823151) = 31850496 * k + 28234727 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28234727) = 47775744 * k + 42352091 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 42352091) = 71663616 * k + 63528137 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 63528137) = 107495424 * k + 95292206 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 95292206) = 53747712 * k + 47646103 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 47646103) = 80621568 * k + 71469155 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 71469155) = 120932352 * k + 107203733 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 107203733) = 181398528 * k + 160805600 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 160805600) = 90699264 * k + 80402800 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 80402800) = 45349632 * k + 40201400 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 40201400) = 22674816 * k + 20100700 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20100700) = 11337408 * k + 10050350 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10050350) = 5668704 * k + 5025175 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5025175) = 8503056 * k + 7537763 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7537763) = 12754584 * k + 11306645 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11306645) = 19131876 * k + 16959968 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16959968) = 9565938 * k + 8479984 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8479984) = 4782969 * k + 4239992 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (58096 + 65536 * k)) - 1 = 339738624 * k + 301170401 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 301170401) = 509607936 * k + 451755602 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 451755602) = 254803968 * k + 225877801 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 225877801) = 382205952 * k + 338816702 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 338816702) = 191102976 * k + 169408351 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 169408351) = 286654464 * k + 254112527 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 254112527) = 429981696 * k + 381168791 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 381168791) = 644972544 * k + 571753187 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 571753187) = 967458816 * k + 857629781 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 857629781) = 1451188224 * k + 1286444672 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 1286444672) = 725594112 * k + 643222336 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 643222336) = 362797056 * k + 321611168 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 321611168) = 181398528 * k + 160805584 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 160805584) = 90699264 * k + 80402792 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 80402792) = 45349632 * k + 40201396 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 40201396) = 22674816 * k + 20100698 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20100698) = 11337408 * k + 10050349 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10050349) = 17006112 * k + 15075524 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15075524) = 8503056 * k + 7537762 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7537762) = 4251528 * k + 3768881 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3768881) = 6377292 * k + 5653322 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5653322) = 3188646 * k + 2826661 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2826661) = 4782969 * k + 4239992 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_58719 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (58719 + 65536 * k)) = 4782969 * k + 4285460 ∧
    shortcutStep^[22] (9 * (82 + 576 * (58719 + 65536 * k)) - 1) = 4782969 * k + 4285460 := by
  constructor
  · have arg_eq : 82 + 576 * (58719 + 65536 * k) = 37748736 * k + 33822226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33822226) = 18874368 * k + 16911113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16911113) = 28311552 * k + 25366670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25366670) = 14155776 * k + 12683335 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12683335) = 21233664 * k + 19025003 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19025003) = 31850496 * k + 28537505 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28537505) = 47775744 * k + 42806258 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 42806258) = 23887872 * k + 21403129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21403129) = 35831808 * k + 32104694 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 32104694) = 17915904 * k + 16052347 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16052347) = 26873856 * k + 24078521 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24078521) = 40310784 * k + 36117782 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 36117782) = 20155392 * k + 18058891 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18058891) = 30233088 * k + 27088337 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27088337) = 45349632 * k + 40632506 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 40632506) = 22674816 * k + 20316253 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20316253) = 34012224 * k + 30474380 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 30474380) = 17006112 * k + 15237190 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15237190) = 8503056 * k + 7618595 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7618595) = 12754584 * k + 11427893 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11427893) = 19131876 * k + 17141840 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17141840) = 9565938 * k + 8570920 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8570920) = 4782969 * k + 4285460 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (58719 + 65536 * k)) - 1 = 339738624 * k + 304400033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 304400033) = 509607936 * k + 456600050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 456600050) = 254803968 * k + 228300025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 228300025) = 382205952 * k + 342450038 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 342450038) = 191102976 * k + 171225019 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 171225019) = 286654464 * k + 256837529 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 256837529) = 429981696 * k + 385256294 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 385256294) = 214990848 * k + 192628147 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 192628147) = 322486272 * k + 288942221 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 288942221) = 483729408 * k + 433413332 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 433413332) = 241864704 * k + 216706666 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 216706666) = 120932352 * k + 108353333 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 108353333) = 181398528 * k + 162530000 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 162530000) = 90699264 * k + 81265000 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 81265000) = 45349632 * k + 40632500 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 40632500) = 22674816 * k + 20316250 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20316250) = 11337408 * k + 10158125 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10158125) = 17006112 * k + 15237188 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15237188) = 8503056 * k + 7618594 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7618594) = 4251528 * k + 3809297 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3809297) = 6377292 * k + 5713946 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5713946) = 3188646 * k + 2856973 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2856973) = 4782969 * k + 4285460 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_58969 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (58969 + 65536 * k)) = 531441 * k + 478190 ∧
    shortcutStep^[22] (9 * (82 + 576 * (58969 + 65536 * k)) - 1) = 531441 * k + 478190 := by
  constructor
  · have arg_eq : 82 + 576 * (58969 + 65536 * k) = 37748736 * k + 33966226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33966226) = 18874368 * k + 16983113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16983113) = 28311552 * k + 25474670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25474670) = 14155776 * k + 12737335 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12737335) = 21233664 * k + 19106003 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19106003) = 31850496 * k + 28659005 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28659005) = 47775744 * k + 42988508 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 42988508) = 23887872 * k + 21494254 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21494254) = 11943936 * k + 10747127 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10747127) = 17915904 * k + 16120691 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16120691) = 26873856 * k + 24181037 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24181037) = 40310784 * k + 36271556 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 36271556) = 20155392 * k + 18135778 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18135778) = 10077696 * k + 9067889 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9067889) = 15116544 * k + 13601834 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13601834) = 7558272 * k + 6800917 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6800917) = 11337408 * k + 10201376 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10201376) = 5668704 * k + 5100688 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5100688) = 2834352 * k + 2550344 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2550344) = 1417176 * k + 1275172 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1275172) = 708588 * k + 637586 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 637586) = 354294 * k + 318793 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 318793) = 531441 * k + 478190 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (58969 + 65536 * k)) - 1 = 339738624 * k + 305696033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 305696033) = 509607936 * k + 458544050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 458544050) = 254803968 * k + 229272025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 229272025) = 382205952 * k + 343908038 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 343908038) = 191102976 * k + 171954019 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 171954019) = 286654464 * k + 257931029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 257931029) = 429981696 * k + 386896544 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 386896544) = 214990848 * k + 193448272 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 193448272) = 107495424 * k + 96724136 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 96724136) = 53747712 * k + 48362068 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 48362068) = 26873856 * k + 24181034 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24181034) = 13436928 * k + 12090517 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12090517) = 20155392 * k + 18135776 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18135776) = 10077696 * k + 9067888 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9067888) = 5038848 * k + 4533944 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4533944) = 2519424 * k + 2266972 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2266972) = 1259712 * k + 1133486 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1133486) = 629856 * k + 566743 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 566743) = 944784 * k + 850115 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 850115) = 1417176 * k + 1275173 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1275173) = 2125764 * k + 1912760 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1912760) = 1062882 * k + 956380 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 956380) = 531441 * k + 478190 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_59757 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (59757 + 65536 * k)) = 531441 * k + 484580 ∧
    shortcutStep^[22] (9 * (82 + 576 * (59757 + 65536 * k)) - 1) = 531441 * k + 484580 := by
  constructor
  · have arg_eq : 82 + 576 * (59757 + 65536 * k) = 37748736 * k + 34420114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 34420114) = 18874368 * k + 17210057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17210057) = 28311552 * k + 25815086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25815086) = 14155776 * k + 12907543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12907543) = 21233664 * k + 19361315 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19361315) = 31850496 * k + 29041973 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29041973) = 47775744 * k + 43562960 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 43562960) = 23887872 * k + 21781480 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21781480) = 11943936 * k + 10890740 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10890740) = 5971968 * k + 5445370 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5445370) = 2985984 * k + 2722685 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2722685) = 4478976 * k + 4084028 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 4084028) = 2239488 * k + 2042014 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2042014) = 1119744 * k + 1021007 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 1021007) = 1679616 * k + 1531511 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1531511) = 2519424 * k + 2297267 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2297267) = 3779136 * k + 3445901 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3445901) = 5668704 * k + 5168852 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5168852) = 2834352 * k + 2584426 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2584426) = 1417176 * k + 1292213 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1292213) = 2125764 * k + 1938320 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1938320) = 1062882 * k + 969160 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 969160) = 531441 * k + 484580 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (59757 + 65536 * k)) - 1 = 339738624 * k + 309781025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 309781025) = 509607936 * k + 464671538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 464671538) = 254803968 * k + 232335769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 232335769) = 382205952 * k + 348503654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 348503654) = 191102976 * k + 174251827 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 174251827) = 286654464 * k + 261377741 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 261377741) = 429981696 * k + 392066612 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 392066612) = 214990848 * k + 196033306 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 196033306) = 107495424 * k + 98016653 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 98016653) = 161243136 * k + 147024980 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 147024980) = 80621568 * k + 73512490 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 73512490) = 40310784 * k + 36756245 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 36756245) = 60466176 * k + 55134368 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 55134368) = 30233088 * k + 27567184 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27567184) = 15116544 * k + 13783592 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13783592) = 7558272 * k + 6891796 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6891796) = 3779136 * k + 3445898 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3445898) = 1889568 * k + 1722949 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1722949) = 2834352 * k + 2584424 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2584424) = 1417176 * k + 1292212 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1292212) = 708588 * k + 646106 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 646106) = 354294 * k + 323053 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 323053) = 531441 * k + 484580 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_60179 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (60179 + 65536 * k)) = 1594323 * k + 1464005 ∧
    shortcutStep^[22] (9 * (82 + 576 * (60179 + 65536 * k)) - 1) = 1594323 * k + 1464005 := by
  constructor
  · have arg_eq : 82 + 576 * (60179 + 65536 * k) = 37748736 * k + 34663186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 34663186) = 18874368 * k + 17331593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17331593) = 28311552 * k + 25997390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25997390) = 14155776 * k + 12998695 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12998695) = 21233664 * k + 19498043 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19498043) = 31850496 * k + 29247065 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29247065) = 47775744 * k + 43870598 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 43870598) = 23887872 * k + 21935299 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21935299) = 35831808 * k + 32902949 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 32902949) = 53747712 * k + 49354424 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 49354424) = 26873856 * k + 24677212 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24677212) = 13436928 * k + 12338606 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12338606) = 6718464 * k + 6169303 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6169303) = 10077696 * k + 9253955 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9253955) = 15116544 * k + 13880933 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13880933) = 22674816 * k + 20821400 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20821400) = 11337408 * k + 10410700 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10410700) = 5668704 * k + 5205350 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5205350) = 2834352 * k + 2602675 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2602675) = 4251528 * k + 3904013 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3904013) = 6377292 * k + 5856020 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5856020) = 3188646 * k + 2928010 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2928010) = 1594323 * k + 1464005 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (60179 + 65536 * k)) - 1 = 339738624 * k + 311968673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 311968673) = 509607936 * k + 467953010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 467953010) = 254803968 * k + 233976505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 233976505) = 382205952 * k + 350964758 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 350964758) = 191102976 * k + 175482379 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 175482379) = 286654464 * k + 263223569 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 263223569) = 429981696 * k + 394835354 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 394835354) = 214990848 * k + 197417677 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 197417677) = 322486272 * k + 296126516 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 296126516) = 161243136 * k + 148063258 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 148063258) = 80621568 * k + 74031629 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 74031629) = 120932352 * k + 111047444 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 111047444) = 60466176 * k + 55523722 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 55523722) = 30233088 * k + 27761861 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27761861) = 45349632 * k + 41642792 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 41642792) = 22674816 * k + 20821396 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20821396) = 11337408 * k + 10410698 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10410698) = 5668704 * k + 5205349 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5205349) = 8503056 * k + 7808024 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7808024) = 4251528 * k + 3904012 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3904012) = 2125764 * k + 1952006 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1952006) = 1062882 * k + 976003 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 976003) = 1594323 * k + 1464005 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_60185 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (60185 + 65536 * k)) = 4782969 * k + 4392452 ∧
    shortcutStep^[22] (9 * (82 + 576 * (60185 + 65536 * k)) - 1) = 4782969 * k + 4392452 := by
  constructor
  · have arg_eq : 82 + 576 * (60185 + 65536 * k) = 37748736 * k + 34666642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 34666642) = 18874368 * k + 17333321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17333321) = 28311552 * k + 25999982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25999982) = 14155776 * k + 12999991 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12999991) = 21233664 * k + 19499987 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19499987) = 31850496 * k + 29249981 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29249981) = 47775744 * k + 43874972 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 43874972) = 23887872 * k + 21937486 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21937486) = 11943936 * k + 10968743 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10968743) = 17915904 * k + 16453115 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16453115) = 26873856 * k + 24679673 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24679673) = 40310784 * k + 37019510 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37019510) = 20155392 * k + 18509755 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18509755) = 30233088 * k + 27764633 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27764633) = 45349632 * k + 41646950 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 41646950) = 22674816 * k + 20823475 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20823475) = 34012224 * k + 31235213 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31235213) = 51018336 * k + 46852820 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 46852820) = 25509168 * k + 23426410 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23426410) = 12754584 * k + 11713205 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11713205) = 19131876 * k + 17569808 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17569808) = 9565938 * k + 8784904 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8784904) = 4782969 * k + 4392452 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (60185 + 65536 * k)) - 1 = 339738624 * k + 311999777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 311999777) = 509607936 * k + 467999666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 467999666) = 254803968 * k + 233999833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 233999833) = 382205952 * k + 350999750 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 350999750) = 191102976 * k + 175499875 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 175499875) = 286654464 * k + 263249813 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 263249813) = 429981696 * k + 394874720 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 394874720) = 214990848 * k + 197437360 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 197437360) = 107495424 * k + 98718680 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 98718680) = 53747712 * k + 49359340 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 49359340) = 26873856 * k + 24679670 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24679670) = 13436928 * k + 12339835 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12339835) = 20155392 * k + 18509753 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18509753) = 30233088 * k + 27764630 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27764630) = 15116544 * k + 13882315 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13882315) = 22674816 * k + 20823473 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 20823473) = 34012224 * k + 31235210 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31235210) = 17006112 * k + 15617605 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15617605) = 25509168 * k + 23426408 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23426408) = 12754584 * k + 11713204 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11713204) = 6377292 * k + 5856602 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5856602) = 3188646 * k + 2928301 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2928301) = 4782969 * k + 4392452 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_60900 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (60900 + 65536 * k)) = 4782969 * k + 4444634 ∧
    shortcutStep^[22] (9 * (82 + 576 * (60900 + 65536 * k)) - 1) = 4782969 * k + 4444634 := by
  constructor
  · have arg_eq : 82 + 576 * (60900 + 65536 * k) = 37748736 * k + 35078482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35078482) = 18874368 * k + 17539241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17539241) = 28311552 * k + 26308862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26308862) = 14155776 * k + 13154431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13154431) = 21233664 * k + 19731647 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19731647) = 31850496 * k + 29597471 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29597471) = 47775744 * k + 44396207 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44396207) = 71663616 * k + 66594311 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 66594311) = 107495424 * k + 99891467 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 99891467) = 161243136 * k + 149837201 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 149837201) = 241864704 * k + 224755802 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 224755802) = 120932352 * k + 112377901 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 112377901) = 181398528 * k + 168566852 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 168566852) = 90699264 * k + 84283426 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 84283426) = 45349632 * k + 42141713 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42141713) = 68024448 * k + 63212570 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 63212570) = 34012224 * k + 31606285 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31606285) = 51018336 * k + 47409428 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 47409428) = 25509168 * k + 23704714 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23704714) = 12754584 * k + 11852357 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11852357) = 19131876 * k + 17778536 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17778536) = 9565938 * k + 8889268 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8889268) = 4782969 * k + 4444634 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (60900 + 65536 * k)) - 1 = 339738624 * k + 315706337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 315706337) = 509607936 * k + 473559506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 473559506) = 254803968 * k + 236779753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 236779753) = 382205952 * k + 355169630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 355169630) = 191102976 * k + 177584815 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 177584815) = 286654464 * k + 266377223 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 266377223) = 429981696 * k + 399565835 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 399565835) = 644972544 * k + 599348753 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 599348753) = 967458816 * k + 899023130 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 899023130) = 483729408 * k + 449511565 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 449511565) = 725594112 * k + 674267348 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 674267348) = 362797056 * k + 337133674 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 337133674) = 181398528 * k + 168566837 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 168566837) = 272097792 * k + 252850256 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 252850256) = 136048896 * k + 126425128 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 126425128) = 68024448 * k + 63212564 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 63212564) = 34012224 * k + 31606282 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31606282) = 17006112 * k + 15803141 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15803141) = 25509168 * k + 23704712 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23704712) = 12754584 * k + 11852356 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11852356) = 6377292 * k + 5926178 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5926178) = 3188646 * k + 2963089 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2963089) = 4782969 * k + 4444634 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_60967 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (60967 + 65536 * k)) = 1594323 * k + 1483175 ∧
    shortcutStep^[22] (9 * (82 + 576 * (60967 + 65536 * k)) - 1) = 1594323 * k + 1483175 := by
  constructor
  · have arg_eq : 82 + 576 * (60967 + 65536 * k) = 37748736 * k + 35117074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35117074) = 18874368 * k + 17558537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17558537) = 28311552 * k + 26337806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26337806) = 14155776 * k + 13168903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13168903) = 21233664 * k + 19753355 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19753355) = 31850496 * k + 29630033 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29630033) = 47775744 * k + 44445050 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44445050) = 23887872 * k + 22222525 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22222525) = 35831808 * k + 33333788 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 33333788) = 17915904 * k + 16666894 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16666894) = 8957952 * k + 8333447 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8333447) = 13436928 * k + 12500171 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12500171) = 20155392 * k + 18750257 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18750257) = 30233088 * k + 28125386 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28125386) = 15116544 * k + 14062693 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14062693) = 22674816 * k + 21094040 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21094040) = 11337408 * k + 10547020 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10547020) = 5668704 * k + 5273510 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5273510) = 2834352 * k + 2636755 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2636755) = 4251528 * k + 3955133 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3955133) = 6377292 * k + 5932700 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5932700) = 3188646 * k + 2966350 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2966350) = 1594323 * k + 1483175 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (60967 + 65536 * k)) - 1 = 339738624 * k + 316053665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 316053665) = 509607936 * k + 474080498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 474080498) = 254803968 * k + 237040249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 237040249) = 382205952 * k + 355560374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 355560374) = 191102976 * k + 177780187 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 177780187) = 286654464 * k + 266670281 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 266670281) = 429981696 * k + 400005422 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 400005422) = 214990848 * k + 200002711 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 200002711) = 322486272 * k + 300004067 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 300004067) = 483729408 * k + 450006101 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 450006101) = 725594112 * k + 675009152 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 675009152) = 362797056 * k + 337504576 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 337504576) = 181398528 * k + 168752288 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 168752288) = 90699264 * k + 84376144 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 84376144) = 45349632 * k + 42188072 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42188072) = 22674816 * k + 21094036 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21094036) = 11337408 * k + 10547018 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10547018) = 5668704 * k + 5273509 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5273509) = 8503056 * k + 7910264 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7910264) = 4251528 * k + 3955132 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3955132) = 2125764 * k + 1977566 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1977566) = 1062882 * k + 988783 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 988783) = 1594323 * k + 1483175 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61065 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61065 + 65536 * k)) = 1594323 * k + 1485560 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61065 + 65536 * k)) - 1) = 1594323 * k + 1485560 := by
  constructor
  · have arg_eq : 82 + 576 * (61065 + 65536 * k) = 37748736 * k + 35173522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35173522) = 18874368 * k + 17586761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17586761) = 28311552 * k + 26380142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26380142) = 14155776 * k + 13190071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13190071) = 21233664 * k + 19785107 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19785107) = 31850496 * k + 29677661 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29677661) = 47775744 * k + 44516492 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44516492) = 23887872 * k + 22258246 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22258246) = 11943936 * k + 11129123 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11129123) = 17915904 * k + 16693685 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16693685) = 26873856 * k + 25040528 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25040528) = 13436928 * k + 12520264 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12520264) = 6718464 * k + 6260132 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6260132) = 3359232 * k + 3130066 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3130066) = 1679616 * k + 1565033 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1565033) = 2519424 * k + 2347550 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2347550) = 1259712 * k + 1173775 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1173775) = 1889568 * k + 1760663 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1760663) = 2834352 * k + 2640995 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2640995) = 4251528 * k + 3961493 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3961493) = 6377292 * k + 5942240 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5942240) = 3188646 * k + 2971120 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2971120) = 1594323 * k + 1485560 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61065 + 65536 * k)) - 1 = 339738624 * k + 316561697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 316561697) = 509607936 * k + 474842546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 474842546) = 254803968 * k + 237421273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 237421273) = 382205952 * k + 356131910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 356131910) = 191102976 * k + 178065955 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 178065955) = 286654464 * k + 267098933 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 267098933) = 429981696 * k + 400648400 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 400648400) = 214990848 * k + 200324200 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 200324200) = 107495424 * k + 100162100 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 100162100) = 53747712 * k + 50081050 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 50081050) = 26873856 * k + 25040525 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25040525) = 40310784 * k + 37560788 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37560788) = 20155392 * k + 18780394 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18780394) = 10077696 * k + 9390197 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9390197) = 15116544 * k + 14085296 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14085296) = 7558272 * k + 7042648 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7042648) = 3779136 * k + 3521324 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3521324) = 1889568 * k + 1760662 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1760662) = 944784 * k + 880331 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 880331) = 1417176 * k + 1320497 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1320497) = 2125764 * k + 1980746 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1980746) = 1062882 * k + 990373 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 990373) = 1594323 * k + 1485560 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61068 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61068 + 65536 * k)) = 1594323 * k + 1485632 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61068 + 65536 * k)) - 1) = 1594323 * k + 1485632 := by
  constructor
  · have arg_eq : 82 + 576 * (61068 + 65536 * k) = 37748736 * k + 35175250 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35175250) = 18874368 * k + 17587625 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17587625) = 28311552 * k + 26381438 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26381438) = 14155776 * k + 13190719 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13190719) = 21233664 * k + 19786079 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19786079) = 31850496 * k + 29679119 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29679119) = 47775744 * k + 44518679 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44518679) = 71663616 * k + 66778019 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 66778019) = 107495424 * k + 100167029 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 100167029) = 161243136 * k + 150250544 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 150250544) = 80621568 * k + 75125272 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 75125272) = 40310784 * k + 37562636 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37562636) = 20155392 * k + 18781318 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18781318) = 10077696 * k + 9390659 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9390659) = 15116544 * k + 14085989 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14085989) = 22674816 * k + 21128984 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21128984) = 11337408 * k + 10564492 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10564492) = 5668704 * k + 5282246 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5282246) = 2834352 * k + 2641123 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2641123) = 4251528 * k + 3961685 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3961685) = 6377292 * k + 5942528 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5942528) = 3188646 * k + 2971264 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2971264) = 1594323 * k + 1485632 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61068 + 65536 * k)) - 1 = 339738624 * k + 316577249 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 316577249) = 509607936 * k + 474865874 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 474865874) = 254803968 * k + 237432937 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 237432937) = 382205952 * k + 356149406 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 356149406) = 191102976 * k + 178074703 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 178074703) = 286654464 * k + 267112055 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 267112055) = 429981696 * k + 400668083 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 400668083) = 644972544 * k + 601002125 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 601002125) = 967458816 * k + 901503188 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 901503188) = 483729408 * k + 450751594 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 450751594) = 241864704 * k + 225375797 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 225375797) = 362797056 * k + 338063696 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 338063696) = 181398528 * k + 169031848 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 169031848) = 90699264 * k + 84515924 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 84515924) = 45349632 * k + 42257962 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42257962) = 22674816 * k + 21128981 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21128981) = 34012224 * k + 31693472 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31693472) = 17006112 * k + 15846736 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15846736) = 8503056 * k + 7923368 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7923368) = 4251528 * k + 3961684 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3961684) = 2125764 * k + 1980842 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1980842) = 1062882 * k + 990421 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 990421) = 1594323 * k + 1485632 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61147 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61147 + 65536 * k)) = 4782969 * k + 4462661 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61147 + 65536 * k)) - 1) = 4782969 * k + 4462661 := by
  constructor
  · have arg_eq : 82 + 576 * (61147 + 65536 * k) = 37748736 * k + 35220754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35220754) = 18874368 * k + 17610377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17610377) = 28311552 * k + 26415566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26415566) = 14155776 * k + 13207783 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13207783) = 21233664 * k + 19811675 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19811675) = 31850496 * k + 29717513 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29717513) = 47775744 * k + 44576270 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44576270) = 23887872 * k + 22288135 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22288135) = 35831808 * k + 33432203 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 33432203) = 53747712 * k + 50148305 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 50148305) = 80621568 * k + 75222458 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 75222458) = 40310784 * k + 37611229 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37611229) = 60466176 * k + 56416844 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56416844) = 30233088 * k + 28208422 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28208422) = 15116544 * k + 14104211 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14104211) = 22674816 * k + 21156317 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21156317) = 34012224 * k + 31734476 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31734476) = 17006112 * k + 15867238 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15867238) = 8503056 * k + 7933619 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7933619) = 12754584 * k + 11900429 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11900429) = 19131876 * k + 17850644 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17850644) = 9565938 * k + 8925322 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8925322) = 4782969 * k + 4462661 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61147 + 65536 * k)) - 1 = 339738624 * k + 316986785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 316986785) = 509607936 * k + 475480178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 475480178) = 254803968 * k + 237740089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 237740089) = 382205952 * k + 356610134 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 356610134) = 191102976 * k + 178305067 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 178305067) = 286654464 * k + 267457601 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 267457601) = 429981696 * k + 401186402 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 401186402) = 214990848 * k + 200593201 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 200593201) = 322486272 * k + 300889802 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 300889802) = 161243136 * k + 150444901 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 150444901) = 241864704 * k + 225667352 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 225667352) = 120932352 * k + 112833676 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 112833676) = 60466176 * k + 56416838 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56416838) = 30233088 * k + 28208419 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28208419) = 45349632 * k + 42312629 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42312629) = 68024448 * k + 63468944 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 63468944) = 34012224 * k + 31734472 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31734472) = 17006112 * k + 15867236 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15867236) = 8503056 * k + 7933618 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7933618) = 4251528 * k + 3966809 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3966809) = 6377292 * k + 5950214 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5950214) = 3188646 * k + 2975107 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2975107) = 4782969 * k + 4462661 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61403 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61403 + 65536 * k)) = 4782969 * k + 4481345 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61403 + 65536 * k)) - 1) = 4782969 * k + 4481345 := by
  constructor
  · have arg_eq : 82 + 576 * (61403 + 65536 * k) = 37748736 * k + 35368210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35368210) = 18874368 * k + 17684105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17684105) = 28311552 * k + 26526158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26526158) = 14155776 * k + 13263079 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13263079) = 21233664 * k + 19894619 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19894619) = 31850496 * k + 29841929 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29841929) = 47775744 * k + 44762894 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44762894) = 23887872 * k + 22381447 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22381447) = 35831808 * k + 33572171 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 33572171) = 53747712 * k + 50358257 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 50358257) = 80621568 * k + 75537386 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 75537386) = 40310784 * k + 37768693 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37768693) = 60466176 * k + 56653040 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56653040) = 30233088 * k + 28326520 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28326520) = 15116544 * k + 14163260 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14163260) = 7558272 * k + 7081630 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7081630) = 3779136 * k + 3540815 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3540815) = 5668704 * k + 5311223 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5311223) = 8503056 * k + 7966835 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7966835) = 12754584 * k + 11950253 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11950253) = 19131876 * k + 17925380 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17925380) = 9565938 * k + 8962690 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8962690) = 4782969 * k + 4481345 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61403 + 65536 * k)) - 1 = 339738624 * k + 318313889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 318313889) = 509607936 * k + 477470834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 477470834) = 254803968 * k + 238735417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 238735417) = 382205952 * k + 358103126 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 358103126) = 191102976 * k + 179051563 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 179051563) = 286654464 * k + 268577345 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 268577345) = 429981696 * k + 402866018 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 402866018) = 214990848 * k + 201433009 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 201433009) = 322486272 * k + 302149514 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 302149514) = 161243136 * k + 151074757 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 151074757) = 241864704 * k + 226612136 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 226612136) = 120932352 * k + 113306068 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 113306068) = 60466176 * k + 56653034 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56653034) = 30233088 * k + 28326517 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28326517) = 45349632 * k + 42489776 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42489776) = 22674816 * k + 21244888 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21244888) = 11337408 * k + 10622444 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10622444) = 5668704 * k + 5311222 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5311222) = 2834352 * k + 2655611 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2655611) = 4251528 * k + 3983417 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3983417) = 6377292 * k + 5975126 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5975126) = 3188646 * k + 2987563 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2987563) = 4782969 * k + 4481345 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61476 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61476 + 65536 * k)) = 14348907 * k + 13460015 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61476 + 65536 * k)) - 1) = 14348907 * k + 13460015 := by
  constructor
  · have arg_eq : 82 + 576 * (61476 + 65536 * k) = 37748736 * k + 35410258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35410258) = 18874368 * k + 17705129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17705129) = 28311552 * k + 26557694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26557694) = 14155776 * k + 13278847 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13278847) = 21233664 * k + 19918271 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19918271) = 31850496 * k + 29877407 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29877407) = 47775744 * k + 44816111 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 44816111) = 71663616 * k + 67224167 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 67224167) = 107495424 * k + 100836251 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 100836251) = 161243136 * k + 151254377 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 151254377) = 241864704 * k + 226881566 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 226881566) = 120932352 * k + 113440783 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 113440783) = 181398528 * k + 170161175 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 170161175) = 272097792 * k + 255241763 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 255241763) = 408146688 * k + 382862645 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 382862645) = 612220032 * k + 574293968 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (612220032 * k + 574293968) = 306110016 * k + 287146984 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (306110016 * k + 287146984) = 153055008 * k + 143573492 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 143573492) = 76527504 * k + 71786746 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 71786746) = 38263752 * k + 35893373 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 35893373) = 57395628 * k + 53840060 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 53840060) = 28697814 * k + 26920030 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 26920030) = 14348907 * k + 13460015 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61476 + 65536 * k)) - 1 = 339738624 * k + 318692321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 318692321) = 509607936 * k + 478038482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 478038482) = 254803968 * k + 239019241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 239019241) = 382205952 * k + 358528862 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 358528862) = 191102976 * k + 179264431 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 179264431) = 286654464 * k + 268896647 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 268896647) = 429981696 * k + 403344971 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 403344971) = 644972544 * k + 605017457 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 605017457) = 967458816 * k + 907526186 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 907526186) = 483729408 * k + 453763093 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 453763093) = 725594112 * k + 680644640 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 680644640) = 362797056 * k + 340322320 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 340322320) = 181398528 * k + 170161160 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 170161160) = 90699264 * k + 85080580 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 85080580) = 45349632 * k + 42540290 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42540290) = 22674816 * k + 21270145 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21270145) = 34012224 * k + 31905218 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31905218) = 17006112 * k + 15952609 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15952609) = 25509168 * k + 23928914 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23928914) = 12754584 * k + 11964457 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11964457) = 19131876 * k + 17946686 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17946686) = 9565938 * k + 8973343 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8973343) = 14348907 * k + 13460015 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_61995 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (61995 + 65536 * k)) = 14348907 * k + 13573649 ∧
    shortcutStep^[22] (9 * (82 + 576 * (61995 + 65536 * k)) - 1) = 14348907 * k + 13573649 := by
  constructor
  · have arg_eq : 82 + 576 * (61995 + 65536 * k) = 37748736 * k + 35709202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35709202) = 18874368 * k + 17854601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17854601) = 28311552 * k + 26781902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26781902) = 14155776 * k + 13390951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13390951) = 21233664 * k + 20086427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20086427) = 31850496 * k + 30129641 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30129641) = 47775744 * k + 45194462 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 45194462) = 23887872 * k + 22597231 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22597231) = 35831808 * k + 33895847 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 33895847) = 53747712 * k + 50843771 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 50843771) = 80621568 * k + 76265657 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 76265657) = 120932352 * k + 114398486 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 114398486) = 60466176 * k + 57199243 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 57199243) = 90699264 * k + 85798865 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 85798865) = 136048896 * k + 128698298 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 128698298) = 68024448 * k + 64349149 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 64349149) = 102036672 * k + 96523724 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 96523724) = 51018336 * k + 48261862 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 48261862) = 25509168 * k + 24130931 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24130931) = 38263752 * k + 36196397 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 36196397) = 57395628 * k + 54294596 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 54294596) = 28697814 * k + 27147298 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 27147298) = 14348907 * k + 13573649 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (61995 + 65536 * k)) - 1 = 339738624 * k + 321382817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 321382817) = 509607936 * k + 482074226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 482074226) = 254803968 * k + 241037113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 241037113) = 382205952 * k + 361555670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 361555670) = 191102976 * k + 180777835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 180777835) = 286654464 * k + 271166753 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 271166753) = 429981696 * k + 406750130 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 406750130) = 214990848 * k + 203375065 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 203375065) = 322486272 * k + 305062598 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 305062598) = 161243136 * k + 152531299 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 152531299) = 241864704 * k + 228796949 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 228796949) = 362797056 * k + 343195424 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 343195424) = 181398528 * k + 171597712 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 171597712) = 90699264 * k + 85798856 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 85798856) = 45349632 * k + 42899428 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42899428) = 22674816 * k + 21449714 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21449714) = 11337408 * k + 10724857 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10724857) = 17006112 * k + 16087286 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16087286) = 8503056 * k + 8043643 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8043643) = 12754584 * k + 12065465 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12065465) = 19131876 * k + 18098198 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18098198) = 9565938 * k + 9049099 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9049099) = 14348907 * k + 13573649 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_62622 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (62622 + 65536 * k)) = 4782969 * k + 4570310 ∧
    shortcutStep^[22] (9 * (82 + 576 * (62622 + 65536 * k)) - 1) = 4782969 * k + 4570310 := by
  constructor
  · have arg_eq : 82 + 576 * (62622 + 65536 * k) = 37748736 * k + 36070354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36070354) = 18874368 * k + 18035177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18035177) = 28311552 * k + 27052766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27052766) = 14155776 * k + 13526383 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13526383) = 21233664 * k + 20289575 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20289575) = 31850496 * k + 30434363 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30434363) = 47775744 * k + 45651545 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 45651545) = 71663616 * k + 68477318 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 68477318) = 35831808 * k + 34238659 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34238659) = 53747712 * k + 51357989 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51357989) = 80621568 * k + 77036984 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77036984) = 40310784 * k + 38518492 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38518492) = 20155392 * k + 19259246 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19259246) = 10077696 * k + 9629623 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9629623) = 15116544 * k + 14444435 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14444435) = 22674816 * k + 21666653 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21666653) = 34012224 * k + 32499980 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 32499980) = 17006112 * k + 16249990 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16249990) = 8503056 * k + 8124995 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8124995) = 12754584 * k + 12187493 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12187493) = 19131876 * k + 18281240 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18281240) = 9565938 * k + 9140620 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9140620) = 4782969 * k + 4570310 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (62622 + 65536 * k)) - 1 = 339738624 * k + 324633185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 324633185) = 509607936 * k + 486949778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 486949778) = 254803968 * k + 243474889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 243474889) = 382205952 * k + 365212334 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 365212334) = 191102976 * k + 182606167 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 182606167) = 286654464 * k + 273909251 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 273909251) = 429981696 * k + 410863877 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 410863877) = 644972544 * k + 616295816 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 616295816) = 322486272 * k + 308147908 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 308147908) = 161243136 * k + 154073954 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 154073954) = 80621568 * k + 77036977 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77036977) = 120932352 * k + 115555466 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 115555466) = 60466176 * k + 57777733 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 57777733) = 90699264 * k + 86666600 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 86666600) = 45349632 * k + 43333300 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43333300) = 22674816 * k + 21666650 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21666650) = 11337408 * k + 10833325 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10833325) = 17006112 * k + 16249988 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16249988) = 8503056 * k + 8124994 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8124994) = 4251528 * k + 4062497 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4062497) = 6377292 * k + 6093746 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6093746) = 3188646 * k + 3046873 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3046873) = 4782969 * k + 4570310 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22P
