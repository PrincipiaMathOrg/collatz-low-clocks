import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, C: new classes mod 65536

lean-e, 2026-12-16. Shard C of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22C

open CollatzConjecture.QBDirectMeeting

theorem meet22_5985 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (5985 + 65536 * k)) = 1594323 * k + 145604 ∧
    shortcutStep^[22] (9 * (82 + 576 * (5985 + 65536 * k)) - 1) = 1594323 * k + 145604 := by
  constructor
  · have arg_eq : 82 + 576 * (5985 + 65536 * k) = 37748736 * k + 3447442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3447442) = 18874368 * k + 1723721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1723721) = 28311552 * k + 2585582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2585582) = 14155776 * k + 1292791 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1292791) = 21233664 * k + 1939187 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1939187) = 31850496 * k + 2908781 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2908781) = 47775744 * k + 4363172 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4363172) = 23887872 * k + 2181586 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2181586) = 11943936 * k + 1090793 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1090793) = 17915904 * k + 1636190 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1636190) = 8957952 * k + 818095 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 818095) = 13436928 * k + 1227143 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1227143) = 20155392 * k + 1840715 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1840715) = 30233088 * k + 2761073 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2761073) = 45349632 * k + 4141610 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4141610) = 22674816 * k + 2070805 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2070805) = 34012224 * k + 3106208 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3106208) = 17006112 * k + 1553104 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1553104) = 8503056 * k + 776552 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 776552) = 4251528 * k + 388276 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 388276) = 2125764 * k + 194138 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 194138) = 1062882 * k + 97069 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 97069) = 1594323 * k + 145604 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (5985 + 65536 * k)) - 1 = 339738624 * k + 31026977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 31026977) = 509607936 * k + 46540466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 46540466) = 254803968 * k + 23270233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 23270233) = 382205952 * k + 34905350 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 34905350) = 191102976 * k + 17452675 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 17452675) = 286654464 * k + 26179013 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 26179013) = 429981696 * k + 39268520 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 39268520) = 214990848 * k + 19634260 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 19634260) = 107495424 * k + 9817130 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 9817130) = 53747712 * k + 4908565 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 4908565) = 80621568 * k + 7362848 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7362848) = 40310784 * k + 3681424 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3681424) = 20155392 * k + 1840712 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1840712) = 10077696 * k + 920356 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 920356) = 5038848 * k + 460178 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 460178) = 2519424 * k + 230089 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 230089) = 3779136 * k + 345134 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 345134) = 1889568 * k + 172567 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 172567) = 2834352 * k + 258851 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 258851) = 4251528 * k + 388277 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 388277) = 6377292 * k + 582416 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 582416) = 3188646 * k + 291208 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 291208) = 1594323 * k + 145604 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6157 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6157 + 65536 * k)) = 1594323 * k + 149789 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6157 + 65536 * k)) - 1) = 1594323 * k + 149789 := by
  constructor
  · have arg_eq : 82 + 576 * (6157 + 65536 * k) = 37748736 * k + 3546514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3546514) = 18874368 * k + 1773257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1773257) = 28311552 * k + 2659886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2659886) = 14155776 * k + 1329943 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1329943) = 21233664 * k + 1994915 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1994915) = 31850496 * k + 2992373 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2992373) = 47775744 * k + 4488560 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4488560) = 23887872 * k + 2244280 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2244280) = 11943936 * k + 1122140 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1122140) = 5971968 * k + 561070 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 561070) = 2985984 * k + 280535 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 280535) = 4478976 * k + 420803 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 420803) = 6718464 * k + 631205 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 631205) = 10077696 * k + 946808 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 946808) = 5038848 * k + 473404 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 473404) = 2519424 * k + 236702 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 236702) = 1259712 * k + 118351 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 118351) = 1889568 * k + 177527 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 177527) = 2834352 * k + 266291 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 266291) = 4251528 * k + 399437 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 399437) = 6377292 * k + 599156 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 599156) = 3188646 * k + 299578 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 299578) = 1594323 * k + 149789 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6157 + 65536 * k)) - 1 = 339738624 * k + 31918625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 31918625) = 509607936 * k + 47877938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 47877938) = 254803968 * k + 23938969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 23938969) = 382205952 * k + 35908454 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 35908454) = 191102976 * k + 17954227 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 17954227) = 286654464 * k + 26931341 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 26931341) = 429981696 * k + 40397012 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 40397012) = 214990848 * k + 20198506 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 20198506) = 107495424 * k + 10099253 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 10099253) = 161243136 * k + 15148880 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 15148880) = 80621568 * k + 7574440 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7574440) = 40310784 * k + 3787220 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3787220) = 20155392 * k + 1893610 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1893610) = 10077696 * k + 946805 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 946805) = 15116544 * k + 1420208 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1420208) = 7558272 * k + 710104 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 710104) = 3779136 * k + 355052 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 355052) = 1889568 * k + 177526 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 177526) = 944784 * k + 88763 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 88763) = 1417176 * k + 133145 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 133145) = 2125764 * k + 199718 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 199718) = 1062882 * k + 99859 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 99859) = 1594323 * k + 149789 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6177 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6177 + 65536 * k)) = 1594323 * k + 150275 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6177 + 65536 * k)) - 1) = 1594323 * k + 150275 := by
  constructor
  · have arg_eq : 82 + 576 * (6177 + 65536 * k) = 37748736 * k + 3558034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3558034) = 18874368 * k + 1779017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1779017) = 28311552 * k + 2668526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2668526) = 14155776 * k + 1334263 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1334263) = 21233664 * k + 2001395 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2001395) = 31850496 * k + 3002093 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3002093) = 47775744 * k + 4503140 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4503140) = 23887872 * k + 2251570 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2251570) = 11943936 * k + 1125785 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1125785) = 17915904 * k + 1688678 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1688678) = 8957952 * k + 844339 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 844339) = 13436928 * k + 1266509 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1266509) = 20155392 * k + 1899764 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1899764) = 10077696 * k + 949882 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 949882) = 5038848 * k + 474941 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 474941) = 7558272 * k + 712412 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 712412) = 3779136 * k + 356206 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 356206) = 1889568 * k + 178103 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 178103) = 2834352 * k + 267155 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 267155) = 4251528 * k + 400733 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 400733) = 6377292 * k + 601100 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 601100) = 3188646 * k + 300550 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 300550) = 1594323 * k + 150275 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6177 + 65536 * k)) - 1 = 339738624 * k + 32022305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 32022305) = 509607936 * k + 48033458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 48033458) = 254803968 * k + 24016729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 24016729) = 382205952 * k + 36025094 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 36025094) = 191102976 * k + 18012547 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 18012547) = 286654464 * k + 27018821 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 27018821) = 429981696 * k + 40528232 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 40528232) = 214990848 * k + 20264116 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 20264116) = 107495424 * k + 10132058 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 10132058) = 53747712 * k + 5066029 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5066029) = 80621568 * k + 7599044 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7599044) = 40310784 * k + 3799522 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3799522) = 20155392 * k + 1899761 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1899761) = 30233088 * k + 2849642 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2849642) = 15116544 * k + 1424821 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1424821) = 22674816 * k + 2137232 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2137232) = 11337408 * k + 1068616 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1068616) = 5668704 * k + 534308 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 534308) = 2834352 * k + 267154 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 267154) = 1417176 * k + 133577 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 133577) = 2125764 * k + 200366 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 200366) = 1062882 * k + 100183 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 100183) = 1594323 * k + 150275 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6299 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6299 + 65536 * k)) = 14348907 * k + 1379180 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6299 + 65536 * k)) - 1) = 14348907 * k + 1379180 := by
  constructor
  · have arg_eq : 82 + 576 * (6299 + 65536 * k) = 37748736 * k + 3628306 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3628306) = 18874368 * k + 1814153 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1814153) = 28311552 * k + 2721230 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2721230) = 14155776 * k + 1360615 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1360615) = 21233664 * k + 2040923 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2040923) = 31850496 * k + 3061385 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3061385) = 47775744 * k + 4592078 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4592078) = 23887872 * k + 2296039 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2296039) = 35831808 * k + 3444059 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 3444059) = 53747712 * k + 5166089 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5166089) = 80621568 * k + 7749134 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7749134) = 40310784 * k + 3874567 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3874567) = 60466176 * k + 5811851 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 5811851) = 90699264 * k + 8717777 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 8717777) = 136048896 * k + 13076666 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 13076666) = 68024448 * k + 6538333 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 6538333) = 102036672 * k + 9807500 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 9807500) = 51018336 * k + 4903750 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 4903750) = 25509168 * k + 2451875 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 2451875) = 38263752 * k + 3677813 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 3677813) = 57395628 * k + 5516720 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 5516720) = 28697814 * k + 2758360 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 2758360) = 14348907 * k + 1379180 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6299 + 65536 * k)) - 1 = 339738624 * k + 32654753 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 32654753) = 509607936 * k + 48982130 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 48982130) = 254803968 * k + 24491065 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 24491065) = 382205952 * k + 36736598 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 36736598) = 191102976 * k + 18368299 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 18368299) = 286654464 * k + 27552449 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 27552449) = 429981696 * k + 41328674 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 41328674) = 214990848 * k + 20664337 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 20664337) = 322486272 * k + 30996506 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 30996506) = 161243136 * k + 15498253 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 15498253) = 241864704 * k + 23247380 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 23247380) = 120932352 * k + 11623690 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 11623690) = 60466176 * k + 5811845 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 5811845) = 90699264 * k + 8717768 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 8717768) = 45349632 * k + 4358884 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4358884) = 22674816 * k + 2179442 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2179442) = 11337408 * k + 1089721 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1089721) = 17006112 * k + 1634582 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1634582) = 8503056 * k + 817291 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 817291) = 12754584 * k + 1225937 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1225937) = 19131876 * k + 1838906 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1838906) = 9565938 * k + 919453 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 919453) = 14348907 * k + 1379180 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6606 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6606 + 65536 * k)) = 43046721 * k + 4339190 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6606 + 65536 * k)) - 1) = 43046721 * k + 4339190 := by
  constructor
  · have arg_eq : 82 + 576 * (6606 + 65536 * k) = 37748736 * k + 3805138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3805138) = 18874368 * k + 1902569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1902569) = 28311552 * k + 2853854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2853854) = 14155776 * k + 1426927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1426927) = 21233664 * k + 2140391 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2140391) = 31850496 * k + 3210587 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3210587) = 47775744 * k + 4815881 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4815881) = 71663616 * k + 7223822 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 7223822) = 35831808 * k + 3611911 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 3611911) = 53747712 * k + 5417867 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5417867) = 80621568 * k + 8126801 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 8126801) = 120932352 * k + 12190202 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 12190202) = 60466176 * k + 6095101 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6095101) = 90699264 * k + 9142652 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 9142652) = 45349632 * k + 4571326 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4571326) = 22674816 * k + 2285663 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2285663) = 34012224 * k + 3428495 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3428495) = 51018336 * k + 5142743 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 5142743) = 76527504 * k + 7714115 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 7714115) = 114791256 * k + 11571173 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 11571173) = 172186884 * k + 17356760 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (172186884 * k + 17356760) = 86093442 * k + 8678380 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (86093442 * k + 8678380) = 43046721 * k + 4339190 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6606 + 65536 * k)) - 1 = 339738624 * k + 34246241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 34246241) = 509607936 * k + 51369362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 51369362) = 254803968 * k + 25684681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 25684681) = 382205952 * k + 38527022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 38527022) = 191102976 * k + 19263511 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 19263511) = 286654464 * k + 28895267 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 28895267) = 429981696 * k + 43342901 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 43342901) = 644972544 * k + 65014352 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 65014352) = 322486272 * k + 32507176 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 32507176) = 161243136 * k + 16253588 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 16253588) = 80621568 * k + 8126794 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 8126794) = 40310784 * k + 4063397 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4063397) = 60466176 * k + 6095096 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6095096) = 30233088 * k + 3047548 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3047548) = 15116544 * k + 1523774 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1523774) = 7558272 * k + 761887 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 761887) = 11337408 * k + 1142831 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1142831) = 17006112 * k + 1714247 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1714247) = 25509168 * k + 2571371 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 2571371) = 38263752 * k + 3857057 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 3857057) = 57395628 * k + 5785586 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 5785586) = 28697814 * k + 2892793 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 2892793) = 43046721 * k + 4339190 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6761 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6761 + 65536 * k)) = 4782969 * k + 493445 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6761 + 65536 * k)) - 1) = 4782969 * k + 493445 := by
  constructor
  · have arg_eq : 82 + 576 * (6761 + 65536 * k) = 37748736 * k + 3894418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3894418) = 18874368 * k + 1947209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1947209) = 28311552 * k + 2920814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2920814) = 14155776 * k + 1460407 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1460407) = 21233664 * k + 2190611 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2190611) = 31850496 * k + 3285917 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3285917) = 47775744 * k + 4928876 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4928876) = 23887872 * k + 2464438 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2464438) = 11943936 * k + 1232219 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1232219) = 17915904 * k + 1848329 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1848329) = 26873856 * k + 2772494 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2772494) = 13436928 * k + 1386247 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1386247) = 20155392 * k + 2079371 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 2079371) = 30233088 * k + 3119057 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3119057) = 45349632 * k + 4678586 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4678586) = 22674816 * k + 2339293 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2339293) = 34012224 * k + 3508940 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3508940) = 17006112 * k + 1754470 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1754470) = 8503056 * k + 877235 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 877235) = 12754584 * k + 1315853 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1315853) = 19131876 * k + 1973780 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1973780) = 9565938 * k + 986890 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 986890) = 4782969 * k + 493445 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6761 + 65536 * k)) - 1 = 339738624 * k + 35049761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 35049761) = 509607936 * k + 52574642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 52574642) = 254803968 * k + 26287321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 26287321) = 382205952 * k + 39430982 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 39430982) = 191102976 * k + 19715491 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 19715491) = 286654464 * k + 29573237 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 29573237) = 429981696 * k + 44359856 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 44359856) = 214990848 * k + 22179928 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 22179928) = 107495424 * k + 11089964 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 11089964) = 53747712 * k + 5544982 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5544982) = 26873856 * k + 2772491 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2772491) = 40310784 * k + 4158737 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4158737) = 60466176 * k + 6238106 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6238106) = 30233088 * k + 3119053 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3119053) = 45349632 * k + 4678580 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4678580) = 22674816 * k + 2339290 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2339290) = 11337408 * k + 1169645 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1169645) = 17006112 * k + 1754468 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1754468) = 8503056 * k + 877234 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 877234) = 4251528 * k + 438617 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 438617) = 6377292 * k + 657926 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 657926) = 3188646 * k + 328963 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 328963) = 4782969 * k + 493445 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6783 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6783 + 65536 * k)) = 1594323 * k + 165017 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6783 + 65536 * k)) - 1) = 1594323 * k + 165017 := by
  constructor
  · have arg_eq : 82 + 576 * (6783 + 65536 * k) = 37748736 * k + 3907090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3907090) = 18874368 * k + 1953545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1953545) = 28311552 * k + 2930318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2930318) = 14155776 * k + 1465159 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1465159) = 21233664 * k + 2197739 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2197739) = 31850496 * k + 3296609 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3296609) = 47775744 * k + 4944914 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4944914) = 23887872 * k + 2472457 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2472457) = 35831808 * k + 3708686 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 3708686) = 17915904 * k + 1854343 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1854343) = 26873856 * k + 2781515 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2781515) = 40310784 * k + 4172273 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4172273) = 60466176 * k + 6258410 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6258410) = 30233088 * k + 3129205 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3129205) = 45349632 * k + 4693808 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4693808) = 22674816 * k + 2346904 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2346904) = 11337408 * k + 1173452 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1173452) = 5668704 * k + 586726 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 586726) = 2834352 * k + 293363 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 293363) = 4251528 * k + 440045 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 440045) = 6377292 * k + 660068 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 660068) = 3188646 * k + 330034 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 330034) = 1594323 * k + 165017 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6783 + 65536 * k)) - 1 = 339738624 * k + 35163809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 35163809) = 509607936 * k + 52745714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 52745714) = 254803968 * k + 26372857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 26372857) = 382205952 * k + 39559286 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 39559286) = 191102976 * k + 19779643 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 19779643) = 286654464 * k + 29669465 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 29669465) = 429981696 * k + 44504198 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 44504198) = 214990848 * k + 22252099 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 22252099) = 322486272 * k + 33378149 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 33378149) = 483729408 * k + 50067224 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 50067224) = 241864704 * k + 25033612 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 25033612) = 120932352 * k + 12516806 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 12516806) = 60466176 * k + 6258403 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6258403) = 90699264 * k + 9387605 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 9387605) = 136048896 * k + 14081408 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 14081408) = 68024448 * k + 7040704 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 7040704) = 34012224 * k + 3520352 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3520352) = 17006112 * k + 1760176 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1760176) = 8503056 * k + 880088 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 880088) = 4251528 * k + 440044 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 440044) = 2125764 * k + 220022 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 220022) = 1062882 * k + 110011 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 110011) = 1594323 * k + 165017 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6926 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (6926 + 65536 * k)) = 4782969 * k + 505487 ∧
    shortcutStep^[22] (9 * (82 + 576 * (6926 + 65536 * k)) - 1) = 4782969 * k + 505487 := by
  constructor
  · have arg_eq : 82 + 576 * (6926 + 65536 * k) = 37748736 * k + 3989458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3989458) = 18874368 * k + 1994729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1994729) = 28311552 * k + 2992094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2992094) = 14155776 * k + 1496047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1496047) = 21233664 * k + 2244071 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2244071) = 31850496 * k + 3366107 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3366107) = 47775744 * k + 5049161 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 5049161) = 71663616 * k + 7573742 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 7573742) = 35831808 * k + 3786871 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 3786871) = 53747712 * k + 5680307 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5680307) = 80621568 * k + 8520461 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 8520461) = 120932352 * k + 12780692 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 12780692) = 60466176 * k + 6390346 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6390346) = 30233088 * k + 3195173 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3195173) = 45349632 * k + 4792760 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4792760) = 22674816 * k + 2396380 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2396380) = 11337408 * k + 1198190 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1198190) = 5668704 * k + 599095 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 599095) = 8503056 * k + 898643 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 898643) = 12754584 * k + 1347965 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1347965) = 19131876 * k + 2021948 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2021948) = 9565938 * k + 1010974 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1010974) = 4782969 * k + 505487 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (6926 + 65536 * k)) - 1 = 339738624 * k + 35905121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 35905121) = 509607936 * k + 53857682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 53857682) = 254803968 * k + 26928841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 26928841) = 382205952 * k + 40393262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 40393262) = 191102976 * k + 20196631 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 20196631) = 286654464 * k + 30294947 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 30294947) = 429981696 * k + 45442421 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 45442421) = 644972544 * k + 68163632 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 68163632) = 322486272 * k + 34081816 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 34081816) = 161243136 * k + 17040908 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 17040908) = 80621568 * k + 8520454 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 8520454) = 40310784 * k + 4260227 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4260227) = 60466176 * k + 6390341 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6390341) = 90699264 * k + 9585512 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 9585512) = 45349632 * k + 4792756 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4792756) = 22674816 * k + 2396378 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2396378) = 11337408 * k + 1198189 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1198189) = 17006112 * k + 1797284 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1797284) = 8503056 * k + 898642 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 898642) = 4251528 * k + 449321 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 449321) = 6377292 * k + 673982 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 673982) = 3188646 * k + 336991 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 336991) = 4782969 * k + 505487 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_7467 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (7467 + 65536 * k)) = 4782969 * k + 544970 ∧
    shortcutStep^[22] (9 * (82 + 576 * (7467 + 65536 * k)) - 1) = 4782969 * k + 544970 := by
  constructor
  · have arg_eq : 82 + 576 * (7467 + 65536 * k) = 37748736 * k + 4301074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 4301074) = 18874368 * k + 2150537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2150537) = 28311552 * k + 3225806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3225806) = 14155776 * k + 1612903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1612903) = 21233664 * k + 2419355 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2419355) = 31850496 * k + 3629033 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3629033) = 47775744 * k + 5443550 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 5443550) = 23887872 * k + 2721775 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2721775) = 35831808 * k + 4082663 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 4082663) = 53747712 * k + 6123995 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 6123995) = 80621568 * k + 9185993 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 9185993) = 120932352 * k + 13778990 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 13778990) = 60466176 * k + 6889495 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6889495) = 90699264 * k + 10334243 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 10334243) = 136048896 * k + 15501365 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 15501365) = 204073344 * k + 23252048 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 23252048) = 102036672 * k + 11626024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 11626024) = 51018336 * k + 5813012 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 5813012) = 25509168 * k + 2906506 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 2906506) = 12754584 * k + 1453253 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1453253) = 19131876 * k + 2179880 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2179880) = 9565938 * k + 1089940 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1089940) = 4782969 * k + 544970 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (7467 + 65536 * k)) - 1 = 339738624 * k + 38709665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 38709665) = 509607936 * k + 58064498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 58064498) = 254803968 * k + 29032249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 29032249) = 382205952 * k + 43548374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 43548374) = 191102976 * k + 21774187 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 21774187) = 286654464 * k + 32661281 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 32661281) = 429981696 * k + 48991922 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 48991922) = 214990848 * k + 24495961 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 24495961) = 322486272 * k + 36743942 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 36743942) = 161243136 * k + 18371971 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 18371971) = 241864704 * k + 27557957 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 27557957) = 362797056 * k + 41336936 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 41336936) = 181398528 * k + 20668468 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 20668468) = 90699264 * k + 10334234 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 10334234) = 45349632 * k + 5167117 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 5167117) = 68024448 * k + 7750676 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 7750676) = 34012224 * k + 3875338 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3875338) = 17006112 * k + 1937669 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1937669) = 25509168 * k + 2906504 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 2906504) = 12754584 * k + 1453252 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1453252) = 6377292 * k + 726626 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 726626) = 3188646 * k + 363313 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 363313) = 4782969 * k + 544970 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_7650 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (7650 + 65536 * k)) = 4782969 * k + 558326 ∧
    shortcutStep^[22] (9 * (82 + 576 * (7650 + 65536 * k)) - 1) = 4782969 * k + 558326 := by
  constructor
  · have arg_eq : 82 + 576 * (7650 + 65536 * k) = 37748736 * k + 4406482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 4406482) = 18874368 * k + 2203241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2203241) = 28311552 * k + 3304862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3304862) = 14155776 * k + 1652431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1652431) = 21233664 * k + 2478647 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2478647) = 31850496 * k + 3717971 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3717971) = 47775744 * k + 5576957 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 5576957) = 71663616 * k + 8365436 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 8365436) = 35831808 * k + 4182718 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 4182718) = 17915904 * k + 2091359 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 2091359) = 26873856 * k + 3137039 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3137039) = 40310784 * k + 4705559 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4705559) = 60466176 * k + 7058339 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 7058339) = 90699264 * k + 10587509 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 10587509) = 136048896 * k + 15881264 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 15881264) = 68024448 * k + 7940632 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 7940632) = 34012224 * k + 3970316 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3970316) = 17006112 * k + 1985158 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1985158) = 8503056 * k + 992579 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 992579) = 12754584 * k + 1488869 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1488869) = 19131876 * k + 2233304 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2233304) = 9565938 * k + 1116652 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1116652) = 4782969 * k + 558326 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (7650 + 65536 * k)) - 1 = 339738624 * k + 39658337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 39658337) = 509607936 * k + 59487506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 59487506) = 254803968 * k + 29743753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 29743753) = 382205952 * k + 44615630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 44615630) = 191102976 * k + 22307815 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 22307815) = 286654464 * k + 33461723 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 33461723) = 429981696 * k + 50192585 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 50192585) = 644972544 * k + 75288878 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 75288878) = 322486272 * k + 37644439 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 37644439) = 483729408 * k + 56466659 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 56466659) = 725594112 * k + 84699989 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 84699989) = 1088391168 * k + 127049984 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1088391168 * k + 127049984) = 544195584 * k + 63524992 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 63524992) = 272097792 * k + 31762496 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 31762496) = 136048896 * k + 15881248 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 15881248) = 68024448 * k + 7940624 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 7940624) = 34012224 * k + 3970312 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3970312) = 17006112 * k + 1985156 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1985156) = 8503056 * k + 992578 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 992578) = 4251528 * k + 496289 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 496289) = 6377292 * k + 744434 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 744434) = 3188646 * k + 372217 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 372217) = 4782969 * k + 558326 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_8339 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (8339 + 65536 * k)) = 1594323 * k + 202871 ∧
    shortcutStep^[22] (9 * (82 + 576 * (8339 + 65536 * k)) - 1) = 1594323 * k + 202871 := by
  constructor
  · have arg_eq : 82 + 576 * (8339 + 65536 * k) = 37748736 * k + 4803346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 4803346) = 18874368 * k + 2401673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2401673) = 28311552 * k + 3602510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3602510) = 14155776 * k + 1801255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1801255) = 21233664 * k + 2701883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2701883) = 31850496 * k + 4052825 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4052825) = 47775744 * k + 6079238 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 6079238) = 23887872 * k + 3039619 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3039619) = 35831808 * k + 4559429 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 4559429) = 53747712 * k + 6839144 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 6839144) = 26873856 * k + 3419572 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3419572) = 13436928 * k + 1709786 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1709786) = 6718464 * k + 854893 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 854893) = 10077696 * k + 1282340 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1282340) = 5038848 * k + 641170 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 641170) = 2519424 * k + 320585 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 320585) = 3779136 * k + 480878 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 480878) = 1889568 * k + 240439 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 240439) = 2834352 * k + 360659 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 360659) = 4251528 * k + 540989 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 540989) = 6377292 * k + 811484 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 811484) = 3188646 * k + 405742 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 405742) = 1594323 * k + 202871 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (8339 + 65536 * k)) - 1 = 339738624 * k + 43230113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 43230113) = 509607936 * k + 64845170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 64845170) = 254803968 * k + 32422585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 32422585) = 382205952 * k + 48633878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 48633878) = 191102976 * k + 24316939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 24316939) = 286654464 * k + 36475409 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 36475409) = 429981696 * k + 54713114 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 54713114) = 214990848 * k + 27356557 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 27356557) = 322486272 * k + 41034836 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 41034836) = 161243136 * k + 20517418 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 20517418) = 80621568 * k + 10258709 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 10258709) = 120932352 * k + 15388064 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 15388064) = 60466176 * k + 7694032 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 7694032) = 30233088 * k + 3847016 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3847016) = 15116544 * k + 1923508 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1923508) = 7558272 * k + 961754 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 961754) = 3779136 * k + 480877 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 480877) = 5668704 * k + 721316 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 721316) = 2834352 * k + 360658 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 360658) = 1417176 * k + 180329 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 180329) = 2125764 * k + 270494 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 270494) = 1062882 * k + 135247 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 135247) = 1594323 * k + 202871 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_8795 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (8795 + 65536 * k)) = 4782969 * k + 641891 ∧
    shortcutStep^[22] (9 * (82 + 576 * (8795 + 65536 * k)) - 1) = 4782969 * k + 641891 := by
  constructor
  · have arg_eq : 82 + 576 * (8795 + 65536 * k) = 37748736 * k + 5066002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5066002) = 18874368 * k + 2533001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2533001) = 28311552 * k + 3799502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3799502) = 14155776 * k + 1899751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1899751) = 21233664 * k + 2849627 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2849627) = 31850496 * k + 4274441 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4274441) = 47775744 * k + 6411662 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 6411662) = 23887872 * k + 3205831 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3205831) = 35831808 * k + 4808747 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 4808747) = 53747712 * k + 7213121 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 7213121) = 80621568 * k + 10819682 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 10819682) = 40310784 * k + 5409841 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 5409841) = 60466176 * k + 8114762 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8114762) = 30233088 * k + 4057381 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4057381) = 45349632 * k + 6086072 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 6086072) = 22674816 * k + 3043036 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3043036) = 11337408 * k + 1521518 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1521518) = 5668704 * k + 760759 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 760759) = 8503056 * k + 1141139 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1141139) = 12754584 * k + 1711709 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1711709) = 19131876 * k + 2567564 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2567564) = 9565938 * k + 1283782 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1283782) = 4782969 * k + 641891 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (8795 + 65536 * k)) - 1 = 339738624 * k + 45594017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 45594017) = 509607936 * k + 68391026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 68391026) = 254803968 * k + 34195513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 34195513) = 382205952 * k + 51293270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 51293270) = 191102976 * k + 25646635 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 25646635) = 286654464 * k + 38469953 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 38469953) = 429981696 * k + 57704930 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 57704930) = 214990848 * k + 28852465 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 28852465) = 322486272 * k + 43278698 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 43278698) = 161243136 * k + 21639349 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 21639349) = 241864704 * k + 32459024 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 32459024) = 120932352 * k + 16229512 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 16229512) = 60466176 * k + 8114756 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8114756) = 30233088 * k + 4057378 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4057378) = 15116544 * k + 2028689 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2028689) = 22674816 * k + 3043034 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3043034) = 11337408 * k + 1521517 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1521517) = 17006112 * k + 2282276 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2282276) = 8503056 * k + 1141138 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1141138) = 4251528 * k + 570569 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 570569) = 6377292 * k + 855854 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 855854) = 3188646 * k + 427927 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 427927) = 4782969 * k + 641891 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_9510 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (9510 + 65536 * k)) = 4782969 * k + 694073 ∧
    shortcutStep^[22] (9 * (82 + 576 * (9510 + 65536 * k)) - 1) = 4782969 * k + 694073 := by
  constructor
  · have arg_eq : 82 + 576 * (9510 + 65536 * k) = 37748736 * k + 5477842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5477842) = 18874368 * k + 2738921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2738921) = 28311552 * k + 4108382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4108382) = 14155776 * k + 2054191 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2054191) = 21233664 * k + 3081287 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3081287) = 31850496 * k + 4621931 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4621931) = 47775744 * k + 6932897 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 6932897) = 71663616 * k + 10399346 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 10399346) = 35831808 * k + 5199673 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 5199673) = 53747712 * k + 7799510 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 7799510) = 26873856 * k + 3899755 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3899755) = 40310784 * k + 5849633 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 5849633) = 60466176 * k + 8774450 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8774450) = 30233088 * k + 4387225 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4387225) = 45349632 * k + 6580838 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 6580838) = 22674816 * k + 3290419 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3290419) = 34012224 * k + 4935629 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 4935629) = 51018336 * k + 7403444 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 7403444) = 25509168 * k + 3701722 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 3701722) = 12754584 * k + 1850861 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1850861) = 19131876 * k + 2776292 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2776292) = 9565938 * k + 1388146 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1388146) = 4782969 * k + 694073 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (9510 + 65536 * k)) - 1 = 339738624 * k + 49300577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 49300577) = 509607936 * k + 73950866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 73950866) = 254803968 * k + 36975433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 36975433) = 382205952 * k + 55463150 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 55463150) = 191102976 * k + 27731575 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 27731575) = 286654464 * k + 41597363 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 41597363) = 429981696 * k + 62396045 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 62396045) = 644972544 * k + 93594068 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 93594068) = 322486272 * k + 46797034 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 46797034) = 161243136 * k + 23398517 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 23398517) = 241864704 * k + 35097776 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 35097776) = 120932352 * k + 17548888 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 17548888) = 60466176 * k + 8774444 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8774444) = 30233088 * k + 4387222 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4387222) = 15116544 * k + 2193611 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2193611) = 22674816 * k + 3290417 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3290417) = 34012224 * k + 4935626 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 4935626) = 17006112 * k + 2467813 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2467813) = 25509168 * k + 3701720 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 3701720) = 12754584 * k + 1850860 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1850860) = 6377292 * k + 925430 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 925430) = 3188646 * k + 462715 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 462715) = 4782969 * k + 694073 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_9840 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (9840 + 65536 * k)) = 4782969 * k + 718157 ∧
    shortcutStep^[22] (9 * (82 + 576 * (9840 + 65536 * k)) - 1) = 4782969 * k + 718157 := by
  constructor
  · have arg_eq : 82 + 576 * (9840 + 65536 * k) = 37748736 * k + 5667922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5667922) = 18874368 * k + 2833961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2833961) = 28311552 * k + 4250942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4250942) = 14155776 * k + 2125471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2125471) = 21233664 * k + 3188207 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3188207) = 31850496 * k + 4782311 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4782311) = 47775744 * k + 7173467 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7173467) = 71663616 * k + 10760201 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 10760201) = 107495424 * k + 16140302 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 16140302) = 53747712 * k + 8070151 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 8070151) = 80621568 * k + 12105227 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 12105227) = 120932352 * k + 18157841 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 18157841) = 181398528 * k + 27236762 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 27236762) = 90699264 * k + 13618381 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 13618381) = 136048896 * k + 20427572 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 20427572) = 68024448 * k + 10213786 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10213786) = 34012224 * k + 5106893 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5106893) = 51018336 * k + 7660340 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 7660340) = 25509168 * k + 3830170 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 3830170) = 12754584 * k + 1915085 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1915085) = 19131876 * k + 2872628 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2872628) = 9565938 * k + 1436314 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1436314) = 4782969 * k + 718157 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (9840 + 65536 * k)) - 1 = 339738624 * k + 51011297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 51011297) = 509607936 * k + 76516946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 76516946) = 254803968 * k + 38258473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 38258473) = 382205952 * k + 57387710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 57387710) = 191102976 * k + 28693855 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 28693855) = 286654464 * k + 43040783 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 43040783) = 429981696 * k + 64561175 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 64561175) = 644972544 * k + 96841763 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 96841763) = 967458816 * k + 145262645 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 145262645) = 1451188224 * k + 217893968 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 217893968) = 725594112 * k + 108946984 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 108946984) = 362797056 * k + 54473492 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 54473492) = 181398528 * k + 27236746 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 27236746) = 90699264 * k + 13618373 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 13618373) = 136048896 * k + 20427560 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 20427560) = 68024448 * k + 10213780 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10213780) = 34012224 * k + 5106890 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5106890) = 17006112 * k + 2553445 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2553445) = 25509168 * k + 3830168 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 3830168) = 12754584 * k + 1915084 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1915084) = 6377292 * k + 957542 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 957542) = 3188646 * k + 478771 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 478771) = 4782969 * k + 718157 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10233 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (10233 + 65536 * k)) = 4782969 * k + 746840 ∧
    shortcutStep^[22] (9 * (82 + 576 * (10233 + 65536 * k)) - 1) = 4782969 * k + 746840 := by
  constructor
  · have arg_eq : 82 + 576 * (10233 + 65536 * k) = 37748736 * k + 5894290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5894290) = 18874368 * k + 2947145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2947145) = 28311552 * k + 4420718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4420718) = 14155776 * k + 2210359 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2210359) = 21233664 * k + 3315539 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3315539) = 31850496 * k + 4973309 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4973309) = 47775744 * k + 7459964 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7459964) = 23887872 * k + 3729982 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3729982) = 11943936 * k + 1864991 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1864991) = 17915904 * k + 2797487 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 2797487) = 26873856 * k + 4196231 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4196231) = 40310784 * k + 6294347 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6294347) = 60466176 * k + 9441521 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9441521) = 90699264 * k + 14162282 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 14162282) = 45349632 * k + 7081141 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 7081141) = 68024448 * k + 10621712 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10621712) = 34012224 * k + 5310856 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5310856) = 17006112 * k + 2655428 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2655428) = 8503056 * k + 1327714 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1327714) = 4251528 * k + 663857 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 663857) = 6377292 * k + 995786 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 995786) = 3188646 * k + 497893 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 497893) = 4782969 * k + 746840 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (10233 + 65536 * k)) - 1 = 339738624 * k + 53048609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 53048609) = 509607936 * k + 79572914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 79572914) = 254803968 * k + 39786457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 39786457) = 382205952 * k + 59679686 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 59679686) = 191102976 * k + 29839843 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 29839843) = 286654464 * k + 44759765 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 44759765) = 429981696 * k + 67139648 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 67139648) = 214990848 * k + 33569824 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 33569824) = 107495424 * k + 16784912 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 16784912) = 53747712 * k + 8392456 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 8392456) = 26873856 * k + 4196228 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4196228) = 13436928 * k + 2098114 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2098114) = 6718464 * k + 1049057 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1049057) = 10077696 * k + 1573586 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1573586) = 5038848 * k + 786793 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 786793) = 7558272 * k + 1180190 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1180190) = 3779136 * k + 590095 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 590095) = 5668704 * k + 885143 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 885143) = 8503056 * k + 1327715 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1327715) = 12754584 * k + 1991573 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1991573) = 19131876 * k + 2987360 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2987360) = 9565938 * k + 1493680 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1493680) = 4782969 * k + 746840 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22C
