import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, B: new classes mod 65536

lean-e, 2026-12-16. Shard B of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22B

open CollatzConjecture.QBDirectMeeting

theorem meet22_3115 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3115 + 65536 * k)) = 4782969 * k + 227351 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3115 + 65536 * k)) - 1) = 4782969 * k + 227351 := by
  constructor
  · have arg_eq : 82 + 576 * (3115 + 65536 * k) = 37748736 * k + 1794322 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 1794322) = 18874368 * k + 897161 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 897161) = 28311552 * k + 1345742 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1345742) = 14155776 * k + 672871 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 672871) = 21233664 * k + 1009307 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1009307) = 31850496 * k + 1513961 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1513961) = 47775744 * k + 2270942 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2270942) = 23887872 * k + 1135471 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1135471) = 35831808 * k + 1703207 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 1703207) = 53747712 * k + 2554811 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2554811) = 80621568 * k + 3832217 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 3832217) = 120932352 * k + 5748326 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 5748326) = 60466176 * k + 2874163 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 2874163) = 90699264 * k + 4311245 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 4311245) = 136048896 * k + 6466868 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 6466868) = 68024448 * k + 3233434 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 3233434) = 34012224 * k + 1616717 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1616717) = 51018336 * k + 2425076 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 2425076) = 25509168 * k + 1212538 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 1212538) = 12754584 * k + 606269 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 606269) = 19131876 * k + 909404 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 909404) = 9565938 * k + 454702 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 454702) = 4782969 * k + 227351 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3115 + 65536 * k)) - 1 = 339738624 * k + 16148897 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 16148897) = 509607936 * k + 24223346 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 24223346) = 254803968 * k + 12111673 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 12111673) = 382205952 * k + 18167510 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 18167510) = 191102976 * k + 9083755 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 9083755) = 286654464 * k + 13625633 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 13625633) = 429981696 * k + 20438450 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 20438450) = 214990848 * k + 10219225 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 10219225) = 322486272 * k + 15328838 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 15328838) = 161243136 * k + 7664419 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 7664419) = 241864704 * k + 11496629 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 11496629) = 362797056 * k + 17244944 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 17244944) = 181398528 * k + 8622472 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 8622472) = 90699264 * k + 4311236 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 4311236) = 45349632 * k + 2155618 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 2155618) = 22674816 * k + 1077809 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1077809) = 34012224 * k + 1616714 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1616714) = 17006112 * k + 808357 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 808357) = 25509168 * k + 1212536 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 1212536) = 12754584 * k + 606268 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 606268) = 6377292 * k + 303134 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 303134) = 3188646 * k + 151567 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 151567) = 4782969 * k + 227351 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3481 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3481 + 65536 * k)) = 4782969 * k + 254063 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3481 + 65536 * k)) - 1) = 4782969 * k + 254063 := by
  constructor
  · have arg_eq : 82 + 576 * (3481 + 65536 * k) = 37748736 * k + 2005138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2005138) = 18874368 * k + 1002569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1002569) = 28311552 * k + 1503854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1503854) = 14155776 * k + 751927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 751927) = 21233664 * k + 1127891 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1127891) = 31850496 * k + 1691837 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1691837) = 47775744 * k + 2537756 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2537756) = 23887872 * k + 1268878 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1268878) = 11943936 * k + 634439 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 634439) = 17915904 * k + 951659 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 951659) = 26873856 * k + 1427489 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1427489) = 40310784 * k + 2141234 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2141234) = 20155392 * k + 1070617 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1070617) = 30233088 * k + 1605926 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1605926) = 15116544 * k + 802963 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 802963) = 22674816 * k + 1204445 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1204445) = 34012224 * k + 1806668 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1806668) = 17006112 * k + 903334 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 903334) = 8503056 * k + 451667 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 451667) = 12754584 * k + 677501 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 677501) = 19131876 * k + 1016252 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1016252) = 9565938 * k + 508126 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 508126) = 4782969 * k + 254063 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3481 + 65536 * k)) - 1 = 339738624 * k + 18046241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 18046241) = 509607936 * k + 27069362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 27069362) = 254803968 * k + 13534681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 13534681) = 382205952 * k + 20302022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 20302022) = 191102976 * k + 10151011 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 10151011) = 286654464 * k + 15226517 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 15226517) = 429981696 * k + 22839776 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 22839776) = 214990848 * k + 11419888 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 11419888) = 107495424 * k + 5709944 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 5709944) = 53747712 * k + 2854972 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2854972) = 26873856 * k + 1427486 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1427486) = 13436928 * k + 713743 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 713743) = 20155392 * k + 1070615 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1070615) = 30233088 * k + 1605923 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1605923) = 45349632 * k + 2408885 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 2408885) = 68024448 * k + 3613328 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 3613328) = 34012224 * k + 1806664 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1806664) = 17006112 * k + 903332 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 903332) = 8503056 * k + 451666 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 451666) = 4251528 * k + 225833 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 225833) = 6377292 * k + 338750 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 338750) = 3188646 * k + 169375 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 169375) = 4782969 * k + 254063 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3582 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3582 + 65536 * k)) = 4782969 * k + 261434 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3582 + 65536 * k)) - 1) = 4782969 * k + 261434 := by
  constructor
  · have arg_eq : 82 + 576 * (3582 + 65536 * k) = 37748736 * k + 2063314 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2063314) = 18874368 * k + 1031657 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1031657) = 28311552 * k + 1547486 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1547486) = 14155776 * k + 773743 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 773743) = 21233664 * k + 1160615 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1160615) = 31850496 * k + 1740923 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1740923) = 47775744 * k + 2611385 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2611385) = 71663616 * k + 3917078 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 3917078) = 35831808 * k + 1958539 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 1958539) = 53747712 * k + 2937809 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2937809) = 80621568 * k + 4406714 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 4406714) = 40310784 * k + 2203357 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2203357) = 60466176 * k + 3305036 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 3305036) = 30233088 * k + 1652518 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1652518) = 15116544 * k + 826259 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 826259) = 22674816 * k + 1239389 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1239389) = 34012224 * k + 1859084 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1859084) = 17006112 * k + 929542 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 929542) = 8503056 * k + 464771 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 464771) = 12754584 * k + 697157 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 697157) = 19131876 * k + 1045736 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1045736) = 9565938 * k + 522868 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 522868) = 4782969 * k + 261434 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3582 + 65536 * k)) - 1 = 339738624 * k + 18569825 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 18569825) = 509607936 * k + 27854738 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 27854738) = 254803968 * k + 13927369 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 13927369) = 382205952 * k + 20891054 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 20891054) = 191102976 * k + 10445527 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 10445527) = 286654464 * k + 15668291 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 15668291) = 429981696 * k + 23502437 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 23502437) = 644972544 * k + 35253656 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 35253656) = 322486272 * k + 17626828 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 17626828) = 161243136 * k + 8813414 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 8813414) = 80621568 * k + 4406707 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 4406707) = 120932352 * k + 6610061 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 6610061) = 181398528 * k + 9915092 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 9915092) = 90699264 * k + 4957546 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 4957546) = 45349632 * k + 2478773 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 2478773) = 68024448 * k + 3718160 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 3718160) = 34012224 * k + 1859080 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 1859080) = 17006112 * k + 929540 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 929540) = 8503056 * k + 464770 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 464770) = 4251528 * k + 232385 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 232385) = 6377292 * k + 348578 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 348578) = 3188646 * k + 174289 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 174289) = 4782969 * k + 261434 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3737 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3737 + 65536 * k)) = 4782969 * k + 272747 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3737 + 65536 * k)) - 1) = 4782969 * k + 272747 := by
  constructor
  · have arg_eq : 82 + 576 * (3737 + 65536 * k) = 37748736 * k + 2152594 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2152594) = 18874368 * k + 1076297 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1076297) = 28311552 * k + 1614446 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1614446) = 14155776 * k + 807223 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 807223) = 21233664 * k + 1210835 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1210835) = 31850496 * k + 1816253 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1816253) = 47775744 * k + 2724380 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2724380) = 23887872 * k + 1362190 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1362190) = 11943936 * k + 681095 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 681095) = 17915904 * k + 1021643 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1021643) = 26873856 * k + 1532465 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1532465) = 40310784 * k + 2298698 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2298698) = 20155392 * k + 1149349 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1149349) = 30233088 * k + 1724024 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1724024) = 15116544 * k + 862012 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 862012) = 7558272 * k + 431006 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 431006) = 3779136 * k + 215503 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 215503) = 5668704 * k + 323255 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 323255) = 8503056 * k + 484883 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 484883) = 12754584 * k + 727325 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 727325) = 19131876 * k + 1090988 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1090988) = 9565938 * k + 545494 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 545494) = 4782969 * k + 272747 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3737 + 65536 * k)) - 1 = 339738624 * k + 19373345 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 19373345) = 509607936 * k + 29060018 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 29060018) = 254803968 * k + 14530009 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 14530009) = 382205952 * k + 21795014 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 21795014) = 191102976 * k + 10897507 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 10897507) = 286654464 * k + 16346261 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 16346261) = 429981696 * k + 24519392 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 24519392) = 214990848 * k + 12259696 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 12259696) = 107495424 * k + 6129848 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 6129848) = 53747712 * k + 3064924 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3064924) = 26873856 * k + 1532462 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1532462) = 13436928 * k + 766231 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 766231) = 20155392 * k + 1149347 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1149347) = 30233088 * k + 1724021 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1724021) = 45349632 * k + 2586032 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 2586032) = 22674816 * k + 1293016 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1293016) = 11337408 * k + 646508 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 646508) = 5668704 * k + 323254 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 323254) = 2834352 * k + 161627 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 161627) = 4251528 * k + 242441 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 242441) = 6377292 * k + 363662 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 363662) = 3188646 * k + 181831 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 181831) = 4782969 * k + 272747 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3838 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3838 + 65536 * k)) = 4782969 * k + 280118 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3838 + 65536 * k)) - 1) = 4782969 * k + 280118 := by
  constructor
  · have arg_eq : 82 + 576 * (3838 + 65536 * k) = 37748736 * k + 2210770 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2210770) = 18874368 * k + 1105385 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1105385) = 28311552 * k + 1658078 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1658078) = 14155776 * k + 829039 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 829039) = 21233664 * k + 1243559 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1243559) = 31850496 * k + 1865339 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1865339) = 47775744 * k + 2798009 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2798009) = 71663616 * k + 4197014 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 4197014) = 35831808 * k + 2098507 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 2098507) = 53747712 * k + 3147761 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3147761) = 80621568 * k + 4721642 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 4721642) = 40310784 * k + 2360821 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2360821) = 60466176 * k + 3541232 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 3541232) = 30233088 * k + 1770616 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1770616) = 15116544 * k + 885308 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 885308) = 7558272 * k + 442654 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 442654) = 3779136 * k + 221327 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 221327) = 5668704 * k + 331991 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 331991) = 8503056 * k + 497987 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 497987) = 12754584 * k + 746981 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 746981) = 19131876 * k + 1120472 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1120472) = 9565938 * k + 560236 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 560236) = 4782969 * k + 280118 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3838 + 65536 * k)) - 1 = 339738624 * k + 19896929 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 19896929) = 509607936 * k + 29845394 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 29845394) = 254803968 * k + 14922697 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 14922697) = 382205952 * k + 22384046 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 22384046) = 191102976 * k + 11192023 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 11192023) = 286654464 * k + 16788035 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 16788035) = 429981696 * k + 25182053 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 25182053) = 644972544 * k + 37773080 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 37773080) = 322486272 * k + 18886540 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 18886540) = 161243136 * k + 9443270 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 9443270) = 80621568 * k + 4721635 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 4721635) = 120932352 * k + 7082453 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 7082453) = 181398528 * k + 10623680 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 10623680) = 90699264 * k + 5311840 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 5311840) = 45349632 * k + 2655920 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 2655920) = 22674816 * k + 1327960 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1327960) = 11337408 * k + 663980 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 663980) = 5668704 * k + 331990 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 331990) = 2834352 * k + 165995 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 165995) = 4251528 * k + 248993 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 248993) = 6377292 * k + 373490 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 373490) = 3188646 * k + 186745 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 186745) = 4782969 * k + 280118 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4217 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4217 + 65536 * k)) = 1594323 * k + 102593 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4217 + 65536 * k)) - 1) = 1594323 * k + 102593 := by
  constructor
  · have arg_eq : 82 + 576 * (4217 + 65536 * k) = 37748736 * k + 2429074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2429074) = 18874368 * k + 1214537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1214537) = 28311552 * k + 1821806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1821806) = 14155776 * k + 910903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 910903) = 21233664 * k + 1366355 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1366355) = 31850496 * k + 2049533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2049533) = 47775744 * k + 3074300 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3074300) = 23887872 * k + 1537150 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1537150) = 11943936 * k + 768575 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 768575) = 17915904 * k + 1152863 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1152863) = 26873856 * k + 1729295 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1729295) = 40310784 * k + 2593943 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2593943) = 60466176 * k + 3890915 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 3890915) = 90699264 * k + 5836373 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 5836373) = 136048896 * k + 8754560 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 8754560) = 68024448 * k + 4377280 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 4377280) = 34012224 * k + 2188640 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 2188640) = 17006112 * k + 1094320 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1094320) = 8503056 * k + 547160 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 547160) = 4251528 * k + 273580 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 273580) = 2125764 * k + 136790 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 136790) = 1062882 * k + 68395 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 68395) = 1594323 * k + 102593 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4217 + 65536 * k)) - 1 = 339738624 * k + 21861665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 21861665) = 509607936 * k + 32792498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 32792498) = 254803968 * k + 16396249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 16396249) = 382205952 * k + 24594374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 24594374) = 191102976 * k + 12297187 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 12297187) = 286654464 * k + 18445781 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 18445781) = 429981696 * k + 27668672 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 27668672) = 214990848 * k + 13834336 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 13834336) = 107495424 * k + 6917168 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 6917168) = 53747712 * k + 3458584 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3458584) = 26873856 * k + 1729292 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1729292) = 13436928 * k + 864646 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 864646) = 6718464 * k + 432323 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 432323) = 10077696 * k + 648485 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 648485) = 15116544 * k + 972728 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 972728) = 7558272 * k + 486364 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 486364) = 3779136 * k + 243182 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 243182) = 1889568 * k + 121591 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 121591) = 2834352 * k + 182387 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 182387) = 4251528 * k + 273581 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 273581) = 6377292 * k + 410372 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 410372) = 3188646 * k + 205186 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 205186) = 1594323 * k + 102593 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4430 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4430 + 65536 * k)) = 14348907 * k + 969968 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4430 + 65536 * k)) - 1) = 14348907 * k + 969968 := by
  constructor
  · have arg_eq : 82 + 576 * (4430 + 65536 * k) = 37748736 * k + 2551762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2551762) = 18874368 * k + 1275881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1275881) = 28311552 * k + 1913822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1913822) = 14155776 * k + 956911 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 956911) = 21233664 * k + 1435367 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1435367) = 31850496 * k + 2153051 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2153051) = 47775744 * k + 3229577 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3229577) = 71663616 * k + 4844366 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 4844366) = 35831808 * k + 2422183 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 2422183) = 53747712 * k + 3633275 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3633275) = 80621568 * k + 5449913 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 5449913) = 120932352 * k + 8174870 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 8174870) = 60466176 * k + 4087435 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4087435) = 90699264 * k + 6131153 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 6131153) = 136048896 * k + 9196730 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 9196730) = 68024448 * k + 4598365 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 4598365) = 102036672 * k + 6897548 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 6897548) = 51018336 * k + 3448774 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 3448774) = 25509168 * k + 1724387 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 1724387) = 38263752 * k + 2586581 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 2586581) = 57395628 * k + 3879872 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 3879872) = 28697814 * k + 1939936 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 1939936) = 14348907 * k + 969968 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4430 + 65536 * k)) - 1 = 339738624 * k + 22965857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 22965857) = 509607936 * k + 34448786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 34448786) = 254803968 * k + 17224393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 17224393) = 382205952 * k + 25836590 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 25836590) = 191102976 * k + 12918295 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 12918295) = 286654464 * k + 19377443 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 19377443) = 429981696 * k + 29066165 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 29066165) = 644972544 * k + 43599248 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 43599248) = 322486272 * k + 21799624 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 21799624) = 161243136 * k + 10899812 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 10899812) = 80621568 * k + 5449906 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 5449906) = 40310784 * k + 2724953 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2724953) = 60466176 * k + 4087430 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4087430) = 30233088 * k + 2043715 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2043715) = 45349632 * k + 3065573 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3065573) = 68024448 * k + 4598360 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 4598360) = 34012224 * k + 2299180 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 2299180) = 17006112 * k + 1149590 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1149590) = 8503056 * k + 574795 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 574795) = 12754584 * k + 862193 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 862193) = 19131876 * k + 1293290 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1293290) = 9565938 * k + 646645 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 646645) = 14348907 * k + 969968 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4483 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4483 + 65536 * k)) = 1594323 * k + 109064 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4483 + 65536 * k)) - 1) = 1594323 * k + 109064 := by
  constructor
  · have arg_eq : 82 + 576 * (4483 + 65536 * k) = 37748736 * k + 2582290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2582290) = 18874368 * k + 1291145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1291145) = 28311552 * k + 1936718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1936718) = 14155776 * k + 968359 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 968359) = 21233664 * k + 1452539 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1452539) = 31850496 * k + 2178809 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2178809) = 47775744 * k + 3268214 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3268214) = 23887872 * k + 1634107 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1634107) = 35831808 * k + 2451161 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 2451161) = 53747712 * k + 3676742 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3676742) = 26873856 * k + 1838371 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1838371) = 40310784 * k + 2757557 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2757557) = 60466176 * k + 4136336 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4136336) = 30233088 * k + 2068168 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2068168) = 15116544 * k + 1034084 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1034084) = 7558272 * k + 517042 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 517042) = 3779136 * k + 258521 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 258521) = 5668704 * k + 387782 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 387782) = 2834352 * k + 193891 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 193891) = 4251528 * k + 290837 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 290837) = 6377292 * k + 436256 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 436256) = 3188646 * k + 218128 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 218128) = 1594323 * k + 109064 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4483 + 65536 * k)) - 1 = 339738624 * k + 23240609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 23240609) = 509607936 * k + 34860914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 34860914) = 254803968 * k + 17430457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 17430457) = 382205952 * k + 26145686 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 26145686) = 191102976 * k + 13072843 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 13072843) = 286654464 * k + 19609265 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 19609265) = 429981696 * k + 29413898 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 29413898) = 214990848 * k + 14706949 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 14706949) = 322486272 * k + 22060424 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 22060424) = 161243136 * k + 11030212 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 11030212) = 80621568 * k + 5515106 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 5515106) = 40310784 * k + 2757553 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2757553) = 60466176 * k + 4136330 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4136330) = 30233088 * k + 2068165 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2068165) = 45349632 * k + 3102248 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3102248) = 22674816 * k + 1551124 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1551124) = 11337408 * k + 775562 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 775562) = 5668704 * k + 387781 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 387781) = 8503056 * k + 581672 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 581672) = 4251528 * k + 290836 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 290836) = 2125764 * k + 145418 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 145418) = 1062882 * k + 72709 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 72709) = 1594323 * k + 109064 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4523 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4523 + 65536 * k)) = 4782969 * k + 330110 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4523 + 65536 * k)) - 1) = 4782969 * k + 330110 := by
  constructor
  · have arg_eq : 82 + 576 * (4523 + 65536 * k) = 37748736 * k + 2605330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2605330) = 18874368 * k + 1302665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1302665) = 28311552 * k + 1953998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1953998) = 14155776 * k + 976999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 976999) = 21233664 * k + 1465499 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1465499) = 31850496 * k + 2198249 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2198249) = 47775744 * k + 3297374 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3297374) = 23887872 * k + 1648687 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1648687) = 35831808 * k + 2473031 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 2473031) = 53747712 * k + 3709547 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3709547) = 80621568 * k + 5564321 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 5564321) = 120932352 * k + 8346482 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 8346482) = 60466176 * k + 4173241 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4173241) = 90699264 * k + 6259862 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 6259862) = 45349632 * k + 3129931 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3129931) = 68024448 * k + 4694897 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 4694897) = 102036672 * k + 7042346 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 7042346) = 51018336 * k + 3521173 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 3521173) = 76527504 * k + 5281760 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 5281760) = 38263752 * k + 2640880 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 2640880) = 19131876 * k + 1320440 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1320440) = 9565938 * k + 660220 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 660220) = 4782969 * k + 330110 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4523 + 65536 * k)) - 1 = 339738624 * k + 23447969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 23447969) = 509607936 * k + 35171954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 35171954) = 254803968 * k + 17585977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 17585977) = 382205952 * k + 26378966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 26378966) = 191102976 * k + 13189483 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 13189483) = 286654464 * k + 19784225 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 19784225) = 429981696 * k + 29676338 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 29676338) = 214990848 * k + 14838169 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 14838169) = 322486272 * k + 22257254 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 22257254) = 161243136 * k + 11128627 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 11128627) = 241864704 * k + 16692941 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 16692941) = 362797056 * k + 25039412 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 25039412) = 181398528 * k + 12519706 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 12519706) = 90699264 * k + 6259853 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 6259853) = 136048896 * k + 9389780 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 9389780) = 68024448 * k + 4694890 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 4694890) = 34012224 * k + 2347445 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 2347445) = 51018336 * k + 3521168 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 3521168) = 25509168 * k + 1760584 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 1760584) = 12754584 * k + 880292 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 880292) = 6377292 * k + 440146 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 440146) = 3188646 * k + 220073 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 220073) = 4782969 * k + 330110 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4793 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4793 + 65536 * k)) = 1594323 * k + 116606 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4793 + 65536 * k)) - 1) = 1594323 * k + 116606 := by
  constructor
  · have arg_eq : 82 + 576 * (4793 + 65536 * k) = 37748736 * k + 2760850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2760850) = 18874368 * k + 1380425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1380425) = 28311552 * k + 2070638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2070638) = 14155776 * k + 1035319 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1035319) = 21233664 * k + 1552979 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1552979) = 31850496 * k + 2329469 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2329469) = 47775744 * k + 3494204 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3494204) = 23887872 * k + 1747102 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1747102) = 11943936 * k + 873551 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 873551) = 17915904 * k + 1310327 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1310327) = 26873856 * k + 1965491 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1965491) = 40310784 * k + 2948237 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2948237) = 60466176 * k + 4422356 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 4422356) = 30233088 * k + 2211178 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2211178) = 15116544 * k + 1105589 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1105589) = 22674816 * k + 1658384 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1658384) = 11337408 * k + 829192 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 829192) = 5668704 * k + 414596 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 414596) = 2834352 * k + 207298 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 207298) = 1417176 * k + 103649 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 103649) = 2125764 * k + 155474 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 155474) = 1062882 * k + 77737 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 77737) = 1594323 * k + 116606 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4793 + 65536 * k)) - 1 = 339738624 * k + 24847649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 24847649) = 509607936 * k + 37271474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 37271474) = 254803968 * k + 18635737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 18635737) = 382205952 * k + 27953606 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 27953606) = 191102976 * k + 13976803 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 13976803) = 286654464 * k + 20965205 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 20965205) = 429981696 * k + 31447808 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 31447808) = 214990848 * k + 15723904 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 15723904) = 107495424 * k + 7861952 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 7861952) = 53747712 * k + 3930976 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3930976) = 26873856 * k + 1965488 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1965488) = 13436928 * k + 982744 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 982744) = 6718464 * k + 491372 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 491372) = 3359232 * k + 245686 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 245686) = 1679616 * k + 122843 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 122843) = 2519424 * k + 184265 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 184265) = 3779136 * k + 276398 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 276398) = 1889568 * k + 138199 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 138199) = 2834352 * k + 207299 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 207299) = 4251528 * k + 310949 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 310949) = 6377292 * k + 466424 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 466424) = 3188646 * k + 233212 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 233212) = 1594323 * k + 116606 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4859 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (4859 + 65536 * k)) = 531441 * k + 39404 ∧
    shortcutStep^[22] (9 * (82 + 576 * (4859 + 65536 * k)) - 1) = 531441 * k + 39404 := by
  constructor
  · have arg_eq : 82 + 576 * (4859 + 65536 * k) = 37748736 * k + 2798866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2798866) = 18874368 * k + 1399433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1399433) = 28311552 * k + 2099150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2099150) = 14155776 * k + 1049575 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1049575) = 21233664 * k + 1574363 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1574363) = 31850496 * k + 2361545 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2361545) = 47775744 * k + 3542318 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3542318) = 23887872 * k + 1771159 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1771159) = 35831808 * k + 2656739 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 2656739) = 53747712 * k + 3985109 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3985109) = 80621568 * k + 5977664 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 5977664) = 40310784 * k + 2988832 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2988832) = 20155392 * k + 1494416 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1494416) = 10077696 * k + 747208 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 747208) = 5038848 * k + 373604 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 373604) = 2519424 * k + 186802 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 186802) = 1259712 * k + 93401 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 93401) = 1889568 * k + 140102 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 140102) = 944784 * k + 70051 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 70051) = 1417176 * k + 105077 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 105077) = 2125764 * k + 157616 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 157616) = 1062882 * k + 78808 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 78808) = 531441 * k + 39404 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (4859 + 65536 * k)) - 1 = 339738624 * k + 25189793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 25189793) = 509607936 * k + 37784690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 37784690) = 254803968 * k + 18892345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 18892345) = 382205952 * k + 28338518 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 28338518) = 191102976 * k + 14169259 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 14169259) = 286654464 * k + 21253889 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 21253889) = 429981696 * k + 31880834 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 31880834) = 214990848 * k + 15940417 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 15940417) = 322486272 * k + 23910626 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 23910626) = 161243136 * k + 11955313 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 11955313) = 241864704 * k + 17932970 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 17932970) = 120932352 * k + 8966485 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 8966485) = 181398528 * k + 13449728 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 13449728) = 90699264 * k + 6724864 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 6724864) = 45349632 * k + 3362432 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3362432) = 22674816 * k + 1681216 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1681216) = 11337408 * k + 840608 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 840608) = 5668704 * k + 420304 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 420304) = 2834352 * k + 210152 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 210152) = 1417176 * k + 105076 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 105076) = 708588 * k + 52538 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 52538) = 354294 * k + 26269 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 26269) = 531441 * k + 39404 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5389 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (5389 + 65536 * k)) = 1594323 * k + 131105 ∧
    shortcutStep^[22] (9 * (82 + 576 * (5389 + 65536 * k)) - 1) = 1594323 * k + 131105 := by
  constructor
  · have arg_eq : 82 + 576 * (5389 + 65536 * k) = 37748736 * k + 3104146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3104146) = 18874368 * k + 1552073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1552073) = 28311552 * k + 2328110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2328110) = 14155776 * k + 1164055 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1164055) = 21233664 * k + 1746083 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1746083) = 31850496 * k + 2619125 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2619125) = 47775744 * k + 3928688 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 3928688) = 23887872 * k + 1964344 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1964344) = 11943936 * k + 982172 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 982172) = 5971968 * k + 491086 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 491086) = 2985984 * k + 245543 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 245543) = 4478976 * k + 368315 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 368315) = 6718464 * k + 552473 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 552473) = 10077696 * k + 828710 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 828710) = 5038848 * k + 414355 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 414355) = 7558272 * k + 621533 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 621533) = 11337408 * k + 932300 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 932300) = 5668704 * k + 466150 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 466150) = 2834352 * k + 233075 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 233075) = 4251528 * k + 349613 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 349613) = 6377292 * k + 524420 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 524420) = 3188646 * k + 262210 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 262210) = 1594323 * k + 131105 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (5389 + 65536 * k)) - 1 = 339738624 * k + 27937313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 27937313) = 509607936 * k + 41905970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 41905970) = 254803968 * k + 20952985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 20952985) = 382205952 * k + 31429478 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 31429478) = 191102976 * k + 15714739 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 15714739) = 286654464 * k + 23572109 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 23572109) = 429981696 * k + 35358164 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 35358164) = 214990848 * k + 17679082 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 17679082) = 107495424 * k + 8839541 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 8839541) = 161243136 * k + 13259312 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 13259312) = 80621568 * k + 6629656 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 6629656) = 40310784 * k + 3314828 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3314828) = 20155392 * k + 1657414 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1657414) = 10077696 * k + 828707 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 828707) = 15116544 * k + 1243061 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1243061) = 22674816 * k + 1864592 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1864592) = 11337408 * k + 932296 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 932296) = 5668704 * k + 466148 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 466148) = 2834352 * k + 233074 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 233074) = 1417176 * k + 116537 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 116537) = 2125764 * k + 174806 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 174806) = 1062882 * k + 87403 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 87403) = 1594323 * k + 131105 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5561 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (5561 + 65536 * k)) = 1594323 * k + 135290 ∧
    shortcutStep^[22] (9 * (82 + 576 * (5561 + 65536 * k)) - 1) = 1594323 * k + 135290 := by
  constructor
  · have arg_eq : 82 + 576 * (5561 + 65536 * k) = 37748736 * k + 3203218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3203218) = 18874368 * k + 1601609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1601609) = 28311552 * k + 2402414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2402414) = 14155776 * k + 1201207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1201207) = 21233664 * k + 1801811 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1801811) = 31850496 * k + 2702717 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2702717) = 47775744 * k + 4054076 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4054076) = 23887872 * k + 2027038 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2027038) = 11943936 * k + 1013519 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1013519) = 17915904 * k + 1520279 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1520279) = 26873856 * k + 2280419 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2280419) = 40310784 * k + 3420629 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3420629) = 60466176 * k + 5130944 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 5130944) = 30233088 * k + 2565472 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2565472) = 15116544 * k + 1282736 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1282736) = 7558272 * k + 641368 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 641368) = 3779136 * k + 320684 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 320684) = 1889568 * k + 160342 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 160342) = 944784 * k + 80171 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 80171) = 1417176 * k + 120257 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 120257) = 2125764 * k + 180386 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 180386) = 1062882 * k + 90193 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 90193) = 1594323 * k + 135290 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (5561 + 65536 * k)) - 1 = 339738624 * k + 28828961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 28828961) = 509607936 * k + 43243442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 43243442) = 254803968 * k + 21621721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 21621721) = 382205952 * k + 32432582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 32432582) = 191102976 * k + 16216291 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 16216291) = 286654464 * k + 24324437 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 24324437) = 429981696 * k + 36486656 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 36486656) = 214990848 * k + 18243328 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 18243328) = 107495424 * k + 9121664 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 9121664) = 53747712 * k + 4560832 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 4560832) = 26873856 * k + 2280416 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2280416) = 13436928 * k + 1140208 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1140208) = 6718464 * k + 570104 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 570104) = 3359232 * k + 285052 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 285052) = 1679616 * k + 142526 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 142526) = 839808 * k + 71263 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 71263) = 1259712 * k + 106895 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 106895) = 1889568 * k + 160343 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 160343) = 2834352 * k + 240515 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 240515) = 4251528 * k + 360773 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 360773) = 6377292 * k + 541160 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 541160) = 3188646 * k + 270580 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 270580) = 1594323 * k + 135290 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5665 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (5665 + 65536 * k)) = 1594323 * k + 137819 ∧
    shortcutStep^[22] (9 * (82 + 576 * (5665 + 65536 * k)) - 1) = 1594323 * k + 137819 := by
  constructor
  · have arg_eq : 82 + 576 * (5665 + 65536 * k) = 37748736 * k + 3263122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3263122) = 18874368 * k + 1631561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1631561) = 28311552 * k + 2447342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2447342) = 14155776 * k + 1223671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1223671) = 21233664 * k + 1835507 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1835507) = 31850496 * k + 2753261 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2753261) = 47775744 * k + 4129892 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4129892) = 23887872 * k + 2064946 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2064946) = 11943936 * k + 1032473 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1032473) = 17915904 * k + 1548710 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1548710) = 8957952 * k + 774355 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 774355) = 13436928 * k + 1161533 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1161533) = 20155392 * k + 1742300 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1742300) = 10077696 * k + 871150 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 871150) = 5038848 * k + 435575 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 435575) = 7558272 * k + 653363 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 653363) = 11337408 * k + 980045 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 980045) = 17006112 * k + 1470068 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1470068) = 8503056 * k + 735034 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 735034) = 4251528 * k + 367517 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 367517) = 6377292 * k + 551276 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 551276) = 3188646 * k + 275638 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 275638) = 1594323 * k + 137819 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (5665 + 65536 * k)) - 1 = 339738624 * k + 29368097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 29368097) = 509607936 * k + 44052146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 44052146) = 254803968 * k + 22026073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 22026073) = 382205952 * k + 33039110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 33039110) = 191102976 * k + 16519555 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 16519555) = 286654464 * k + 24779333 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 24779333) = 429981696 * k + 37169000 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 37169000) = 214990848 * k + 18584500 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 18584500) = 107495424 * k + 9292250 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 9292250) = 53747712 * k + 4646125 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 4646125) = 80621568 * k + 6969188 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 6969188) = 40310784 * k + 3484594 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3484594) = 20155392 * k + 1742297 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1742297) = 30233088 * k + 2613446 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2613446) = 15116544 * k + 1306723 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1306723) = 22674816 * k + 1960085 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1960085) = 34012224 * k + 2940128 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 2940128) = 17006112 * k + 1470064 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1470064) = 8503056 * k + 735032 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 735032) = 4251528 * k + 367516 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 367516) = 2125764 * k + 183758 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 183758) = 1062882 * k + 91879 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 91879) = 1594323 * k + 137819 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5857 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (5857 + 65536 * k)) = 1594323 * k + 142490 ∧
    shortcutStep^[22] (9 * (82 + 576 * (5857 + 65536 * k)) - 1) = 1594323 * k + 142490 := by
  constructor
  · have arg_eq : 82 + 576 * (5857 + 65536 * k) = 37748736 * k + 3373714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3373714) = 18874368 * k + 1686857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1686857) = 28311552 * k + 2530286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2530286) = 14155776 * k + 1265143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1265143) = 21233664 * k + 1897715 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1897715) = 31850496 * k + 2846573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2846573) = 47775744 * k + 4269860 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 4269860) = 23887872 * k + 2134930 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 2134930) = 11943936 * k + 1067465 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1067465) = 17915904 * k + 1601198 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1601198) = 8957952 * k + 800599 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 800599) = 13436928 * k + 1200899 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1200899) = 20155392 * k + 1801349 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1801349) = 30233088 * k + 2702024 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2702024) = 15116544 * k + 1351012 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1351012) = 7558272 * k + 675506 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 675506) = 3779136 * k + 337753 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 337753) = 5668704 * k + 506630 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 506630) = 2834352 * k + 253315 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 253315) = 4251528 * k + 379973 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 379973) = 6377292 * k + 569960 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 569960) = 3188646 * k + 284980 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 284980) = 1594323 * k + 142490 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (5857 + 65536 * k)) - 1 = 339738624 * k + 30363425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 30363425) = 509607936 * k + 45545138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 45545138) = 254803968 * k + 22772569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 22772569) = 382205952 * k + 34158854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 34158854) = 191102976 * k + 17079427 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 17079427) = 286654464 * k + 25619141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 25619141) = 429981696 * k + 38428712 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 38428712) = 214990848 * k + 19214356 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 19214356) = 107495424 * k + 9607178 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 9607178) = 53747712 * k + 4803589 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 4803589) = 80621568 * k + 7205384 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7205384) = 40310784 * k + 3602692 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3602692) = 20155392 * k + 1801346 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1801346) = 10077696 * k + 900673 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 900673) = 15116544 * k + 1351010 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1351010) = 7558272 * k + 675505 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 675505) = 11337408 * k + 1013258 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1013258) = 5668704 * k + 506629 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 506629) = 8503056 * k + 759944 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 759944) = 4251528 * k + 379972 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 379972) = 2125764 * k + 189986 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 189986) = 1062882 * k + 94993 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 94993) = 1594323 * k + 142490 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22B
