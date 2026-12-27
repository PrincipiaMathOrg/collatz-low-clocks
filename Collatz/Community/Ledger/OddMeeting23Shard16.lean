import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard16 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard16

open CollatzConjecture.QBDirectMeeting

theorem meet23_19054 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19054 + 32768 * k)) = 4782969 * k + 2781344 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19054 + 32768 * k)) - 1) = 4782969 * k + 2781344 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19054 + 32768 * k) = 75497472 * k + 43902514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 43902514) = 37748736 * k + 21951257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 21951257) = 56623104 * k + 32926886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 32926886) = 28311552 * k + 16463443 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16463443) = 42467328 * k + 24695165 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 24695165) = 63700992 * k + 37042748 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 37042748) = 31850496 * k + 18521374 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 18521374) = 15925248 * k + 9260687 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9260687) = 23887872 * k + 13891031 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 13891031) = 35831808 * k + 20836547 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 20836547) = 53747712 * k + 31254821 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 31254821) = 80621568 * k + 46882232 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 46882232) = 40310784 * k + 23441116 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23441116) = 20155392 * k + 11720558 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 11720558) = 10077696 * k + 5860279 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5860279) = 15116544 * k + 8790419 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8790419) = 22674816 * k + 13185629 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13185629) = 34012224 * k + 19778444 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 19778444) = 17006112 * k + 9889222 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 9889222) = 8503056 * k + 4944611 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4944611) = 12754584 * k + 7416917 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 7416917) = 19131876 * k + 11125376 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 11125376) = 9565938 * k + 5562688 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5562688) = 4782969 * k + 2781344 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19054 + 32768 * k)) - 1 = 679477248 * k + 395122625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 395122625) = 1019215872 * k + 592683938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 592683938) = 509607936 * k + 296341969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 296341969) = 764411904 * k + 444512954 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 444512954) = 382205952 * k + 222256477 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 222256477) = 573308928 * k + 333384716 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 333384716) = 286654464 * k + 166692358 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 166692358) = 143327232 * k + 83346179 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 83346179) = 214990848 * k + 125019269 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 125019269) = 322486272 * k + 187528904 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 187528904) = 161243136 * k + 93764452 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 93764452) = 80621568 * k + 46882226 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 46882226) = 40310784 * k + 23441113 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23441113) = 60466176 * k + 35161670 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 35161670) = 30233088 * k + 17580835 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 17580835) = 45349632 * k + 26371253 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 26371253) = 68024448 * k + 39556880 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 39556880) = 34012224 * k + 19778440 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 19778440) = 17006112 * k + 9889220 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 9889220) = 8503056 * k + 4944610 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4944610) = 4251528 * k + 2472305 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2472305) = 6377292 * k + 3708458 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3708458) = 3188646 * k + 1854229 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1854229) = 4782969 * k + 2781344 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19182 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19182 + 32768 * k)) = 4782969 * k + 2800028 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19182 + 32768 * k)) - 1) = 4782969 * k + 2800028 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19182 + 32768 * k) = 75497472 * k + 44197426 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 44197426) = 37748736 * k + 22098713 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22098713) = 56623104 * k + 33148070 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 33148070) = 28311552 * k + 16574035 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16574035) = 42467328 * k + 24861053 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 24861053) = 63700992 * k + 37291580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 37291580) = 31850496 * k + 18645790 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 18645790) = 15925248 * k + 9322895 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9322895) = 23887872 * k + 13984343 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 13984343) = 35831808 * k + 20976515 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 20976515) = 53747712 * k + 31464773 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 31464773) = 80621568 * k + 47197160 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47197160) = 40310784 * k + 23598580 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23598580) = 20155392 * k + 11799290 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 11799290) = 10077696 * k + 5899645 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5899645) = 15116544 * k + 8849468 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8849468) = 7558272 * k + 4424734 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4424734) = 3779136 * k + 2212367 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2212367) = 5668704 * k + 3318551 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3318551) = 8503056 * k + 4977827 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4977827) = 12754584 * k + 7466741 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 7466741) = 19131876 * k + 11200112 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 11200112) = 9565938 * k + 5600056 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5600056) = 4782969 * k + 2800028 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19182 + 32768 * k)) - 1 = 679477248 * k + 397776833 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 397776833) = 1019215872 * k + 596665250 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 596665250) = 509607936 * k + 298332625 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 298332625) = 764411904 * k + 447498938 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 447498938) = 382205952 * k + 223749469 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 223749469) = 573308928 * k + 335624204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 335624204) = 286654464 * k + 167812102 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 167812102) = 143327232 * k + 83906051 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 83906051) = 214990848 * k + 125859077 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 125859077) = 322486272 * k + 188788616 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 188788616) = 161243136 * k + 94394308 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 94394308) = 80621568 * k + 47197154 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47197154) = 40310784 * k + 23598577 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23598577) = 60466176 * k + 35397866 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 35397866) = 30233088 * k + 17698933 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 17698933) = 45349632 * k + 26548400 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 26548400) = 22674816 * k + 13274200 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13274200) = 11337408 * k + 6637100 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6637100) = 5668704 * k + 3318550 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3318550) = 2834352 * k + 1659275 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1659275) = 4251528 * k + 2488913 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2488913) = 6377292 * k + 3733370 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3733370) = 3188646 * k + 1866685 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1866685) = 4782969 * k + 2800028 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19358 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19358 + 32768 * k)) = 1594323 * k + 941906 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19358 + 32768 * k)) - 1) = 1594323 * k + 941906 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19358 + 32768 * k) = 75497472 * k + 44602930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 44602930) = 37748736 * k + 22301465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22301465) = 56623104 * k + 33452198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 33452198) = 28311552 * k + 16726099 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16726099) = 42467328 * k + 25089149 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 25089149) = 63700992 * k + 37633724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 37633724) = 31850496 * k + 18816862 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 18816862) = 15925248 * k + 9408431 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9408431) = 23887872 * k + 14112647 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14112647) = 35831808 * k + 21168971 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 21168971) = 53747712 * k + 31753457 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 31753457) = 80621568 * k + 47630186 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47630186) = 40310784 * k + 23815093 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23815093) = 60466176 * k + 35722640 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 35722640) = 30233088 * k + 17861320 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 17861320) = 15116544 * k + 8930660 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8930660) = 7558272 * k + 4465330 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4465330) = 3779136 * k + 2232665 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2232665) = 5668704 * k + 3348998 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3348998) = 2834352 * k + 1674499 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1674499) = 4251528 * k + 2511749 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2511749) = 6377292 * k + 3767624 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3767624) = 3188646 * k + 1883812 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1883812) = 1594323 * k + 941906 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19358 + 32768 * k)) - 1 = 679477248 * k + 401426369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 401426369) = 1019215872 * k + 602139554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 602139554) = 509607936 * k + 301069777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 301069777) = 764411904 * k + 451604666 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 451604666) = 382205952 * k + 225802333 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 225802333) = 573308928 * k + 338703500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 338703500) = 286654464 * k + 169351750 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 169351750) = 143327232 * k + 84675875 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 84675875) = 214990848 * k + 127013813 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 127013813) = 322486272 * k + 190520720 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 190520720) = 161243136 * k + 95260360 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 95260360) = 80621568 * k + 47630180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47630180) = 40310784 * k + 23815090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 23815090) = 20155392 * k + 11907545 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 11907545) = 30233088 * k + 17861318 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 17861318) = 15116544 * k + 8930659 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8930659) = 22674816 * k + 13395989 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13395989) = 34012224 * k + 20093984 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 20093984) = 17006112 * k + 10046992 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 10046992) = 8503056 * k + 5023496 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5023496) = 4251528 * k + 2511748 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2511748) = 2125764 * k + 1255874 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1255874) = 1062882 * k + 627937 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 627937) = 1594323 * k + 941906 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19446 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19446 + 32768 * k)) = 14348907 * k + 8515685 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19446 + 32768 * k)) - 1) = 14348907 * k + 8515685 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19446 + 32768 * k) = 75497472 * k + 44805682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 44805682) = 37748736 * k + 22402841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22402841) = 56623104 * k + 33604262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 33604262) = 28311552 * k + 16802131 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16802131) = 42467328 * k + 25203197 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 25203197) = 63700992 * k + 37804796 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 37804796) = 31850496 * k + 18902398 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 18902398) = 15925248 * k + 9451199 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9451199) = 23887872 * k + 14176799 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14176799) = 35831808 * k + 21265199 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 21265199) = 53747712 * k + 31897799 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 31897799) = 80621568 * k + 47846699 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47846699) = 120932352 * k + 71770049 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 71770049) = 181398528 * k + 107655074 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 107655074) = 90699264 * k + 53827537 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 53827537) = 136048896 * k + 80741306 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 80741306) = 68024448 * k + 40370653 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 40370653) = 102036672 * k + 60555980 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 60555980) = 51018336 * k + 30277990 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 30277990) = 25509168 * k + 15138995 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 15138995) = 38263752 * k + 22708493 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 22708493) = 57395628 * k + 34062740 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 34062740) = 28697814 * k + 17031370 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 17031370) = 14348907 * k + 8515685 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19446 + 32768 * k)) - 1 = 679477248 * k + 403251137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 403251137) = 1019215872 * k + 604876706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 604876706) = 509607936 * k + 302438353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 302438353) = 764411904 * k + 453657530 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 453657530) = 382205952 * k + 226828765 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 226828765) = 573308928 * k + 340243148 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 340243148) = 286654464 * k + 170121574 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 170121574) = 143327232 * k + 85060787 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 85060787) = 214990848 * k + 127591181 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 127591181) = 322486272 * k + 191386772 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 191386772) = 161243136 * k + 95693386 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 95693386) = 80621568 * k + 47846693 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 47846693) = 120932352 * k + 71770040 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 71770040) = 60466176 * k + 35885020 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 35885020) = 30233088 * k + 17942510 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 17942510) = 15116544 * k + 8971255 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8971255) = 22674816 * k + 13456883 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13456883) = 34012224 * k + 20185325 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 20185325) = 51018336 * k + 30277988 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 30277988) = 25509168 * k + 15138994 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 15138994) = 12754584 * k + 7569497 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 7569497) = 19131876 * k + 11354246 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 11354246) = 9565938 * k + 5677123 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5677123) = 14348907 * k + 8515685 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19587 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19587 + 32768 * k)) = 1594323 * k + 953048 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19587 + 32768 * k)) - 1) = 1594323 * k + 953048 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19587 + 32768 * k) = 75497472 * k + 45130546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 45130546) = 37748736 * k + 22565273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22565273) = 56623104 * k + 33847910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 33847910) = 28311552 * k + 16923955 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16923955) = 42467328 * k + 25385933 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 25385933) = 63700992 * k + 38078900 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 38078900) = 31850496 * k + 19039450 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19039450) = 15925248 * k + 9519725 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9519725) = 23887872 * k + 14279588 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14279588) = 11943936 * k + 7139794 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7139794) = 5971968 * k + 3569897 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3569897) = 8957952 * k + 5354846 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5354846) = 4478976 * k + 2677423 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2677423) = 6718464 * k + 4016135 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4016135) = 10077696 * k + 6024203 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6024203) = 15116544 * k + 9036305 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9036305) = 22674816 * k + 13554458 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13554458) = 11337408 * k + 6777229 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6777229) = 17006112 * k + 10165844 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 10165844) = 8503056 * k + 5082922 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5082922) = 4251528 * k + 2541461 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2541461) = 6377292 * k + 3812192 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3812192) = 3188646 * k + 1906096 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1906096) = 1594323 * k + 953048 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19587 + 32768 * k)) - 1 = 679477248 * k + 406174913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 406174913) = 1019215872 * k + 609262370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 609262370) = 509607936 * k + 304631185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 304631185) = 764411904 * k + 456946778 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 456946778) = 382205952 * k + 228473389 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 228473389) = 573308928 * k + 342710084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 342710084) = 286654464 * k + 171355042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 171355042) = 143327232 * k + 85677521 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 85677521) = 214990848 * k + 128516282 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 128516282) = 107495424 * k + 64258141 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 64258141) = 161243136 * k + 96387212 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 96387212) = 80621568 * k + 48193606 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 48193606) = 40310784 * k + 24096803 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 24096803) = 60466176 * k + 36145205 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 36145205) = 90699264 * k + 54217808 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 54217808) = 45349632 * k + 27108904 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 27108904) = 22674816 * k + 13554452 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13554452) = 11337408 * k + 6777226 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6777226) = 5668704 * k + 3388613 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3388613) = 8503056 * k + 5082920 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5082920) = 4251528 * k + 2541460 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2541460) = 2125764 * k + 1270730 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1270730) = 1062882 * k + 635365 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 635365) = 1594323 * k + 953048 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19811 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19811 + 32768 * k)) = 1594323 * k + 963947 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19811 + 32768 * k)) - 1) = 1594323 * k + 963947 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19811 + 32768 * k) = 75497472 * k + 45646642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 45646642) = 37748736 * k + 22823321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22823321) = 56623104 * k + 34234982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 34234982) = 28311552 * k + 17117491 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17117491) = 42467328 * k + 25676237 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 25676237) = 63700992 * k + 38514356 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 38514356) = 31850496 * k + 19257178 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19257178) = 15925248 * k + 9628589 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9628589) = 23887872 * k + 14442884 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14442884) = 11943936 * k + 7221442 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7221442) = 5971968 * k + 3610721 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3610721) = 8957952 * k + 5416082 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5416082) = 4478976 * k + 2708041 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2708041) = 6718464 * k + 4062062 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4062062) = 3359232 * k + 2031031 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2031031) = 5038848 * k + 3046547 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3046547) = 7558272 * k + 4569821 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4569821) = 11337408 * k + 6854732 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6854732) = 5668704 * k + 3427366 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3427366) = 2834352 * k + 1713683 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1713683) = 4251528 * k + 2570525 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2570525) = 6377292 * k + 3855788 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3855788) = 3188646 * k + 1927894 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1927894) = 1594323 * k + 963947 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19811 + 32768 * k)) - 1 = 679477248 * k + 410819777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 410819777) = 1019215872 * k + 616229666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 616229666) = 509607936 * k + 308114833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 308114833) = 764411904 * k + 462172250 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 462172250) = 382205952 * k + 231086125 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 231086125) = 573308928 * k + 346629188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 346629188) = 286654464 * k + 173314594 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 173314594) = 143327232 * k + 86657297 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 86657297) = 214990848 * k + 129985946 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 129985946) = 107495424 * k + 64992973 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 64992973) = 161243136 * k + 97489460 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 97489460) = 80621568 * k + 48744730 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 48744730) = 40310784 * k + 24372365 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 24372365) = 60466176 * k + 36558548 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 36558548) = 30233088 * k + 18279274 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 18279274) = 15116544 * k + 9139637 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9139637) = 22674816 * k + 13709456 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13709456) = 11337408 * k + 6854728 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6854728) = 5668704 * k + 3427364 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3427364) = 2834352 * k + 1713682 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1713682) = 1417176 * k + 856841 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 856841) = 2125764 * k + 1285262 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1285262) = 1062882 * k + 642631 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 642631) = 1594323 * k + 963947 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_19869 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (19869 + 32768 * k)) = 4782969 * k + 2900306 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (19869 + 32768 * k)) - 1) = 4782969 * k + 2900306 := by
  constructor
  · have arg_eq : 2098 + 2304 * (19869 + 32768 * k) = 75497472 * k + 45780274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 45780274) = 37748736 * k + 22890137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 22890137) = 56623104 * k + 34335206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 34335206) = 28311552 * k + 17167603 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17167603) = 42467328 * k + 25751405 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 25751405) = 63700992 * k + 38627108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 38627108) = 31850496 * k + 19313554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19313554) = 15925248 * k + 9656777 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9656777) = 23887872 * k + 14485166 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14485166) = 11943936 * k + 7242583 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7242583) = 17915904 * k + 10863875 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 10863875) = 26873856 * k + 16295813 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 16295813) = 40310784 * k + 24443720 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 24443720) = 20155392 * k + 12221860 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 12221860) = 10077696 * k + 6110930 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6110930) = 5038848 * k + 3055465 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3055465) = 7558272 * k + 4583198 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4583198) = 3779136 * k + 2291599 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2291599) = 5668704 * k + 3437399 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3437399) = 8503056 * k + 5156099 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5156099) = 12754584 * k + 7734149 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 7734149) = 19131876 * k + 11601224 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 11601224) = 9565938 * k + 5800612 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5800612) = 4782969 * k + 2900306 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (19869 + 32768 * k)) - 1 = 679477248 * k + 412022465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 412022465) = 1019215872 * k + 618033698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 618033698) = 509607936 * k + 309016849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 309016849) = 764411904 * k + 463525274 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 463525274) = 382205952 * k + 231762637 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 231762637) = 573308928 * k + 347643956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 347643956) = 286654464 * k + 173821978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 173821978) = 143327232 * k + 86910989 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 86910989) = 214990848 * k + 130366484 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 130366484) = 107495424 * k + 65183242 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 65183242) = 53747712 * k + 32591621 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 32591621) = 80621568 * k + 48887432 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 48887432) = 40310784 * k + 24443716 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 24443716) = 20155392 * k + 12221858 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 12221858) = 10077696 * k + 6110929 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6110929) = 15116544 * k + 9166394 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9166394) = 7558272 * k + 4583197 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4583197) = 11337408 * k + 6874796 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6874796) = 5668704 * k + 3437398 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3437398) = 2834352 * k + 1718699 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1718699) = 4251528 * k + 2578049 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2578049) = 6377292 * k + 3867074 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3867074) = 3188646 * k + 1933537 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1933537) = 4782969 * k + 2900306 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20195 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20195 + 32768 * k)) = 1594323 * k + 982631 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20195 + 32768 * k)) - 1) = 1594323 * k + 982631 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20195 + 32768 * k) = 75497472 * k + 46531378 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 46531378) = 37748736 * k + 23265689 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 23265689) = 56623104 * k + 34898534 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 34898534) = 28311552 * k + 17449267 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17449267) = 42467328 * k + 26173901 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 26173901) = 63700992 * k + 39260852 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 39260852) = 31850496 * k + 19630426 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19630426) = 15925248 * k + 9815213 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9815213) = 23887872 * k + 14722820 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14722820) = 11943936 * k + 7361410 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7361410) = 5971968 * k + 3680705 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3680705) = 8957952 * k + 5521058 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5521058) = 4478976 * k + 2760529 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2760529) = 6718464 * k + 4140794 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4140794) = 3359232 * k + 2070397 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2070397) = 5038848 * k + 3105596 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3105596) = 2519424 * k + 1552798 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1552798) = 1259712 * k + 776399 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 776399) = 1889568 * k + 1164599 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1164599) = 2834352 * k + 1746899 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1746899) = 4251528 * k + 2620349 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2620349) = 6377292 * k + 3930524 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3930524) = 3188646 * k + 1965262 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1965262) = 1594323 * k + 982631 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20195 + 32768 * k)) - 1 = 679477248 * k + 418782401 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 418782401) = 1019215872 * k + 628173602 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 628173602) = 509607936 * k + 314086801 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 314086801) = 764411904 * k + 471130202 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 471130202) = 382205952 * k + 235565101 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 235565101) = 573308928 * k + 353347652 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 353347652) = 286654464 * k + 176673826 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 176673826) = 143327232 * k + 88336913 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 88336913) = 214990848 * k + 132505370 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 132505370) = 107495424 * k + 66252685 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 66252685) = 161243136 * k + 99379028 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 99379028) = 80621568 * k + 49689514 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 49689514) = 40310784 * k + 24844757 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 24844757) = 60466176 * k + 37267136 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 37267136) = 30233088 * k + 18633568 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 18633568) = 15116544 * k + 9316784 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9316784) = 7558272 * k + 4658392 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4658392) = 3779136 * k + 2329196 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2329196) = 1889568 * k + 1164598 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1164598) = 944784 * k + 582299 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 582299) = 1417176 * k + 873449 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 873449) = 2125764 * k + 1310174 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1310174) = 1062882 * k + 655087 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 655087) = 1594323 * k + 982631 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20329 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20329 + 32768 * k)) = 531441 * k + 329717 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20329 + 32768 * k)) - 1) = 531441 * k + 329717 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20329 + 32768 * k) = 75497472 * k + 46840114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 46840114) = 37748736 * k + 23420057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 23420057) = 56623104 * k + 35130086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 35130086) = 28311552 * k + 17565043 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17565043) = 42467328 * k + 26347565 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 26347565) = 63700992 * k + 39521348 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 39521348) = 31850496 * k + 19760674 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19760674) = 15925248 * k + 9880337 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9880337) = 23887872 * k + 14820506 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14820506) = 11943936 * k + 7410253 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7410253) = 17915904 * k + 11115380 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11115380) = 8957952 * k + 5557690 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5557690) = 4478976 * k + 2778845 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2778845) = 6718464 * k + 4168268 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4168268) = 3359232 * k + 2084134 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2084134) = 1679616 * k + 1042067 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1042067) = 2519424 * k + 1563101 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1563101) = 3779136 * k + 2344652 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2344652) = 1889568 * k + 1172326 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1172326) = 944784 * k + 586163 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 586163) = 1417176 * k + 879245 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 879245) = 2125764 * k + 1318868 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1318868) = 1062882 * k + 659434 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 659434) = 531441 * k + 329717 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20329 + 32768 * k)) - 1 = 679477248 * k + 421561025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 421561025) = 1019215872 * k + 632341538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 632341538) = 509607936 * k + 316170769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 316170769) = 764411904 * k + 474256154 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 474256154) = 382205952 * k + 237128077 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 237128077) = 573308928 * k + 355692116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 355692116) = 286654464 * k + 177846058 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 177846058) = 143327232 * k + 88923029 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 88923029) = 214990848 * k + 133384544 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 133384544) = 107495424 * k + 66692272 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 66692272) = 53747712 * k + 33346136 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 33346136) = 26873856 * k + 16673068 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 16673068) = 13436928 * k + 8336534 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 8336534) = 6718464 * k + 4168267 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4168267) = 10077696 * k + 6252401 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6252401) = 15116544 * k + 9378602 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9378602) = 7558272 * k + 4689301 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4689301) = 11337408 * k + 7033952 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7033952) = 5668704 * k + 3516976 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3516976) = 2834352 * k + 1758488 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1758488) = 1417176 * k + 879244 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 879244) = 708588 * k + 439622 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 439622) = 354294 * k + 219811 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 219811) = 531441 * k + 329717 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20513 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20513 + 32768 * k)) = 14348907 * k + 8982920 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20513 + 32768 * k)) - 1) = 14348907 * k + 8982920 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20513 + 32768 * k) = 75497472 * k + 47264050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 47264050) = 37748736 * k + 23632025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 23632025) = 56623104 * k + 35448038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 35448038) = 28311552 * k + 17724019 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17724019) = 42467328 * k + 26586029 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 26586029) = 63700992 * k + 39879044 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 39879044) = 31850496 * k + 19939522 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 19939522) = 15925248 * k + 9969761 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9969761) = 23887872 * k + 14954642 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 14954642) = 11943936 * k + 7477321 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7477321) = 17915904 * k + 11215982 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11215982) = 8957952 * k + 5607991 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5607991) = 13436928 * k + 8411987 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 8411987) = 20155392 * k + 12617981 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 12617981) = 30233088 * k + 18926972 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 18926972) = 15116544 * k + 9463486 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9463486) = 7558272 * k + 4731743 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4731743) = 11337408 * k + 7097615 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7097615) = 17006112 * k + 10646423 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 10646423) = 25509168 * k + 15969635 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 15969635) = 38263752 * k + 23954453 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 23954453) = 57395628 * k + 35931680 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 35931680) = 28697814 * k + 17965840 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 17965840) = 14348907 * k + 8982920 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20513 + 32768 * k)) - 1 = 679477248 * k + 425376449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 425376449) = 1019215872 * k + 638064674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 638064674) = 509607936 * k + 319032337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 319032337) = 764411904 * k + 478548506 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 478548506) = 382205952 * k + 239274253 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 239274253) = 573308928 * k + 358911380 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 358911380) = 286654464 * k + 179455690 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 179455690) = 143327232 * k + 89727845 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 89727845) = 214990848 * k + 134591768 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 134591768) = 107495424 * k + 67295884 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 67295884) = 53747712 * k + 33647942 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 33647942) = 26873856 * k + 16823971 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 16823971) = 40310784 * k + 25235957 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 25235957) = 60466176 * k + 37853936 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 37853936) = 30233088 * k + 18926968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 18926968) = 15116544 * k + 9463484 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9463484) = 7558272 * k + 4731742 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4731742) = 3779136 * k + 2365871 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2365871) = 5668704 * k + 3548807 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3548807) = 8503056 * k + 5323211 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5323211) = 12754584 * k + 7984817 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 7984817) = 19131876 * k + 11977226 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 11977226) = 9565938 * k + 5988613 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5988613) = 14348907 * k + 8982920 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20599 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20599 + 32768 * k)) = 1594323 * k + 1002287 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20599 + 32768 * k)) - 1) = 1594323 * k + 1002287 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20599 + 32768 * k) = 75497472 * k + 47462194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 47462194) = 37748736 * k + 23731097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 23731097) = 56623104 * k + 35596646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 35596646) = 28311552 * k + 17798323 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17798323) = 42467328 * k + 26697485 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 26697485) = 63700992 * k + 40046228 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 40046228) = 31850496 * k + 20023114 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 20023114) = 15925248 * k + 10011557 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10011557) = 23887872 * k + 15017336 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15017336) = 11943936 * k + 7508668 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7508668) = 5971968 * k + 3754334 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3754334) = 2985984 * k + 1877167 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2985984 * k + 1877167) = 4478976 * k + 2815751 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2815751) = 6718464 * k + 4223627 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4223627) = 10077696 * k + 6335441 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6335441) = 15116544 * k + 9503162 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9503162) = 7558272 * k + 4751581 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4751581) = 11337408 * k + 7127372 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7127372) = 5668704 * k + 3563686 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3563686) = 2834352 * k + 1781843 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1781843) = 4251528 * k + 2672765 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2672765) = 6377292 * k + 4009148 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4009148) = 3188646 * k + 2004574 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2004574) = 1594323 * k + 1002287 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20599 + 32768 * k)) - 1 = 679477248 * k + 427159745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 427159745) = 1019215872 * k + 640739618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 640739618) = 509607936 * k + 320369809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 320369809) = 764411904 * k + 480554714 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 480554714) = 382205952 * k + 240277357 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 240277357) = 573308928 * k + 360416036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 360416036) = 286654464 * k + 180208018 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 180208018) = 143327232 * k + 90104009 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 90104009) = 214990848 * k + 135156014 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 135156014) = 107495424 * k + 67578007 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 67578007) = 161243136 * k + 101367011 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 101367011) = 241864704 * k + 152050517 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 152050517) = 362797056 * k + 228075776 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 228075776) = 181398528 * k + 114037888 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 114037888) = 90699264 * k + 57018944 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 57018944) = 45349632 * k + 28509472 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 28509472) = 22674816 * k + 14254736 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 14254736) = 11337408 * k + 7127368 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7127368) = 5668704 * k + 3563684 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3563684) = 2834352 * k + 1781842 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1781842) = 1417176 * k + 890921 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 890921) = 2125764 * k + 1336382 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1336382) = 1062882 * k + 668191 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 668191) = 1594323 * k + 1002287 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20723 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20723 + 32768 * k)) = 531441 * k + 336107 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20723 + 32768 * k)) - 1) = 531441 * k + 336107 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20723 + 32768 * k) = 75497472 * k + 47747890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 47747890) = 37748736 * k + 23873945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 23873945) = 56623104 * k + 35810918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 35810918) = 28311552 * k + 17905459 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 17905459) = 42467328 * k + 26858189 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 26858189) = 63700992 * k + 40287284 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 40287284) = 31850496 * k + 20143642 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 20143642) = 15925248 * k + 10071821 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10071821) = 23887872 * k + 15107732 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15107732) = 11943936 * k + 7553866 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7553866) = 5971968 * k + 3776933 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3776933) = 8957952 * k + 5665400 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5665400) = 4478976 * k + 2832700 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2832700) = 2239488 * k + 1416350 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1416350) = 1119744 * k + 708175 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 708175) = 1679616 * k + 1062263 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1062263) = 2519424 * k + 1593395 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1593395) = 3779136 * k + 2390093 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2390093) = 5668704 * k + 3585140 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3585140) = 2834352 * k + 1792570 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1792570) = 1417176 * k + 896285 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 896285) = 2125764 * k + 1344428 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1344428) = 1062882 * k + 672214 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 672214) = 531441 * k + 336107 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20723 + 32768 * k)) - 1 = 679477248 * k + 429731009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 429731009) = 1019215872 * k + 644596514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 644596514) = 509607936 * k + 322298257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 322298257) = 764411904 * k + 483447386 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 483447386) = 382205952 * k + 241723693 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 241723693) = 573308928 * k + 362585540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 362585540) = 286654464 * k + 181292770 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 181292770) = 143327232 * k + 90646385 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 90646385) = 214990848 * k + 135969578 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 135969578) = 107495424 * k + 67984789 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 67984789) = 161243136 * k + 101977184 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 101977184) = 80621568 * k + 50988592 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 50988592) = 40310784 * k + 25494296 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 25494296) = 20155392 * k + 12747148 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 12747148) = 10077696 * k + 6373574 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6373574) = 5038848 * k + 3186787 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3186787) = 7558272 * k + 4780181 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4780181) = 11337408 * k + 7170272 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7170272) = 5668704 * k + 3585136 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3585136) = 2834352 * k + 1792568 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1792568) = 1417176 * k + 896284 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 896284) = 708588 * k + 448142 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 448142) = 354294 * k + 224071 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 224071) = 531441 * k + 336107 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_20886 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (20886 + 32768 * k)) = 14348907 * k + 9146252 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (20886 + 32768 * k)) - 1) = 14348907 * k + 9146252 := by
  constructor
  · have arg_eq : 2098 + 2304 * (20886 + 32768 * k) = 75497472 * k + 48123442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 48123442) = 37748736 * k + 24061721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 24061721) = 56623104 * k + 36092582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 36092582) = 28311552 * k + 18046291 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18046291) = 42467328 * k + 27069437 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 27069437) = 63700992 * k + 40604156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 40604156) = 31850496 * k + 20302078 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 20302078) = 15925248 * k + 10151039 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10151039) = 23887872 * k + 15226559 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15226559) = 35831808 * k + 22839839 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 22839839) = 53747712 * k + 34259759 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 34259759) = 80621568 * k + 51389639 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 51389639) = 120932352 * k + 77084459 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 77084459) = 181398528 * k + 115626689 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 115626689) = 272097792 * k + 173440034 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 173440034) = 136048896 * k + 86720017 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 86720017) = 204073344 * k + 130080026 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (204073344 * k + 130080026) = 102036672 * k + 65040013 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 65040013) = 153055008 * k + 97560020 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (153055008 * k + 97560020) = 76527504 * k + 48780010 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 48780010) = 38263752 * k + 24390005 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 24390005) = 57395628 * k + 36585008 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 36585008) = 28697814 * k + 18292504 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 18292504) = 14348907 * k + 9146252 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (20886 + 32768 * k)) - 1 = 679477248 * k + 433110977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 433110977) = 1019215872 * k + 649666466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 649666466) = 509607936 * k + 324833233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 324833233) = 764411904 * k + 487249850 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 487249850) = 382205952 * k + 243624925 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 243624925) = 573308928 * k + 365437388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 365437388) = 286654464 * k + 182718694 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 182718694) = 143327232 * k + 91359347 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 91359347) = 214990848 * k + 137039021 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 137039021) = 322486272 * k + 205558532 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 205558532) = 161243136 * k + 102779266 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 102779266) = 80621568 * k + 51389633 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 51389633) = 120932352 * k + 77084450 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 77084450) = 60466176 * k + 38542225 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 38542225) = 90699264 * k + 57813338 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 57813338) = 45349632 * k + 28906669 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 28906669) = 68024448 * k + 43360004 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 43360004) = 34012224 * k + 21680002 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 21680002) = 17006112 * k + 10840001 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 10840001) = 25509168 * k + 16260002 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 16260002) = 12754584 * k + 8130001 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8130001) = 19131876 * k + 12195002 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 12195002) = 9565938 * k + 6097501 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6097501) = 14348907 * k + 9146252 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_21213 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (21213 + 32768 * k)) = 531441 * k + 344054 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (21213 + 32768 * k)) - 1) = 531441 * k + 344054 := by
  constructor
  · have arg_eq : 2098 + 2304 * (21213 + 32768 * k) = 75497472 * k + 48876850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 48876850) = 37748736 * k + 24438425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 24438425) = 56623104 * k + 36657638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 36657638) = 28311552 * k + 18328819 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18328819) = 42467328 * k + 27493229 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 27493229) = 63700992 * k + 41239844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 41239844) = 31850496 * k + 20619922 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 20619922) = 15925248 * k + 10309961 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10309961) = 23887872 * k + 15464942 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15464942) = 11943936 * k + 7732471 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7732471) = 17915904 * k + 11598707 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11598707) = 26873856 * k + 17398061 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 17398061) = 40310784 * k + 26097092 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26097092) = 20155392 * k + 13048546 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13048546) = 10077696 * k + 6524273 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6524273) = 15116544 * k + 9786410 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 9786410) = 7558272 * k + 4893205 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4893205) = 11337408 * k + 7339808 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7339808) = 5668704 * k + 3669904 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3669904) = 2834352 * k + 1834952 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1834952) = 1417176 * k + 917476 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 917476) = 708588 * k + 458738 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 458738) = 354294 * k + 229369 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 229369) = 531441 * k + 344054 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (21213 + 32768 * k)) - 1 = 679477248 * k + 439891649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 439891649) = 1019215872 * k + 659837474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 659837474) = 509607936 * k + 329918737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 329918737) = 764411904 * k + 494878106 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 494878106) = 382205952 * k + 247439053 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 247439053) = 573308928 * k + 371158580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 371158580) = 286654464 * k + 185579290 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 185579290) = 143327232 * k + 92789645 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 92789645) = 214990848 * k + 139184468 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 139184468) = 107495424 * k + 69592234 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 69592234) = 53747712 * k + 34796117 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 34796117) = 80621568 * k + 52194176 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 52194176) = 40310784 * k + 26097088 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26097088) = 20155392 * k + 13048544 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13048544) = 10077696 * k + 6524272 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6524272) = 5038848 * k + 3262136 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3262136) = 2519424 * k + 1631068 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1631068) = 1259712 * k + 815534 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 815534) = 629856 * k + 407767 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 407767) = 944784 * k + 611651 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 611651) = 1417176 * k + 917477 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 917477) = 2125764 * k + 1376216 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1376216) = 1062882 * k + 688108 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 688108) = 531441 * k + 344054 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_21491 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (21491 + 32768 * k)) = 531441 * k + 348563 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (21491 + 32768 * k)) - 1) = 531441 * k + 348563 := by
  constructor
  · have arg_eq : 2098 + 2304 * (21491 + 32768 * k) = 75497472 * k + 49517362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 49517362) = 37748736 * k + 24758681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 24758681) = 56623104 * k + 37138022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 37138022) = 28311552 * k + 18569011 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18569011) = 42467328 * k + 27853517 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 27853517) = 63700992 * k + 41780276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 41780276) = 31850496 * k + 20890138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 20890138) = 15925248 * k + 10445069 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10445069) = 23887872 * k + 15667604 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15667604) = 11943936 * k + 7833802 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7833802) = 5971968 * k + 3916901 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3916901) = 8957952 * k + 5875352 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5875352) = 4478976 * k + 2937676 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2937676) = 2239488 * k + 1468838 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1468838) = 1119744 * k + 734419 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 734419) = 1679616 * k + 1101629 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1101629) = 2519424 * k + 1652444 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1652444) = 1259712 * k + 826222 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 826222) = 629856 * k + 413111 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 413111) = 944784 * k + 619667 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 619667) = 1417176 * k + 929501 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 929501) = 2125764 * k + 1394252 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1394252) = 1062882 * k + 697126 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 697126) = 531441 * k + 348563 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (21491 + 32768 * k)) - 1 = 679477248 * k + 445656257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 445656257) = 1019215872 * k + 668484386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 668484386) = 509607936 * k + 334242193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 334242193) = 764411904 * k + 501363290 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 501363290) = 382205952 * k + 250681645 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 250681645) = 573308928 * k + 376022468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 376022468) = 286654464 * k + 188011234 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 188011234) = 143327232 * k + 94005617 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 94005617) = 214990848 * k + 141008426 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 141008426) = 107495424 * k + 70504213 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 70504213) = 161243136 * k + 105756320 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 105756320) = 80621568 * k + 52878160 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 52878160) = 40310784 * k + 26439080 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26439080) = 20155392 * k + 13219540 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13219540) = 10077696 * k + 6609770 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6609770) = 5038848 * k + 3304885 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3304885) = 7558272 * k + 4957328 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4957328) = 3779136 * k + 2478664 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2478664) = 1889568 * k + 1239332 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1239332) = 944784 * k + 619666 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 619666) = 472392 * k + 309833 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 309833) = 708588 * k + 464750 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 464750) = 354294 * k + 232375 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 232375) = 531441 * k + 348563 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard16
