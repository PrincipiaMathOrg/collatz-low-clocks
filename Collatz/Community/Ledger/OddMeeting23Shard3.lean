import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard3 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard3

open CollatzConjecture.QBDirectMeeting

theorem meet21_2142 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (2142 + 8192 * k)) = 1594323 * k + 417053 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (2142 + 8192 * k)) - 1) = 1594323 * k + 417053 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2142 + 8192 * k) = 18874368 * k + 4937266 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4937266) = 9437184 * k + 2468633 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2468633) = 14155776 * k + 3702950 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3702950) = 7077888 * k + 1851475 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1851475) = 10616832 * k + 2777213 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2777213) = 15925248 * k + 4165820 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4165820) = 7962624 * k + 2082910 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2082910) = 3981312 * k + 1041455 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1041455) = 5971968 * k + 1562183 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1562183) = 8957952 * k + 2343275 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2343275) = 13436928 * k + 3514913 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3514913) = 20155392 * k + 5272370 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5272370) = 10077696 * k + 2636185 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2636185) = 15116544 * k + 3954278 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3954278) = 7558272 * k + 1977139 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1977139) = 11337408 * k + 2965709 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2965709) = 17006112 * k + 4448564 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 4448564) = 8503056 * k + 2224282 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2224282) = 4251528 * k + 1112141 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1112141) = 6377292 * k + 1668212 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1668212) = 3188646 * k + 834106 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 834106) = 1594323 * k + 417053 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (2142 + 8192 * k)) - 1 = 169869312 * k + 44435393 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 44435393) = 254803968 * k + 66653090 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 66653090) = 127401984 * k + 33326545 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 33326545) = 191102976 * k + 49989818 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 49989818) = 95551488 * k + 24994909 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 24994909) = 143327232 * k + 37492364 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 37492364) = 71663616 * k + 18746182 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 18746182) = 35831808 * k + 9373091 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9373091) = 53747712 * k + 14059637 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 14059637) = 80621568 * k + 21089456 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 21089456) = 40310784 * k + 10544728 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 10544728) = 20155392 * k + 5272364 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5272364) = 10077696 * k + 2636182 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2636182) = 5038848 * k + 1318091 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1318091) = 7558272 * k + 1977137 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1977137) = 11337408 * k + 2965706 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2965706) = 5668704 * k + 1482853 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1482853) = 8503056 * k + 2224280 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2224280) = 4251528 * k + 1112140 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1112140) = 2125764 * k + 556070 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 556070) = 1062882 * k + 278035 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 278035) = 1594323 * k + 417053 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2189 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (2189 + 8192 * k)) = 531441 * k + 142067 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (2189 + 8192 * k)) - 1) = 531441 * k + 142067 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2189 + 8192 * k) = 18874368 * k + 5045554 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5045554) = 9437184 * k + 2522777 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2522777) = 14155776 * k + 3784166 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3784166) = 7077888 * k + 1892083 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1892083) = 10616832 * k + 2838125 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2838125) = 15925248 * k + 4257188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4257188) = 7962624 * k + 2128594 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2128594) = 3981312 * k + 1064297 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1064297) = 5971968 * k + 1596446 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1596446) = 2985984 * k + 798223 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 798223) = 4478976 * k + 1197335 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1197335) = 6718464 * k + 1796003 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1796003) = 10077696 * k + 2694005 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2694005) = 15116544 * k + 4041008 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4041008) = 7558272 * k + 2020504 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2020504) = 3779136 * k + 1010252 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1010252) = 1889568 * k + 505126 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 505126) = 944784 * k + 252563 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 252563) = 1417176 * k + 378845 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 378845) = 2125764 * k + 568268 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 568268) = 1062882 * k + 284134 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 284134) = 531441 * k + 142067 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (2189 + 8192 * k)) - 1 = 169869312 * k + 45409985 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 45409985) = 254803968 * k + 68114978 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 68114978) = 127401984 * k + 34057489 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 34057489) = 191102976 * k + 51086234 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 51086234) = 95551488 * k + 25543117 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25543117) = 143327232 * k + 38314676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 38314676) = 71663616 * k + 19157338 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 19157338) = 35831808 * k + 9578669 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9578669) = 53747712 * k + 14368004 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 14368004) = 26873856 * k + 7184002 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7184002) = 13436928 * k + 3592001 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3592001) = 20155392 * k + 5388002 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5388002) = 10077696 * k + 2694001 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2694001) = 15116544 * k + 4041002 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4041002) = 7558272 * k + 2020501 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2020501) = 11337408 * k + 3030752 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3030752) = 5668704 * k + 1515376 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1515376) = 2834352 * k + 757688 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 757688) = 1417176 * k + 378844 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 378844) = 708588 * k + 189422 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 189422) = 354294 * k + 94711 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 94711) = 531441 * k + 142067 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2206 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (2206 + 8192 * k)) = 1594323 * k + 429509 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (2206 + 8192 * k)) - 1) = 1594323 * k + 429509 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2206 + 8192 * k) = 18874368 * k + 5084722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5084722) = 9437184 * k + 2542361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2542361) = 14155776 * k + 3813542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3813542) = 7077888 * k + 1906771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1906771) = 10616832 * k + 2860157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2860157) = 15925248 * k + 4290236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4290236) = 7962624 * k + 2145118 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2145118) = 3981312 * k + 1072559 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1072559) = 5971968 * k + 1608839 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1608839) = 8957952 * k + 2413259 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2413259) = 13436928 * k + 3619889 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3619889) = 20155392 * k + 5429834 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5429834) = 10077696 * k + 2714917 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2714917) = 15116544 * k + 4072376 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4072376) = 7558272 * k + 2036188 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2036188) = 3779136 * k + 1018094 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1018094) = 1889568 * k + 509047 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 509047) = 2834352 * k + 763571 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 763571) = 4251528 * k + 1145357 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1145357) = 6377292 * k + 1718036 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1718036) = 3188646 * k + 859018 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 859018) = 1594323 * k + 429509 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (2206 + 8192 * k)) - 1 = 169869312 * k + 45762497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 45762497) = 254803968 * k + 68643746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 68643746) = 127401984 * k + 34321873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 34321873) = 191102976 * k + 51482810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 51482810) = 95551488 * k + 25741405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25741405) = 143327232 * k + 38612108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 38612108) = 71663616 * k + 19306054 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 19306054) = 35831808 * k + 9653027 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9653027) = 53747712 * k + 14479541 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 14479541) = 80621568 * k + 21719312 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 21719312) = 40310784 * k + 10859656 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 10859656) = 20155392 * k + 5429828 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5429828) = 10077696 * k + 2714914 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2714914) = 5038848 * k + 1357457 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1357457) = 7558272 * k + 2036186 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2036186) = 3779136 * k + 1018093 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1018093) = 5668704 * k + 1527140 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1527140) = 2834352 * k + 763570 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 763570) = 1417176 * k + 381785 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 381785) = 2125764 * k + 572678 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 572678) = 1062882 * k + 286339 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 286339) = 1594323 * k + 429509 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2225 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (2225 + 8192 * k)) = 1594323 * k + 433208 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (2225 + 8192 * k)) - 1) = 1594323 * k + 433208 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2225 + 8192 * k) = 18874368 * k + 5128498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5128498) = 9437184 * k + 2564249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2564249) = 14155776 * k + 3846374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3846374) = 7077888 * k + 1923187 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1923187) = 10616832 * k + 2884781 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2884781) = 15925248 * k + 4327172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4327172) = 7962624 * k + 2163586 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2163586) = 3981312 * k + 1081793 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1081793) = 5971968 * k + 1622690 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1622690) = 2985984 * k + 811345 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 811345) = 4478976 * k + 1217018 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1217018) = 2239488 * k + 608509 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 608509) = 3359232 * k + 912764 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 912764) = 1679616 * k + 456382 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 456382) = 839808 * k + 228191 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 228191) = 1259712 * k + 342287 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 342287) = 1889568 * k + 513431 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 513431) = 2834352 * k + 770147 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 770147) = 4251528 * k + 1155221 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1155221) = 6377292 * k + 1732832 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1732832) = 3188646 * k + 866416 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 866416) = 1594323 * k + 433208 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (2225 + 8192 * k)) - 1 = 169869312 * k + 46156481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 46156481) = 254803968 * k + 69234722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 69234722) = 127401984 * k + 34617361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 34617361) = 191102976 * k + 51926042 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 51926042) = 95551488 * k + 25963021 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25963021) = 143327232 * k + 38944532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 38944532) = 71663616 * k + 19472266 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 19472266) = 35831808 * k + 9736133 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9736133) = 53747712 * k + 14604200 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 14604200) = 26873856 * k + 7302100 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7302100) = 13436928 * k + 3651050 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3651050) = 6718464 * k + 1825525 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1825525) = 10077696 * k + 2738288 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2738288) = 5038848 * k + 1369144 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1369144) = 2519424 * k + 684572 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 684572) = 1259712 * k + 342286 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 342286) = 629856 * k + 171143 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 171143) = 944784 * k + 256715 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 256715) = 1417176 * k + 385073 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 385073) = 2125764 * k + 577610 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 577610) = 1062882 * k + 288805 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 288805) = 1594323 * k + 433208 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3025 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3025 + 8192 * k)) = 531441 * k + 196301 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3025 + 8192 * k)) - 1) = 531441 * k + 196301 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3025 + 8192 * k) = 18874368 * k + 6971698 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6971698) = 9437184 * k + 3485849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3485849) = 14155776 * k + 5228774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5228774) = 7077888 * k + 2614387 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2614387) = 10616832 * k + 3921581 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3921581) = 15925248 * k + 5882372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5882372) = 7962624 * k + 2941186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2941186) = 3981312 * k + 1470593 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1470593) = 5971968 * k + 2205890 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2205890) = 2985984 * k + 1102945 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1102945) = 4478976 * k + 1654418 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1654418) = 2239488 * k + 827209 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 827209) = 3359232 * k + 1240814 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1240814) = 1679616 * k + 620407 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 620407) = 2519424 * k + 930611 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 930611) = 3779136 * k + 1395917 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1395917) = 5668704 * k + 2093876 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2093876) = 2834352 * k + 1046938 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1046938) = 1417176 * k + 523469 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 523469) = 2125764 * k + 785204 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 785204) = 1062882 * k + 392602 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 392602) = 531441 * k + 196301 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3025 + 8192 * k)) - 1 = 169869312 * k + 62745281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 62745281) = 254803968 * k + 94117922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 94117922) = 127401984 * k + 47058961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 47058961) = 191102976 * k + 70588442 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 70588442) = 95551488 * k + 35294221 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 35294221) = 143327232 * k + 52941332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 52941332) = 71663616 * k + 26470666 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 26470666) = 35831808 * k + 13235333 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 13235333) = 53747712 * k + 19853000 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 19853000) = 26873856 * k + 9926500 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9926500) = 13436928 * k + 4963250 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4963250) = 6718464 * k + 2481625 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2481625) = 10077696 * k + 3722438 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3722438) = 5038848 * k + 1861219 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1861219) = 7558272 * k + 2791829 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2791829) = 11337408 * k + 4187744 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4187744) = 5668704 * k + 2093872 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2093872) = 2834352 * k + 1046936 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1046936) = 1417176 * k + 523468 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 523468) = 708588 * k + 261734 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 261734) = 354294 * k + 130867 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 130867) = 531441 * k + 196301 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3161 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3161 + 8192 * k)) = 177147 * k + 68375 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3161 + 8192 * k)) - 1) = 177147 * k + 68375 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3161 + 8192 * k) = 18874368 * k + 7285042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7285042) = 9437184 * k + 3642521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3642521) = 14155776 * k + 5463782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5463782) = 7077888 * k + 2731891 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2731891) = 10616832 * k + 4097837 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4097837) = 15925248 * k + 6146756 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6146756) = 7962624 * k + 3073378 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3073378) = 3981312 * k + 1536689 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1536689) = 5971968 * k + 2305034 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2305034) = 2985984 * k + 1152517 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1152517) = 4478976 * k + 1728776 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1728776) = 2239488 * k + 864388 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 864388) = 1119744 * k + 432194 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 432194) = 559872 * k + 216097 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (559872 * k + 216097) = 839808 * k + 324146 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 324146) = 419904 * k + 162073 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 162073) = 629856 * k + 243110 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 243110) = 314928 * k + 121555 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 121555) = 472392 * k + 182333 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 182333) = 708588 * k + 273500 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 273500) = 354294 * k + 136750 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 136750) = 177147 * k + 68375 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3161 + 8192 * k)) - 1 = 169869312 * k + 65565377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 65565377) = 254803968 * k + 98348066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 98348066) = 127401984 * k + 49174033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 49174033) = 191102976 * k + 73761050 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 73761050) = 95551488 * k + 36880525 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 36880525) = 143327232 * k + 55320788 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 55320788) = 71663616 * k + 27660394 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 27660394) = 35831808 * k + 13830197 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 13830197) = 53747712 * k + 20745296 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 20745296) = 26873856 * k + 10372648 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 10372648) = 13436928 * k + 5186324 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5186324) = 6718464 * k + 2593162 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2593162) = 3359232 * k + 1296581 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1296581) = 5038848 * k + 1944872 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1944872) = 2519424 * k + 972436 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 972436) = 1259712 * k + 486218 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 486218) = 629856 * k + 243109 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 243109) = 944784 * k + 364664 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 364664) = 472392 * k + 182332 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 182332) = 236196 * k + 91166 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 91166) = 118098 * k + 45583 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 45583) = 177147 * k + 68375 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3217 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3217 + 8192 * k)) = 531441 * k + 208757 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3217 + 8192 * k)) - 1) = 531441 * k + 208757 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3217 + 8192 * k) = 18874368 * k + 7414066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7414066) = 9437184 * k + 3707033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3707033) = 14155776 * k + 5560550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5560550) = 7077888 * k + 2780275 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2780275) = 10616832 * k + 4170413 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4170413) = 15925248 * k + 6255620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6255620) = 7962624 * k + 3127810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3127810) = 3981312 * k + 1563905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1563905) = 5971968 * k + 2345858 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2345858) = 2985984 * k + 1172929 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1172929) = 4478976 * k + 1759394 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1759394) = 2239488 * k + 879697 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 879697) = 3359232 * k + 1319546 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1319546) = 1679616 * k + 659773 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 659773) = 2519424 * k + 989660 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 989660) = 1259712 * k + 494830 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 494830) = 629856 * k + 247415 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 247415) = 944784 * k + 371123 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 371123) = 1417176 * k + 556685 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 556685) = 2125764 * k + 835028 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 835028) = 1062882 * k + 417514 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 417514) = 531441 * k + 208757 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3217 + 8192 * k)) - 1 = 169869312 * k + 66726593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 66726593) = 254803968 * k + 100089890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 100089890) = 127401984 * k + 50044945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 50044945) = 191102976 * k + 75067418 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 75067418) = 95551488 * k + 37533709 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 37533709) = 143327232 * k + 56300564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 56300564) = 71663616 * k + 28150282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 28150282) = 35831808 * k + 14075141 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 14075141) = 53747712 * k + 21112712 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 21112712) = 26873856 * k + 10556356 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 10556356) = 13436928 * k + 5278178 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5278178) = 6718464 * k + 2639089 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2639089) = 10077696 * k + 3958634 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3958634) = 5038848 * k + 1979317 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1979317) = 7558272 * k + 2968976 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2968976) = 3779136 * k + 1484488 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1484488) = 1889568 * k + 742244 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 742244) = 944784 * k + 371122 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 371122) = 472392 * k + 185561 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 185561) = 708588 * k + 278342 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 278342) = 354294 * k + 139171 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 139171) = 531441 * k + 208757 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3246 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3246 + 8192 * k)) = 531441 * k + 210638 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3246 + 8192 * k)) - 1) = 531441 * k + 210638 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3246 + 8192 * k) = 18874368 * k + 7480882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7480882) = 9437184 * k + 3740441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3740441) = 14155776 * k + 5610662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5610662) = 7077888 * k + 2805331 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2805331) = 10616832 * k + 4207997 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4207997) = 15925248 * k + 6311996 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6311996) = 7962624 * k + 3155998 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3155998) = 3981312 * k + 1577999 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1577999) = 5971968 * k + 2366999 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2366999) = 8957952 * k + 3550499 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 3550499) = 13436928 * k + 5325749 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5325749) = 20155392 * k + 7988624 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7988624) = 10077696 * k + 3994312 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3994312) = 5038848 * k + 1997156 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1997156) = 2519424 * k + 998578 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 998578) = 1259712 * k + 499289 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 499289) = 1889568 * k + 748934 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 748934) = 944784 * k + 374467 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 374467) = 1417176 * k + 561701 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 561701) = 2125764 * k + 842552 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 842552) = 1062882 * k + 421276 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 421276) = 531441 * k + 210638 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3246 + 8192 * k)) - 1 = 169869312 * k + 67327937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 67327937) = 254803968 * k + 100991906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 100991906) = 127401984 * k + 50495953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 50495953) = 191102976 * k + 75743930 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 75743930) = 95551488 * k + 37871965 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 37871965) = 143327232 * k + 56807948 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 56807948) = 71663616 * k + 28403974 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 28403974) = 35831808 * k + 14201987 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 14201987) = 53747712 * k + 21302981 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 21302981) = 80621568 * k + 31954472 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 31954472) = 40310784 * k + 15977236 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 15977236) = 20155392 * k + 7988618 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7988618) = 10077696 * k + 3994309 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3994309) = 15116544 * k + 5991464 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5991464) = 7558272 * k + 2995732 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2995732) = 3779136 * k + 1497866 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1497866) = 1889568 * k + 748933 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 748933) = 2834352 * k + 1123400 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1123400) = 1417176 * k + 561700 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 561700) = 708588 * k + 280850 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 280850) = 354294 * k + 140425 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 140425) = 531441 * k + 210638 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3309 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3309 + 8192 * k)) = 1594323 * k + 644174 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3309 + 8192 * k)) - 1) = 1594323 * k + 644174 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3309 + 8192 * k) = 18874368 * k + 7626034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7626034) = 9437184 * k + 3813017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3813017) = 14155776 * k + 5719526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5719526) = 7077888 * k + 2859763 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2859763) = 10616832 * k + 4289645 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4289645) = 15925248 * k + 6434468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6434468) = 7962624 * k + 3217234 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3217234) = 3981312 * k + 1608617 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1608617) = 5971968 * k + 2412926 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2412926) = 2985984 * k + 1206463 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1206463) = 4478976 * k + 1809695 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1809695) = 6718464 * k + 2714543 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2714543) = 10077696 * k + 4071815 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4071815) = 15116544 * k + 6107723 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6107723) = 22674816 * k + 9161585 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 9161585) = 34012224 * k + 13742378 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 13742378) = 17006112 * k + 6871189 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6871189) = 25509168 * k + 10306784 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 10306784) = 12754584 * k + 5153392 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5153392) = 6377292 * k + 2576696 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2576696) = 3188646 * k + 1288348 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1288348) = 1594323 * k + 644174 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3309 + 8192 * k)) - 1 = 169869312 * k + 68634305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 68634305) = 254803968 * k + 102951458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 102951458) = 127401984 * k + 51475729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 51475729) = 191102976 * k + 77213594 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 77213594) = 95551488 * k + 38606797 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 38606797) = 143327232 * k + 57910196 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 57910196) = 71663616 * k + 28955098 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 28955098) = 35831808 * k + 14477549 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 14477549) = 53747712 * k + 21716324 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 21716324) = 26873856 * k + 10858162 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 10858162) = 13436928 * k + 5429081 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5429081) = 20155392 * k + 8143622 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 8143622) = 10077696 * k + 4071811 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4071811) = 15116544 * k + 6107717 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6107717) = 22674816 * k + 9161576 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 9161576) = 11337408 * k + 4580788 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4580788) = 5668704 * k + 2290394 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2290394) = 2834352 * k + 1145197 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1145197) = 4251528 * k + 1717796 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1717796) = 2125764 * k + 858898 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 858898) = 1062882 * k + 429449 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 429449) = 1594323 * k + 644174 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3766 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3766 + 8192 * k)) = 1594323 * k + 733115 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3766 + 8192 * k)) - 1) = 1594323 * k + 733115 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3766 + 8192 * k) = 18874368 * k + 8678962 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8678962) = 9437184 * k + 4339481 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4339481) = 14155776 * k + 6509222 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6509222) = 7077888 * k + 3254611 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3254611) = 10616832 * k + 4881917 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4881917) = 15925248 * k + 7322876 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7322876) = 7962624 * k + 3661438 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3661438) = 3981312 * k + 1830719 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1830719) = 5971968 * k + 2746079 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2746079) = 8957952 * k + 4119119 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4119119) = 13436928 * k + 6178679 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6178679) = 20155392 * k + 9268019 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9268019) = 30233088 * k + 13902029 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13902029) = 45349632 * k + 20853044 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 20853044) = 22674816 * k + 10426522 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10426522) = 11337408 * k + 5213261 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5213261) = 17006112 * k + 7819892 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 7819892) = 8503056 * k + 3909946 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3909946) = 4251528 * k + 1954973 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1954973) = 6377292 * k + 2932460 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2932460) = 3188646 * k + 1466230 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1466230) = 1594323 * k + 733115 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3766 + 8192 * k)) - 1 = 169869312 * k + 78110657 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 78110657) = 254803968 * k + 117165986 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 117165986) = 127401984 * k + 58582993 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 58582993) = 191102976 * k + 87874490 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 87874490) = 95551488 * k + 43937245 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 43937245) = 143327232 * k + 65905868 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 65905868) = 71663616 * k + 32952934 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 32952934) = 35831808 * k + 16476467 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16476467) = 53747712 * k + 24714701 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 24714701) = 80621568 * k + 37072052 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 37072052) = 40310784 * k + 18536026 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18536026) = 20155392 * k + 9268013 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9268013) = 30233088 * k + 13902020 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13902020) = 15116544 * k + 6951010 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6951010) = 7558272 * k + 3475505 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3475505) = 11337408 * k + 5213258 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5213258) = 5668704 * k + 2606629 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2606629) = 8503056 * k + 3909944 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3909944) = 4251528 * k + 1954972 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1954972) = 2125764 * k + 977486 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 977486) = 1062882 * k + 488743 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 488743) = 1594323 * k + 733115 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3837 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (3837 + 8192 * k)) = 531441 * k + 248978 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (3837 + 8192 * k)) - 1) = 531441 * k + 248978 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3837 + 8192 * k) = 18874368 * k + 8842546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8842546) = 9437184 * k + 4421273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4421273) = 14155776 * k + 6631910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6631910) = 7077888 * k + 3315955 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3315955) = 10616832 * k + 4973933 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4973933) = 15925248 * k + 7460900 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7460900) = 7962624 * k + 3730450 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 3730450) = 3981312 * k + 1865225 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1865225) = 5971968 * k + 2797838 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2797838) = 2985984 * k + 1398919 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1398919) = 4478976 * k + 2098379 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2098379) = 6718464 * k + 3147569 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3147569) = 10077696 * k + 4721354 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4721354) = 5038848 * k + 2360677 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2360677) = 7558272 * k + 3541016 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3541016) = 3779136 * k + 1770508 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1770508) = 1889568 * k + 885254 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 885254) = 944784 * k + 442627 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 442627) = 1417176 * k + 663941 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 663941) = 2125764 * k + 995912 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 995912) = 1062882 * k + 497956 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 497956) = 531441 * k + 248978 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (3837 + 8192 * k)) - 1 = 169869312 * k + 79582913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 79582913) = 254803968 * k + 119374370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 119374370) = 127401984 * k + 59687185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 59687185) = 191102976 * k + 89530778 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 89530778) = 95551488 * k + 44765389 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 44765389) = 143327232 * k + 67148084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 67148084) = 71663616 * k + 33574042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 33574042) = 35831808 * k + 16787021 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16787021) = 53747712 * k + 25180532 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 25180532) = 26873856 * k + 12590266 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12590266) = 13436928 * k + 6295133 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6295133) = 20155392 * k + 9442700 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9442700) = 10077696 * k + 4721350 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4721350) = 5038848 * k + 2360675 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2360675) = 7558272 * k + 3541013 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3541013) = 11337408 * k + 5311520 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5311520) = 5668704 * k + 2655760 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2655760) = 2834352 * k + 1327880 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1327880) = 1417176 * k + 663940 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 663940) = 708588 * k + 331970 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 331970) = 354294 * k + 165985 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 165985) = 531441 * k + 248978 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4294 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (4294 + 8192 * k)) = 1594323 * k + 835874 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (4294 + 8192 * k)) - 1) = 1594323 * k + 835874 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4294 + 8192 * k) = 18874368 * k + 9895474 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9895474) = 9437184 * k + 4947737 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4947737) = 14155776 * k + 7421606 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7421606) = 7077888 * k + 3710803 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3710803) = 10616832 * k + 5566205 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5566205) = 15925248 * k + 8349308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8349308) = 7962624 * k + 4174654 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 4174654) = 3981312 * k + 2087327 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2087327) = 5971968 * k + 3130991 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3130991) = 8957952 * k + 4696487 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4696487) = 13436928 * k + 7044731 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7044731) = 20155392 * k + 10567097 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 10567097) = 30233088 * k + 15850646 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 15850646) = 15116544 * k + 7925323 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7925323) = 22674816 * k + 11887985 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11887985) = 34012224 * k + 17831978 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 17831978) = 17006112 * k + 8915989 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8915989) = 25509168 * k + 13373984 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 13373984) = 12754584 * k + 6686992 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 6686992) = 6377292 * k + 3343496 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3343496) = 3188646 * k + 1671748 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1671748) = 1594323 * k + 835874 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (4294 + 8192 * k)) - 1 = 169869312 * k + 89059265 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 89059265) = 254803968 * k + 133588898 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 133588898) = 127401984 * k + 66794449 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 66794449) = 191102976 * k + 100191674 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 100191674) = 95551488 * k + 50095837 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 50095837) = 143327232 * k + 75143756 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 75143756) = 71663616 * k + 37571878 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 37571878) = 35831808 * k + 18785939 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 18785939) = 53747712 * k + 28178909 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 28178909) = 80621568 * k + 42268364 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 42268364) = 40310784 * k + 21134182 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 21134182) = 20155392 * k + 10567091 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 10567091) = 30233088 * k + 15850637 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 15850637) = 45349632 * k + 23775956 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 23775956) = 22674816 * k + 11887978 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11887978) = 11337408 * k + 5943989 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5943989) = 17006112 * k + 8915984 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8915984) = 8503056 * k + 4457992 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4457992) = 4251528 * k + 2228996 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2228996) = 2125764 * k + 1114498 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1114498) = 1062882 * k + 557249 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 557249) = 1594323 * k + 835874 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4553 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (4553 + 8192 * k)) = 4782969 * k + 2658845 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (4553 + 8192 * k)) - 1) = 4782969 * k + 2658845 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4553 + 8192 * k) = 18874368 * k + 10492210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10492210) = 9437184 * k + 5246105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5246105) = 14155776 * k + 7869158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7869158) = 7077888 * k + 3934579 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3934579) = 10616832 * k + 5901869 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5901869) = 15925248 * k + 8852804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8852804) = 7962624 * k + 4426402 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 4426402) = 3981312 * k + 2213201 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2213201) = 5971968 * k + 3319802 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3319802) = 2985984 * k + 1659901 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1659901) = 4478976 * k + 2489852 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2489852) = 2239488 * k + 1244926 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1244926) = 1119744 * k + 622463 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 622463) = 1679616 * k + 933695 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 933695) = 2519424 * k + 1400543 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1400543) = 3779136 * k + 2100815 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2100815) = 5668704 * k + 3151223 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3151223) = 8503056 * k + 4726835 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4726835) = 12754584 * k + 7090253 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 7090253) = 19131876 * k + 10635380 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 10635380) = 9565938 * k + 5317690 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 5317690) = 4782969 * k + 2658845 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (4553 + 8192 * k)) - 1 = 169869312 * k + 94429889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 94429889) = 254803968 * k + 141644834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 141644834) = 127401984 * k + 70822417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 70822417) = 191102976 * k + 106233626 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 106233626) = 95551488 * k + 53116813 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 53116813) = 143327232 * k + 79675220 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 79675220) = 71663616 * k + 39837610 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 39837610) = 35831808 * k + 19918805 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 19918805) = 53747712 * k + 29878208 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 29878208) = 26873856 * k + 14939104 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 14939104) = 13436928 * k + 7469552 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7469552) = 6718464 * k + 3734776 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3734776) = 3359232 * k + 1867388 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1867388) = 1679616 * k + 933694 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 933694) = 839808 * k + 466847 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 466847) = 1259712 * k + 700271 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 700271) = 1889568 * k + 1050407 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1050407) = 2834352 * k + 1575611 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1575611) = 4251528 * k + 2363417 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2363417) = 6377292 * k + 3545126 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3545126) = 3188646 * k + 1772563 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1772563) = 4782969 * k + 2658845 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4713 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (4713 + 8192 * k)) = 177147 * k + 101936 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (4713 + 8192 * k)) - 1) = 177147 * k + 101936 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4713 + 8192 * k) = 18874368 * k + 10860850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10860850) = 9437184 * k + 5430425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5430425) = 14155776 * k + 8145638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8145638) = 7077888 * k + 4072819 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4072819) = 10616832 * k + 6109229 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6109229) = 15925248 * k + 9163844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9163844) = 7962624 * k + 4581922 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 4581922) = 3981312 * k + 2290961 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2290961) = 5971968 * k + 3436442 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3436442) = 2985984 * k + 1718221 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1718221) = 4478976 * k + 2577332 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2577332) = 2239488 * k + 1288666 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1288666) = 1119744 * k + 644333 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 644333) = 1679616 * k + 966500 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 966500) = 839808 * k + 483250 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 483250) = 419904 * k + 241625 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 241625) = 629856 * k + 362438 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 362438) = 314928 * k + 181219 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 181219) = 472392 * k + 271829 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 271829) = 708588 * k + 407744 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 407744) = 354294 * k + 203872 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 203872) = 177147 * k + 101936 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (4713 + 8192 * k)) - 1 = 169869312 * k + 97747649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 97747649) = 254803968 * k + 146621474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 146621474) = 127401984 * k + 73310737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 73310737) = 191102976 * k + 109966106 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 109966106) = 95551488 * k + 54983053 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 54983053) = 143327232 * k + 82474580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 82474580) = 71663616 * k + 41237290 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 41237290) = 35831808 * k + 20618645 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 20618645) = 53747712 * k + 30927968 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 30927968) = 26873856 * k + 15463984 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15463984) = 13436928 * k + 7731992 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7731992) = 6718464 * k + 3865996 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3865996) = 3359232 * k + 1932998 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1932998) = 1679616 * k + 966499 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 966499) = 2519424 * k + 1449749 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1449749) = 3779136 * k + 2174624 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2174624) = 1889568 * k + 1087312 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1087312) = 944784 * k + 543656 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 543656) = 472392 * k + 271828 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 271828) = 236196 * k + 135914 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 135914) = 118098 * k + 67957 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 67957) = 177147 * k + 101936 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4846 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (4846 + 8192 * k)) = 531441 * k + 314435 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (4846 + 8192 * k)) - 1) = 531441 * k + 314435 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4846 + 8192 * k) = 18874368 * k + 11167282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11167282) = 9437184 * k + 5583641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5583641) = 14155776 * k + 8375462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8375462) = 7077888 * k + 4187731 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4187731) = 10616832 * k + 6281597 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6281597) = 15925248 * k + 9422396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9422396) = 7962624 * k + 4711198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 4711198) = 3981312 * k + 2355599 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2355599) = 5971968 * k + 3533399 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3533399) = 8957952 * k + 5300099 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5300099) = 13436928 * k + 7950149 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7950149) = 20155392 * k + 11925224 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11925224) = 10077696 * k + 5962612 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5962612) = 5038848 * k + 2981306 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2981306) = 2519424 * k + 1490653 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1490653) = 3779136 * k + 2235980 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2235980) = 1889568 * k + 1117990 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1117990) = 944784 * k + 558995 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 558995) = 1417176 * k + 838493 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 838493) = 2125764 * k + 1257740 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1257740) = 1062882 * k + 628870 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 628870) = 531441 * k + 314435 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (4846 + 8192 * k)) - 1 = 169869312 * k + 100505537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 100505537) = 254803968 * k + 150758306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 150758306) = 127401984 * k + 75379153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 75379153) = 191102976 * k + 113068730 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 113068730) = 95551488 * k + 56534365 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 56534365) = 143327232 * k + 84801548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 84801548) = 71663616 * k + 42400774 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 42400774) = 35831808 * k + 21200387 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 21200387) = 53747712 * k + 31800581 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 31800581) = 80621568 * k + 47700872 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 47700872) = 40310784 * k + 23850436 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 23850436) = 20155392 * k + 11925218 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11925218) = 10077696 * k + 5962609 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5962609) = 15116544 * k + 8943914 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8943914) = 7558272 * k + 4471957 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4471957) = 11337408 * k + 6707936 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6707936) = 5668704 * k + 3353968 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3353968) = 2834352 * k + 1676984 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1676984) = 1417176 * k + 838492 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 838492) = 708588 * k + 419246 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 419246) = 354294 * k + 209623 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 209623) = 531441 * k + 314435 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.OddMeeting23Shard3
