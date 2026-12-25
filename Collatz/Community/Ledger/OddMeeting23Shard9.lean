import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard9 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard9

open CollatzConjecture.QBDirectMeeting

theorem meet22_12237 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (12237 + 16384 * k)) = 4782969 * k + 3572606 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (12237 + 16384 * k)) - 1) = 4782969 * k + 3572606 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12237 + 16384 * k) = 37748736 * k + 28196146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28196146) = 18874368 * k + 14098073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14098073) = 28311552 * k + 21147110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21147110) = 14155776 * k + 10573555 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10573555) = 21233664 * k + 15860333 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15860333) = 31850496 * k + 23790500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23790500) = 15925248 * k + 11895250 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11895250) = 7962624 * k + 5947625 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5947625) = 11943936 * k + 8921438 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8921438) = 5971968 * k + 4460719 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4460719) = 8957952 * k + 6691079 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6691079) = 13436928 * k + 10036619 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10036619) = 20155392 * k + 15054929 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15054929) = 30233088 * k + 22582394 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 22582394) = 15116544 * k + 11291197 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11291197) = 22674816 * k + 16936796 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16936796) = 11337408 * k + 8468398 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8468398) = 5668704 * k + 4234199 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4234199) = 8503056 * k + 6351299 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6351299) = 12754584 * k + 9526949 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9526949) = 19131876 * k + 14290424 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14290424) = 9565938 * k + 7145212 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7145212) = 4782969 * k + 3572606 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (12237 + 16384 * k)) - 1 = 339738624 * k + 253765313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 253765313) = 509607936 * k + 380647970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 380647970) = 254803968 * k + 190323985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 190323985) = 382205952 * k + 285485978 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 285485978) = 191102976 * k + 142742989 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 142742989) = 286654464 * k + 214114484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 214114484) = 143327232 * k + 107057242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 107057242) = 71663616 * k + 53528621 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 53528621) = 107495424 * k + 80292932 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 80292932) = 53747712 * k + 40146466 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 40146466) = 26873856 * k + 20073233 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20073233) = 40310784 * k + 30109850 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 30109850) = 20155392 * k + 15054925 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15054925) = 30233088 * k + 22582388 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 22582388) = 15116544 * k + 11291194 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11291194) = 7558272 * k + 5645597 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5645597) = 11337408 * k + 8468396 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8468396) = 5668704 * k + 4234198 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4234198) = 2834352 * k + 2117099 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2117099) = 4251528 * k + 3175649 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3175649) = 6377292 * k + 4763474 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4763474) = 3188646 * k + 2381737 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2381737) = 4782969 * k + 3572606 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12297 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (12297 + 16384 * k)) = 177147 * k + 132968 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (12297 + 16384 * k)) - 1) = 177147 * k + 132968 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12297 + 16384 * k) = 37748736 * k + 28334386 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28334386) = 18874368 * k + 14167193 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14167193) = 28311552 * k + 21250790 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21250790) = 14155776 * k + 10625395 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10625395) = 21233664 * k + 15938093 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15938093) = 31850496 * k + 23907140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23907140) = 15925248 * k + 11953570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11953570) = 7962624 * k + 5976785 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5976785) = 11943936 * k + 8965178 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8965178) = 5971968 * k + 4482589 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4482589) = 8957952 * k + 6723884 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6723884) = 4478976 * k + 3361942 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3361942) = 2239488 * k + 1680971 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1680971) = 3359232 * k + 2521457 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2521457) = 5038848 * k + 3782186 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3782186) = 2519424 * k + 1891093 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1891093) = 3779136 * k + 2836640 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2836640) = 1889568 * k + 1418320 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1418320) = 944784 * k + 709160 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 709160) = 472392 * k + 354580 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 354580) = 236196 * k + 177290 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 177290) = 118098 * k + 88645 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 88645) = 177147 * k + 132968 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (12297 + 16384 * k)) - 1 = 339738624 * k + 255009473 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 255009473) = 509607936 * k + 382514210 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 382514210) = 254803968 * k + 191257105 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 191257105) = 382205952 * k + 286885658 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 286885658) = 191102976 * k + 143442829 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 143442829) = 286654464 * k + 215164244 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 215164244) = 143327232 * k + 107582122 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 107582122) = 71663616 * k + 53791061 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 53791061) = 107495424 * k + 80686592 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 80686592) = 53747712 * k + 40343296 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 40343296) = 26873856 * k + 20171648 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20171648) = 13436928 * k + 10085824 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10085824) = 6718464 * k + 5042912 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5042912) = 3359232 * k + 2521456 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2521456) = 1679616 * k + 1260728 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1260728) = 839808 * k + 630364 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 630364) = 419904 * k + 315182 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 315182) = 209952 * k + 157591 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (209952 * k + 157591) = 314928 * k + 236387 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 236387) = 472392 * k + 354581 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 354581) = 708588 * k + 531872 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 531872) = 354294 * k + 265936 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 265936) = 177147 * k + 132968 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13427 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (13427 + 16384 * k)) = 531441 * k + 435557 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (13427 + 16384 * k)) - 1) = 531441 * k + 435557 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13427 + 16384 * k) = 37748736 * k + 30937906 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30937906) = 18874368 * k + 15468953 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15468953) = 28311552 * k + 23203430 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23203430) = 14155776 * k + 11601715 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11601715) = 21233664 * k + 17402573 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17402573) = 31850496 * k + 26103860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26103860) = 15925248 * k + 13051930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13051930) = 7962624 * k + 6525965 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6525965) = 11943936 * k + 9788948 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9788948) = 5971968 * k + 4894474 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4894474) = 2985984 * k + 2447237 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2447237) = 4478976 * k + 3670856 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3670856) = 2239488 * k + 1835428 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1835428) = 1119744 * k + 917714 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 917714) = 559872 * k + 458857 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (559872 * k + 458857) = 839808 * k + 688286 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 688286) = 419904 * k + 344143 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 344143) = 629856 * k + 516215 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 516215) = 944784 * k + 774323 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 774323) = 1417176 * k + 1161485 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1161485) = 2125764 * k + 1742228 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1742228) = 1062882 * k + 871114 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 871114) = 531441 * k + 435557 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (13427 + 16384 * k)) - 1 = 339738624 * k + 278441153 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 278441153) = 509607936 * k + 417661730 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 417661730) = 254803968 * k + 208830865 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 208830865) = 382205952 * k + 313246298 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 313246298) = 191102976 * k + 156623149 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 156623149) = 286654464 * k + 234934724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 234934724) = 143327232 * k + 117467362 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 117467362) = 71663616 * k + 58733681 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 58733681) = 107495424 * k + 88100522 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 88100522) = 53747712 * k + 44050261 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 44050261) = 80621568 * k + 66075392 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 66075392) = 40310784 * k + 33037696 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33037696) = 20155392 * k + 16518848 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16518848) = 10077696 * k + 8259424 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8259424) = 5038848 * k + 4129712 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4129712) = 2519424 * k + 2064856 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2064856) = 1259712 * k + 1032428 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1032428) = 629856 * k + 516214 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 516214) = 314928 * k + 258107 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 258107) = 472392 * k + 387161 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 387161) = 708588 * k + 580742 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 580742) = 354294 * k + 290371 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 290371) = 531441 * k + 435557 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13486 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (13486 + 16384 * k)) = 1594323 * k + 1312409 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (13486 + 16384 * k)) - 1) = 1594323 * k + 1312409 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13486 + 16384 * k) = 37748736 * k + 31073842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31073842) = 18874368 * k + 15536921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15536921) = 28311552 * k + 23305382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23305382) = 14155776 * k + 11652691 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11652691) = 21233664 * k + 17479037 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17479037) = 31850496 * k + 26218556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26218556) = 15925248 * k + 13109278 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13109278) = 7962624 * k + 6554639 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6554639) = 11943936 * k + 9831959 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9831959) = 17915904 * k + 14747939 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14747939) = 26873856 * k + 22121909 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22121909) = 40310784 * k + 33182864 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33182864) = 20155392 * k + 16591432 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16591432) = 10077696 * k + 8295716 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8295716) = 5038848 * k + 4147858 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4147858) = 2519424 * k + 2073929 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2073929) = 3779136 * k + 3110894 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3110894) = 1889568 * k + 1555447 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1555447) = 2834352 * k + 2333171 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2333171) = 4251528 * k + 3499757 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3499757) = 6377292 * k + 5249636 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5249636) = 3188646 * k + 2624818 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2624818) = 1594323 * k + 1312409 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (13486 + 16384 * k)) - 1 = 339738624 * k + 279664577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 279664577) = 509607936 * k + 419496866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 419496866) = 254803968 * k + 209748433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 209748433) = 382205952 * k + 314622650 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 314622650) = 191102976 * k + 157311325 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 157311325) = 286654464 * k + 235966988 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 235966988) = 143327232 * k + 117983494 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 117983494) = 71663616 * k + 58991747 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 58991747) = 107495424 * k + 88487621 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 88487621) = 161243136 * k + 132731432 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 132731432) = 80621568 * k + 66365716 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 66365716) = 40310784 * k + 33182858 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33182858) = 20155392 * k + 16591429 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16591429) = 30233088 * k + 24887144 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24887144) = 15116544 * k + 12443572 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12443572) = 7558272 * k + 6221786 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6221786) = 3779136 * k + 3110893 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3110893) = 5668704 * k + 4666340 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4666340) = 2834352 * k + 2333170 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2333170) = 1417176 * k + 1166585 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1166585) = 2125764 * k + 1749878 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1749878) = 1062882 * k + 874939 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 874939) = 1594323 * k + 1312409 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13949 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (13949 + 16384 * k)) = 1594323 * k + 1357463 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (13949 + 16384 * k)) - 1) = 1594323 * k + 1357463 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13949 + 16384 * k) = 37748736 * k + 32140594 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32140594) = 18874368 * k + 16070297 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16070297) = 28311552 * k + 24105446 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24105446) = 14155776 * k + 12052723 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12052723) = 21233664 * k + 18079085 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18079085) = 31850496 * k + 27118628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27118628) = 15925248 * k + 13559314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13559314) = 7962624 * k + 6779657 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6779657) = 11943936 * k + 10169486 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10169486) = 5971968 * k + 5084743 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5084743) = 8957952 * k + 7627115 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7627115) = 13436928 * k + 11440673 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11440673) = 20155392 * k + 17161010 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17161010) = 10077696 * k + 8580505 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8580505) = 15116544 * k + 12870758 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12870758) = 7558272 * k + 6435379 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6435379) = 11337408 * k + 9653069 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9653069) = 17006112 * k + 14479604 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14479604) = 8503056 * k + 7239802 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7239802) = 4251528 * k + 3619901 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3619901) = 6377292 * k + 5429852 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5429852) = 3188646 * k + 2714926 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2714926) = 1594323 * k + 1357463 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (13949 + 16384 * k)) - 1 = 339738624 * k + 289265345 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 289265345) = 509607936 * k + 433898018 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 433898018) = 254803968 * k + 216949009 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 216949009) = 382205952 * k + 325423514 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 325423514) = 191102976 * k + 162711757 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 162711757) = 286654464 * k + 244067636 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 244067636) = 143327232 * k + 122033818 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 122033818) = 71663616 * k + 61016909 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61016909) = 107495424 * k + 91525364 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 91525364) = 53747712 * k + 45762682 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 45762682) = 26873856 * k + 22881341 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22881341) = 40310784 * k + 34322012 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34322012) = 20155392 * k + 17161006 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17161006) = 10077696 * k + 8580503 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8580503) = 15116544 * k + 12870755 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12870755) = 22674816 * k + 19306133 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19306133) = 34012224 * k + 28959200 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28959200) = 17006112 * k + 14479600 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14479600) = 8503056 * k + 7239800 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7239800) = 4251528 * k + 3619900 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3619900) = 2125764 * k + 1809950 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1809950) = 1062882 * k + 904975 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 904975) = 1594323 * k + 1357463 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14077 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (14077 + 16384 * k)) = 1594323 * k + 1369919 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (14077 + 16384 * k)) - 1) = 1594323 * k + 1369919 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14077 + 16384 * k) = 37748736 * k + 32435506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32435506) = 18874368 * k + 16217753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16217753) = 28311552 * k + 24326630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24326630) = 14155776 * k + 12163315 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12163315) = 21233664 * k + 18244973 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18244973) = 31850496 * k + 27367460 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27367460) = 15925248 * k + 13683730 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13683730) = 7962624 * k + 6841865 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6841865) = 11943936 * k + 10262798 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10262798) = 5971968 * k + 5131399 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5131399) = 8957952 * k + 7697099 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7697099) = 13436928 * k + 11545649 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11545649) = 20155392 * k + 17318474 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17318474) = 10077696 * k + 8659237 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8659237) = 15116544 * k + 12988856 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12988856) = 7558272 * k + 6494428 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6494428) = 3779136 * k + 3247214 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3247214) = 1889568 * k + 1623607 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1623607) = 2834352 * k + 2435411 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2435411) = 4251528 * k + 3653117 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3653117) = 6377292 * k + 5479676 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5479676) = 3188646 * k + 2739838 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2739838) = 1594323 * k + 1369919 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (14077 + 16384 * k)) - 1 = 339738624 * k + 291919553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 291919553) = 509607936 * k + 437879330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 437879330) = 254803968 * k + 218939665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 218939665) = 382205952 * k + 328409498 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 328409498) = 191102976 * k + 164204749 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 164204749) = 286654464 * k + 246307124 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 246307124) = 143327232 * k + 123153562 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 123153562) = 71663616 * k + 61576781 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61576781) = 107495424 * k + 92365172 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 92365172) = 53747712 * k + 46182586 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 46182586) = 26873856 * k + 23091293 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23091293) = 40310784 * k + 34636940 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34636940) = 20155392 * k + 17318470 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17318470) = 10077696 * k + 8659235 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8659235) = 15116544 * k + 12988853 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12988853) = 22674816 * k + 19483280 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19483280) = 11337408 * k + 9741640 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9741640) = 5668704 * k + 4870820 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4870820) = 2834352 * k + 2435410 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2435410) = 1417176 * k + 1217705 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1217705) = 2125764 * k + 1826558 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1826558) = 1062882 * k + 913279 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 913279) = 1594323 * k + 1369919 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14114 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (14114 + 16384 * k)) = 1594323 * k + 1373519 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (14114 + 16384 * k)) - 1) = 1594323 * k + 1373519 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14114 + 16384 * k) = 37748736 * k + 32520754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32520754) = 18874368 * k + 16260377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16260377) = 28311552 * k + 24390566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24390566) = 14155776 * k + 12195283 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12195283) = 21233664 * k + 18292925 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18292925) = 31850496 * k + 27439388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27439388) = 15925248 * k + 13719694 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13719694) = 7962624 * k + 6859847 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6859847) = 11943936 * k + 10289771 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10289771) = 17915904 * k + 15434657 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15434657) = 26873856 * k + 23151986 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23151986) = 13436928 * k + 11575993 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11575993) = 20155392 * k + 17363990 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17363990) = 10077696 * k + 8681995 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8681995) = 15116544 * k + 13022993 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13022993) = 22674816 * k + 19534490 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19534490) = 11337408 * k + 9767245 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9767245) = 17006112 * k + 14650868 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14650868) = 8503056 * k + 7325434 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7325434) = 4251528 * k + 3662717 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3662717) = 6377292 * k + 5494076 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5494076) = 3188646 * k + 2747038 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2747038) = 1594323 * k + 1373519 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (14114 + 16384 * k)) - 1 = 339738624 * k + 292686785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 292686785) = 509607936 * k + 439030178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 439030178) = 254803968 * k + 219515089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 219515089) = 382205952 * k + 329272634 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 329272634) = 191102976 * k + 164636317 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 164636317) = 286654464 * k + 246954476 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 246954476) = 143327232 * k + 123477238 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 123477238) = 71663616 * k + 61738619 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61738619) = 107495424 * k + 92607929 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 92607929) = 161243136 * k + 138911894 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 138911894) = 80621568 * k + 69455947 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 69455947) = 120932352 * k + 104183921 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 104183921) = 181398528 * k + 156275882 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 156275882) = 90699264 * k + 78137941 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 78137941) = 136048896 * k + 117206912 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 117206912) = 68024448 * k + 58603456 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 58603456) = 34012224 * k + 29301728 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29301728) = 17006112 * k + 14650864 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14650864) = 8503056 * k + 7325432 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7325432) = 4251528 * k + 3662716 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3662716) = 2125764 * k + 1831358 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1831358) = 1062882 * k + 915679 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 915679) = 1594323 * k + 1373519 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14146 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (14146 + 16384 * k)) = 1594323 * k + 1376633 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (14146 + 16384 * k)) - 1) = 1594323 * k + 1376633 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14146 + 16384 * k) = 37748736 * k + 32594482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32594482) = 18874368 * k + 16297241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16297241) = 28311552 * k + 24445862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24445862) = 14155776 * k + 12222931 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12222931) = 21233664 * k + 18334397 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18334397) = 31850496 * k + 27501596 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27501596) = 15925248 * k + 13750798 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 13750798) = 7962624 * k + 6875399 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 6875399) = 11943936 * k + 10313099 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10313099) = 17915904 * k + 15469649 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15469649) = 26873856 * k + 23204474 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23204474) = 13436928 * k + 11602237 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11602237) = 20155392 * k + 17403356 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17403356) = 10077696 * k + 8701678 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8701678) = 5038848 * k + 4350839 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4350839) = 7558272 * k + 6526259 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6526259) = 11337408 * k + 9789389 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9789389) = 17006112 * k + 14684084 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14684084) = 8503056 * k + 7342042 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7342042) = 4251528 * k + 3671021 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3671021) = 6377292 * k + 5506532 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5506532) = 3188646 * k + 2753266 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2753266) = 1594323 * k + 1376633 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (14146 + 16384 * k)) - 1 = 339738624 * k + 293350337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 293350337) = 509607936 * k + 440025506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 440025506) = 254803968 * k + 220012753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 220012753) = 382205952 * k + 330019130 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 330019130) = 191102976 * k + 165009565 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 165009565) = 286654464 * k + 247514348 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 247514348) = 143327232 * k + 123757174 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 123757174) = 71663616 * k + 61878587 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61878587) = 107495424 * k + 92817881 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 92817881) = 161243136 * k + 139226822 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 139226822) = 80621568 * k + 69613411 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 69613411) = 120932352 * k + 104420117 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 104420117) = 181398528 * k + 156630176 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 156630176) = 90699264 * k + 78315088 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 78315088) = 45349632 * k + 39157544 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 39157544) = 22674816 * k + 19578772 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19578772) = 11337408 * k + 9789386 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9789386) = 5668704 * k + 4894693 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4894693) = 8503056 * k + 7342040 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7342040) = 4251528 * k + 3671020 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3671020) = 2125764 * k + 1835510 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1835510) = 1062882 * k + 917755 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 917755) = 1594323 * k + 1376633 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14485 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (14485 + 16384 * k)) = 531441 * k + 469874 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (14485 + 16384 * k)) - 1) = 531441 * k + 469874 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14485 + 16384 * k) = 37748736 * k + 33375538 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33375538) = 18874368 * k + 16687769 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16687769) = 28311552 * k + 25031654 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25031654) = 14155776 * k + 12515827 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12515827) = 21233664 * k + 18773741 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18773741) = 31850496 * k + 28160612 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28160612) = 15925248 * k + 14080306 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 14080306) = 7962624 * k + 7040153 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7040153) = 11943936 * k + 10560230 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10560230) = 5971968 * k + 5280115 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5280115) = 8957952 * k + 7920173 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7920173) = 13436928 * k + 11880260 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11880260) = 6718464 * k + 5940130 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5940130) = 3359232 * k + 2970065 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2970065) = 5038848 * k + 4455098 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4455098) = 2519424 * k + 2227549 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2227549) = 3779136 * k + 3341324 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3341324) = 1889568 * k + 1670662 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1670662) = 944784 * k + 835331 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 835331) = 1417176 * k + 1252997 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1252997) = 2125764 * k + 1879496 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1879496) = 1062882 * k + 939748 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 939748) = 531441 * k + 469874 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (14485 + 16384 * k)) - 1 = 339738624 * k + 300379841 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 300379841) = 509607936 * k + 450569762 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 450569762) = 254803968 * k + 225284881 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 225284881) = 382205952 * k + 337927322 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 337927322) = 191102976 * k + 168963661 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 168963661) = 286654464 * k + 253445492 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 253445492) = 143327232 * k + 126722746 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 126722746) = 71663616 * k + 63361373 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 63361373) = 107495424 * k + 95042060 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 95042060) = 53747712 * k + 47521030 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 47521030) = 26873856 * k + 23760515 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23760515) = 40310784 * k + 35640773 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 35640773) = 60466176 * k + 53461160 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 53461160) = 30233088 * k + 26730580 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26730580) = 15116544 * k + 13365290 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13365290) = 7558272 * k + 6682645 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6682645) = 11337408 * k + 10023968 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10023968) = 5668704 * k + 5011984 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5011984) = 2834352 * k + 2505992 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2505992) = 1417176 * k + 1252996 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1252996) = 708588 * k + 626498 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 626498) = 354294 * k + 313249 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 313249) = 531441 * k + 469874 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15066 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15066 + 16384 * k)) = 531441 * k + 488720 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15066 + 16384 * k)) - 1) = 531441 * k + 488720 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15066 + 16384 * k) = 37748736 * k + 34714162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 34714162) = 18874368 * k + 17357081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17357081) = 28311552 * k + 26035622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26035622) = 14155776 * k + 13017811 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13017811) = 21233664 * k + 19526717 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19526717) = 31850496 * k + 29290076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29290076) = 15925248 * k + 14645038 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 14645038) = 7962624 * k + 7322519 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7322519) = 11943936 * k + 10983779 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10983779) = 17915904 * k + 16475669 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16475669) = 26873856 * k + 24713504 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24713504) = 13436928 * k + 12356752 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12356752) = 6718464 * k + 6178376 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6178376) = 3359232 * k + 3089188 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3089188) = 1679616 * k + 1544594 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1544594) = 839808 * k + 772297 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 772297) = 1259712 * k + 1158446 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1158446) = 629856 * k + 579223 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 579223) = 944784 * k + 868835 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 868835) = 1417176 * k + 1303253 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1303253) = 2125764 * k + 1954880 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1954880) = 1062882 * k + 977440 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 977440) = 531441 * k + 488720 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15066 + 16384 * k)) - 1 = 339738624 * k + 312427457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 312427457) = 509607936 * k + 468641186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 468641186) = 254803968 * k + 234320593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 234320593) = 382205952 * k + 351480890 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 351480890) = 191102976 * k + 175740445 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 175740445) = 286654464 * k + 263610668 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 263610668) = 143327232 * k + 131805334 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 131805334) = 71663616 * k + 65902667 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 65902667) = 107495424 * k + 98854001 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 98854001) = 161243136 * k + 148281002 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 148281002) = 80621568 * k + 74140501 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 74140501) = 120932352 * k + 111210752 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 111210752) = 60466176 * k + 55605376 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 55605376) = 30233088 * k + 27802688 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 27802688) = 15116544 * k + 13901344 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13901344) = 7558272 * k + 6950672 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6950672) = 3779136 * k + 3475336 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3475336) = 1889568 * k + 1737668 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1737668) = 944784 * k + 868834 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 868834) = 472392 * k + 434417 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 434417) = 708588 * k + 651626 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 651626) = 354294 * k + 325813 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 325813) = 531441 * k + 488720 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15153 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15153 + 16384 * k)) = 1594323 * k + 1474625 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15153 + 16384 * k)) - 1) = 1594323 * k + 1474625 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15153 + 16384 * k) = 37748736 * k + 34914610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 34914610) = 18874368 * k + 17457305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17457305) = 28311552 * k + 26185958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26185958) = 14155776 * k + 13092979 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13092979) = 21233664 * k + 19639469 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19639469) = 31850496 * k + 29459204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29459204) = 15925248 * k + 14729602 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 14729602) = 7962624 * k + 7364801 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7364801) = 11943936 * k + 11047202 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11047202) = 5971968 * k + 5523601 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5523601) = 8957952 * k + 8285402 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8285402) = 4478976 * k + 4142701 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 4142701) = 6718464 * k + 6214052 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6214052) = 3359232 * k + 3107026 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3107026) = 1679616 * k + 1553513 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1553513) = 2519424 * k + 2330270 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2330270) = 1259712 * k + 1165135 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1165135) = 1889568 * k + 1747703 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1747703) = 2834352 * k + 2621555 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2621555) = 4251528 * k + 3932333 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3932333) = 6377292 * k + 5898500 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5898500) = 3188646 * k + 2949250 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2949250) = 1594323 * k + 1474625 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15153 + 16384 * k)) - 1 = 339738624 * k + 314231489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 314231489) = 509607936 * k + 471347234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 471347234) = 254803968 * k + 235673617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 235673617) = 382205952 * k + 353510426 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 353510426) = 191102976 * k + 176755213 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 176755213) = 286654464 * k + 265132820 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 265132820) = 143327232 * k + 132566410 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 132566410) = 71663616 * k + 66283205 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 66283205) = 107495424 * k + 99424808 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 99424808) = 53747712 * k + 49712404 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 49712404) = 26873856 * k + 24856202 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 24856202) = 13436928 * k + 12428101 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12428101) = 20155392 * k + 18642152 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 18642152) = 10077696 * k + 9321076 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9321076) = 5038848 * k + 4660538 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4660538) = 2519424 * k + 2330269 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2330269) = 3779136 * k + 3495404 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3495404) = 1889568 * k + 1747702 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1747702) = 944784 * k + 873851 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 873851) = 1417176 * k + 1310777 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1310777) = 2125764 * k + 1966166 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1966166) = 1062882 * k + 983083 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 983083) = 1594323 * k + 1474625 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15350 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15350 + 16384 * k)) = 4782969 * k + 4481381 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15350 + 16384 * k)) - 1) = 4782969 * k + 4481381 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15350 + 16384 * k) = 37748736 * k + 35368498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35368498) = 18874368 * k + 17684249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17684249) = 28311552 * k + 26526374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26526374) = 14155776 * k + 13263187 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13263187) = 21233664 * k + 19894781 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 19894781) = 31850496 * k + 29842172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 29842172) = 15925248 * k + 14921086 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 14921086) = 7962624 * k + 7460543 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7460543) = 11943936 * k + 11190815 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11190815) = 17915904 * k + 16786223 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 16786223) = 26873856 * k + 25179335 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25179335) = 40310784 * k + 37769003 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37769003) = 60466176 * k + 56653505 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56653505) = 90699264 * k + 84980258 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 84980258) = 45349632 * k + 42490129 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 42490129) = 68024448 * k + 63735194 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 63735194) = 34012224 * k + 31867597 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 31867597) = 51018336 * k + 47801396 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 47801396) = 25509168 * k + 23900698 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23900698) = 12754584 * k + 11950349 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11950349) = 19131876 * k + 17925524 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 17925524) = 9565938 * k + 8962762 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8962762) = 4782969 * k + 4481381 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15350 + 16384 * k)) - 1 = 339738624 * k + 318316481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 318316481) = 509607936 * k + 477474722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 477474722) = 254803968 * k + 238737361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 238737361) = 382205952 * k + 358106042 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 358106042) = 191102976 * k + 179053021 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 179053021) = 286654464 * k + 268579532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 268579532) = 143327232 * k + 134289766 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 134289766) = 71663616 * k + 67144883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 67144883) = 107495424 * k + 100717325 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 100717325) = 161243136 * k + 151075988 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 151075988) = 80621568 * k + 75537994 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 75537994) = 40310784 * k + 37768997 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 37768997) = 60466176 * k + 56653496 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 56653496) = 30233088 * k + 28326748 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28326748) = 15116544 * k + 14163374 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14163374) = 7558272 * k + 7081687 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7081687) = 11337408 * k + 10622531 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10622531) = 17006112 * k + 15933797 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 15933797) = 25509168 * k + 23900696 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 23900696) = 12754584 * k + 11950348 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11950348) = 6377292 * k + 5975174 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5975174) = 3188646 * k + 2987587 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2987587) = 4782969 * k + 4481381 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15589 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15589 + 16384 * k)) = 1594323 * k + 1517051 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15589 + 16384 * k)) - 1) = 1594323 * k + 1517051 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15589 + 16384 * k) = 37748736 * k + 35919154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 35919154) = 18874368 * k + 17959577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 17959577) = 28311552 * k + 26939366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 26939366) = 14155776 * k + 13469683 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13469683) = 21233664 * k + 20204525 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20204525) = 31850496 * k + 30306788 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30306788) = 15925248 * k + 15153394 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15153394) = 7962624 * k + 7576697 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7576697) = 11943936 * k + 11365046 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11365046) = 5971968 * k + 5682523 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5682523) = 8957952 * k + 8523785 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8523785) = 13436928 * k + 12785678 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12785678) = 6718464 * k + 6392839 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6392839) = 10077696 * k + 9589259 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9589259) = 15116544 * k + 14383889 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14383889) = 22674816 * k + 21575834 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21575834) = 11337408 * k + 10787917 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10787917) = 17006112 * k + 16181876 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16181876) = 8503056 * k + 8090938 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8090938) = 4251528 * k + 4045469 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4045469) = 6377292 * k + 6068204 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6068204) = 3188646 * k + 3034102 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3034102) = 1594323 * k + 1517051 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15589 + 16384 * k)) - 1 = 339738624 * k + 323272385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 323272385) = 509607936 * k + 484908578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 484908578) = 254803968 * k + 242454289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 242454289) = 382205952 * k + 363681434 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 363681434) = 191102976 * k + 181840717 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 181840717) = 286654464 * k + 272761076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 272761076) = 143327232 * k + 136380538 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 136380538) = 71663616 * k + 68190269 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 68190269) = 107495424 * k + 102285404 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 102285404) = 53747712 * k + 51142702 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51142702) = 26873856 * k + 25571351 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25571351) = 40310784 * k + 38357027 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38357027) = 60466176 * k + 57535541 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 57535541) = 90699264 * k + 86303312 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 86303312) = 45349632 * k + 43151656 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43151656) = 22674816 * k + 21575828 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21575828) = 11337408 * k + 10787914 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10787914) = 5668704 * k + 5393957 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5393957) = 8503056 * k + 8090936 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8090936) = 4251528 * k + 4045468 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4045468) = 2125764 * k + 2022734 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2022734) = 1062882 * k + 1011367 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1011367) = 1594323 * k + 1517051 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15701 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15701 + 16384 * k)) = 1594323 * k + 1527950 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15701 + 16384 * k)) - 1) = 1594323 * k + 1527950 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15701 + 16384 * k) = 37748736 * k + 36177202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36177202) = 18874368 * k + 18088601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18088601) = 28311552 * k + 27132902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27132902) = 14155776 * k + 13566451 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13566451) = 21233664 * k + 20349677 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20349677) = 31850496 * k + 30524516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30524516) = 15925248 * k + 15262258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15262258) = 7962624 * k + 7631129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7631129) = 11943936 * k + 11446694 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11446694) = 5971968 * k + 5723347 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5723347) = 8957952 * k + 8585021 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8585021) = 13436928 * k + 12877532 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12877532) = 6718464 * k + 6438766 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6438766) = 3359232 * k + 3219383 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3219383) = 5038848 * k + 4829075 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4829075) = 7558272 * k + 7243613 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7243613) = 11337408 * k + 10865420 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10865420) = 5668704 * k + 5432710 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5432710) = 2834352 * k + 2716355 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2716355) = 4251528 * k + 4074533 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4074533) = 6377292 * k + 6111800 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6111800) = 3188646 * k + 3055900 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3055900) = 1594323 * k + 1527950 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15701 + 16384 * k)) - 1 = 339738624 * k + 325594817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 325594817) = 509607936 * k + 488392226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 488392226) = 254803968 * k + 244196113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 244196113) = 382205952 * k + 366294170 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 366294170) = 191102976 * k + 183147085 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 183147085) = 286654464 * k + 274720628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 274720628) = 143327232 * k + 137360314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 137360314) = 71663616 * k + 68680157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 68680157) = 107495424 * k + 103020236 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 103020236) = 53747712 * k + 51510118 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51510118) = 26873856 * k + 25755059 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25755059) = 40310784 * k + 38632589 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38632589) = 60466176 * k + 57948884 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 57948884) = 30233088 * k + 28974442 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28974442) = 15116544 * k + 14487221 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14487221) = 22674816 * k + 21730832 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21730832) = 11337408 * k + 10865416 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10865416) = 5668704 * k + 5432708 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5432708) = 2834352 * k + 2716354 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2716354) = 1417176 * k + 1358177 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1358177) = 2125764 * k + 2037266 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2037266) = 1062882 * k + 1018633 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1018633) = 1594323 * k + 1527950 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15715 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15715 + 16384 * k)) = 531441 * k + 509771 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15715 + 16384 * k)) - 1) = 531441 * k + 509771 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15715 + 16384 * k) = 37748736 * k + 36209458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36209458) = 18874368 * k + 18104729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18104729) = 28311552 * k + 27157094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27157094) = 14155776 * k + 13578547 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13578547) = 21233664 * k + 20367821 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20367821) = 31850496 * k + 30551732 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30551732) = 15925248 * k + 15275866 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15275866) = 7962624 * k + 7637933 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7637933) = 11943936 * k + 11456900 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11456900) = 5971968 * k + 5728450 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5728450) = 2985984 * k + 2864225 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2864225) = 4478976 * k + 4296338 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 4296338) = 2239488 * k + 2148169 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2148169) = 3359232 * k + 3222254 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3222254) = 1679616 * k + 1611127 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1611127) = 2519424 * k + 2416691 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2416691) = 3779136 * k + 3625037 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3625037) = 5668704 * k + 5437556 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5437556) = 2834352 * k + 2718778 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2718778) = 1417176 * k + 1359389 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1359389) = 2125764 * k + 2039084 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2039084) = 1062882 * k + 1019542 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1019542) = 531441 * k + 509771 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15715 + 16384 * k)) - 1 = 339738624 * k + 325885121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 325885121) = 509607936 * k + 488827682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 488827682) = 254803968 * k + 244413841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 244413841) = 382205952 * k + 366620762 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 366620762) = 191102976 * k + 183310381 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 183310381) = 286654464 * k + 274965572 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 274965572) = 143327232 * k + 137482786 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 137482786) = 71663616 * k + 68741393 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 68741393) = 107495424 * k + 103112090 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 103112090) = 53747712 * k + 51556045 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51556045) = 80621568 * k + 77334068 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77334068) = 40310784 * k + 38667034 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38667034) = 20155392 * k + 19333517 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19333517) = 30233088 * k + 29000276 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29000276) = 15116544 * k + 14500138 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14500138) = 7558272 * k + 7250069 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7250069) = 11337408 * k + 10875104 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10875104) = 5668704 * k + 5437552 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5437552) = 2834352 * k + 2718776 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2718776) = 1417176 * k + 1359388 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1359388) = 708588 * k + 679694 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 679694) = 354294 * k + 339847 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 339847) = 531441 * k + 509771 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard9
