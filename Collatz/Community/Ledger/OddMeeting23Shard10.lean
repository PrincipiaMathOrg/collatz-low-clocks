import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard10 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard10

open CollatzConjecture.QBDirectMeeting

theorem meet22_15893 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15893 + 16384 * k)) = 1594323 * k + 1546634 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15893 + 16384 * k)) - 1) = 1594323 * k + 1546634 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15893 + 16384 * k) = 37748736 * k + 36619570 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36619570) = 18874368 * k + 18309785 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18309785) = 28311552 * k + 27464678 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27464678) = 14155776 * k + 13732339 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13732339) = 21233664 * k + 20598509 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20598509) = 31850496 * k + 30897764 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30897764) = 15925248 * k + 15448882 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15448882) = 7962624 * k + 7724441 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7724441) = 11943936 * k + 11586662 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11586662) = 5971968 * k + 5793331 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5793331) = 8957952 * k + 8689997 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8689997) = 13436928 * k + 13034996 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 13034996) = 6718464 * k + 6517498 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6517498) = 3359232 * k + 3258749 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3258749) = 5038848 * k + 4888124 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4888124) = 2519424 * k + 2444062 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2444062) = 1259712 * k + 1222031 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1222031) = 1889568 * k + 1833047 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1833047) = 2834352 * k + 2749571 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2749571) = 4251528 * k + 4124357 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4124357) = 6377292 * k + 6186536 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6186536) = 3188646 * k + 3093268 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3093268) = 1594323 * k + 1546634 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15893 + 16384 * k)) - 1 = 339738624 * k + 329576129 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 329576129) = 509607936 * k + 494364194 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 494364194) = 254803968 * k + 247182097 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 247182097) = 382205952 * k + 370773146 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 370773146) = 191102976 * k + 185386573 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 185386573) = 286654464 * k + 278079860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 278079860) = 143327232 * k + 139039930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 139039930) = 71663616 * k + 69519965 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 69519965) = 107495424 * k + 104279948 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 104279948) = 53747712 * k + 52139974 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 52139974) = 26873856 * k + 26069987 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 26069987) = 40310784 * k + 39104981 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39104981) = 60466176 * k + 58657472 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 58657472) = 30233088 * k + 29328736 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29328736) = 15116544 * k + 14664368 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14664368) = 7558272 * k + 7332184 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7332184) = 3779136 * k + 3666092 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3666092) = 1889568 * k + 1833046 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1833046) = 944784 * k + 916523 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 916523) = 1417176 * k + 1374785 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1374785) = 2125764 * k + 2062178 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2062178) = 1062882 * k + 1031089 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1031089) = 1594323 * k + 1546634 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15987 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (15987 + 16384 * k)) = 177147 * k + 172865 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (15987 + 16384 * k)) - 1) = 177147 * k + 172865 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15987 + 16384 * k) = 37748736 * k + 36836146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36836146) = 18874368 * k + 18418073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18418073) = 28311552 * k + 27627110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27627110) = 14155776 * k + 13813555 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13813555) = 21233664 * k + 20720333 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20720333) = 31850496 * k + 31080500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31080500) = 15925248 * k + 15540250 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15540250) = 7962624 * k + 7770125 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7770125) = 11943936 * k + 11655188 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11655188) = 5971968 * k + 5827594 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5827594) = 2985984 * k + 2913797 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2913797) = 4478976 * k + 4370696 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 4370696) = 2239488 * k + 2185348 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2185348) = 1119744 * k + 1092674 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 1092674) = 559872 * k + 546337 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (559872 * k + 546337) = 839808 * k + 819506 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 819506) = 419904 * k + 409753 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 409753) = 629856 * k + 614630 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 614630) = 314928 * k + 307315 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 307315) = 472392 * k + 460973 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 460973) = 708588 * k + 691460 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 691460) = 354294 * k + 345730 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 345730) = 177147 * k + 172865 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (15987 + 16384 * k)) - 1 = 339738624 * k + 331525313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 331525313) = 509607936 * k + 497287970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 497287970) = 254803968 * k + 248643985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 248643985) = 382205952 * k + 372965978 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 372965978) = 191102976 * k + 186482989 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 186482989) = 286654464 * k + 279724484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 279724484) = 143327232 * k + 139862242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 139862242) = 71663616 * k + 69931121 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 69931121) = 107495424 * k + 104896682 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 104896682) = 53747712 * k + 52448341 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 52448341) = 80621568 * k + 78672512 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 78672512) = 40310784 * k + 39336256 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39336256) = 20155392 * k + 19668128 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19668128) = 10077696 * k + 9834064 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9834064) = 5038848 * k + 4917032 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4917032) = 2519424 * k + 2458516 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2458516) = 1259712 * k + 1229258 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1229258) = 629856 * k + 614629 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 614629) = 944784 * k + 921944 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 921944) = 472392 * k + 460972 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 460972) = 236196 * k + 230486 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 230486) = 118098 * k + 115243 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 115243) = 177147 * k + 172865 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_16099 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (16099 + 16384 * k)) = 531441 * k + 522227 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (16099 + 16384 * k)) - 1) = 531441 * k + 522227 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16099 + 16384 * k) = 37748736 * k + 37094194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37094194) = 18874368 * k + 18547097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18547097) = 28311552 * k + 27820646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27820646) = 14155776 * k + 13910323 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13910323) = 21233664 * k + 20865485 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20865485) = 31850496 * k + 31298228 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31298228) = 15925248 * k + 15649114 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15649114) = 7962624 * k + 7824557 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7824557) = 11943936 * k + 11736836 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11736836) = 5971968 * k + 5868418 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5868418) = 2985984 * k + 2934209 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2934209) = 4478976 * k + 4401314 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 4401314) = 2239488 * k + 2200657 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2200657) = 3359232 * k + 3300986 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3300986) = 1679616 * k + 1650493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1650493) = 2519424 * k + 2475740 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2475740) = 1259712 * k + 1237870 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1237870) = 629856 * k + 618935 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 618935) = 944784 * k + 928403 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 928403) = 1417176 * k + 1392605 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1392605) = 2125764 * k + 2088908 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2088908) = 1062882 * k + 1044454 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1044454) = 531441 * k + 522227 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (16099 + 16384 * k)) - 1 = 339738624 * k + 333847745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 333847745) = 509607936 * k + 500771618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 500771618) = 254803968 * k + 250385809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 250385809) = 382205952 * k + 375578714 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 375578714) = 191102976 * k + 187789357 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 187789357) = 286654464 * k + 281684036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 281684036) = 143327232 * k + 140842018 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 140842018) = 71663616 * k + 70421009 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 70421009) = 107495424 * k + 105631514 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 105631514) = 53747712 * k + 52815757 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 52815757) = 80621568 * k + 79223636 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 79223636) = 40310784 * k + 39611818 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39611818) = 20155392 * k + 19805909 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19805909) = 30233088 * k + 29708864 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29708864) = 15116544 * k + 14854432 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14854432) = 7558272 * k + 7427216 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7427216) = 3779136 * k + 3713608 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3713608) = 1889568 * k + 1856804 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1856804) = 944784 * k + 928402 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 928402) = 472392 * k + 464201 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 464201) = 708588 * k + 696302 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 696302) = 354294 * k + 348151 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 348151) = 531441 * k + 522227 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_16157 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (16157 + 16384 * k)) = 531441 * k + 524108 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (16157 + 16384 * k)) - 1) = 531441 * k + 524108 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16157 + 16384 * k) = 37748736 * k + 37227826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37227826) = 18874368 * k + 18613913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18613913) = 28311552 * k + 27920870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27920870) = 14155776 * k + 13960435 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13960435) = 21233664 * k + 20940653 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20940653) = 31850496 * k + 31410980 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31410980) = 15925248 * k + 15705490 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 15705490) = 7962624 * k + 7852745 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 7852745) = 11943936 * k + 11779118 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11779118) = 5971968 * k + 5889559 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5889559) = 8957952 * k + 8834339 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8834339) = 13436928 * k + 13251509 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 13251509) = 20155392 * k + 19877264 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19877264) = 10077696 * k + 9938632 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9938632) = 5038848 * k + 4969316 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4969316) = 2519424 * k + 2484658 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2484658) = 1259712 * k + 1242329 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1242329) = 1889568 * k + 1863494 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1863494) = 944784 * k + 931747 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 931747) = 1417176 * k + 1397621 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1397621) = 2125764 * k + 2096432 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2096432) = 1062882 * k + 1048216 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1048216) = 531441 * k + 524108 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (16157 + 16384 * k)) - 1 = 339738624 * k + 335050433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 335050433) = 509607936 * k + 502575650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 502575650) = 254803968 * k + 251287825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 251287825) = 382205952 * k + 376931738 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 376931738) = 191102976 * k + 188465869 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 188465869) = 286654464 * k + 282698804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 282698804) = 143327232 * k + 141349402 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 141349402) = 71663616 * k + 70674701 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 70674701) = 107495424 * k + 106012052 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 106012052) = 53747712 * k + 53006026 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 53006026) = 26873856 * k + 26503013 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 26503013) = 40310784 * k + 39754520 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39754520) = 20155392 * k + 19877260 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19877260) = 10077696 * k + 9938630 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9938630) = 5038848 * k + 4969315 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4969315) = 7558272 * k + 7453973 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7453973) = 11337408 * k + 11180960 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 11180960) = 5668704 * k + 5590480 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5590480) = 2834352 * k + 2795240 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2795240) = 1417176 * k + 1397620 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1397620) = 708588 * k + 698810 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 698810) = 354294 * k + 349405 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 349405) = 531441 * k + 524108 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet23_61 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (61 + 32768 * k)) = 4782969 * k + 9038 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (61 + 32768 * k)) - 1) = 4782969 * k + 9038 := by
  constructor
  · have arg_eq : 2098 + 2304 * (61 + 32768 * k) = 75497472 * k + 142642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 142642) = 37748736 * k + 71321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 71321) = 56623104 * k + 106982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 106982) = 28311552 * k + 53491 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 53491) = 42467328 * k + 80237 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 80237) = 63700992 * k + 120356 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 120356) = 31850496 * k + 60178 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 60178) = 15925248 * k + 30089 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 30089) = 23887872 * k + 45134 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 45134) = 11943936 * k + 22567 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 22567) = 17915904 * k + 33851 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 33851) = 26873856 * k + 50777 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 50777) = 40310784 * k + 76166 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 76166) = 20155392 * k + 38083 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 38083) = 30233088 * k + 57125 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 57125) = 45349632 * k + 85688 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 85688) = 22674816 * k + 42844 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 42844) = 11337408 * k + 21422 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 21422) = 5668704 * k + 10711 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 10711) = 8503056 * k + 16067 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 16067) = 12754584 * k + 24101 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 24101) = 19131876 * k + 36152 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 36152) = 9565938 * k + 18076 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 18076) = 4782969 * k + 9038 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (61 + 32768 * k)) - 1 = 679477248 * k + 1283777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 1283777) = 1019215872 * k + 1925666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 1925666) = 509607936 * k + 962833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 962833) = 764411904 * k + 1444250 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 1444250) = 382205952 * k + 722125 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 722125) = 573308928 * k + 1083188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 1083188) = 286654464 * k + 541594 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 541594) = 143327232 * k + 270797 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 270797) = 214990848 * k + 406196 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 406196) = 107495424 * k + 203098 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 203098) = 53747712 * k + 101549 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 101549) = 80621568 * k + 152324 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 152324) = 40310784 * k + 76162 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 76162) = 20155392 * k + 38081 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 38081) = 30233088 * k + 57122 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 57122) = 15116544 * k + 28561 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 28561) = 22674816 * k + 42842 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 42842) = 11337408 * k + 21421 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 21421) = 17006112 * k + 32132 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 32132) = 8503056 * k + 16066 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 16066) = 4251528 * k + 8033 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 8033) = 6377292 * k + 12050 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 12050) = 3188646 * k + 6025 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 6025) = 4782969 * k + 9038 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_841 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (841 + 32768 * k)) = 531441 * k + 13655 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (841 + 32768 * k)) - 1) = 531441 * k + 13655 := by
  constructor
  · have arg_eq : 2098 + 2304 * (841 + 32768 * k) = 75497472 * k + 1939762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 1939762) = 37748736 * k + 969881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 969881) = 56623104 * k + 1454822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 1454822) = 28311552 * k + 727411 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 727411) = 42467328 * k + 1091117 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 1091117) = 63700992 * k + 1636676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 1636676) = 31850496 * k + 818338 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 818338) = 15925248 * k + 409169 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 409169) = 23887872 * k + 613754 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 613754) = 11943936 * k + 306877 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 306877) = 17915904 * k + 460316 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 460316) = 8957952 * k + 230158 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 230158) = 4478976 * k + 115079 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 115079) = 6718464 * k + 172619 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 172619) = 10077696 * k + 258929 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 258929) = 15116544 * k + 388394 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 388394) = 7558272 * k + 194197 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 194197) = 11337408 * k + 291296 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 291296) = 5668704 * k + 145648 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 145648) = 2834352 * k + 72824 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 72824) = 1417176 * k + 36412 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 36412) = 708588 * k + 18206 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 18206) = 354294 * k + 9103 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 9103) = 531441 * k + 13655 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (841 + 32768 * k)) - 1 = 679477248 * k + 17457857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 17457857) = 1019215872 * k + 26186786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 26186786) = 509607936 * k + 13093393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 13093393) = 764411904 * k + 19640090 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 19640090) = 382205952 * k + 9820045 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 9820045) = 573308928 * k + 14730068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 14730068) = 286654464 * k + 7365034 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 7365034) = 143327232 * k + 3682517 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 3682517) = 214990848 * k + 5523776 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 5523776) = 107495424 * k + 2761888 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 2761888) = 53747712 * k + 1380944 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 1380944) = 26873856 * k + 690472 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 690472) = 13436928 * k + 345236 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 345236) = 6718464 * k + 172618 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 172618) = 3359232 * k + 86309 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 86309) = 5038848 * k + 129464 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 129464) = 2519424 * k + 64732 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 64732) = 1259712 * k + 32366 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 32366) = 629856 * k + 16183 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 16183) = 944784 * k + 24275 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 24275) = 1417176 * k + 36413 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 36413) = 2125764 * k + 54620 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 54620) = 1062882 * k + 27310 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 27310) = 531441 * k + 13655 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_977 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (977 + 32768 * k)) = 4782969 * k + 142742 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (977 + 32768 * k)) - 1) = 4782969 * k + 142742 := by
  constructor
  · have arg_eq : 2098 + 2304 * (977 + 32768 * k) = 75497472 * k + 2253106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 2253106) = 37748736 * k + 1126553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 1126553) = 56623104 * k + 1689830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 1689830) = 28311552 * k + 844915 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 844915) = 42467328 * k + 1267373 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 1267373) = 63700992 * k + 1901060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 1901060) = 31850496 * k + 950530 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 950530) = 15925248 * k + 475265 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 475265) = 23887872 * k + 712898 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 712898) = 11943936 * k + 356449 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 356449) = 17915904 * k + 534674 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 534674) = 8957952 * k + 267337 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 267337) = 13436928 * k + 401006 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 401006) = 6718464 * k + 200503 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 200503) = 10077696 * k + 300755 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 300755) = 15116544 * k + 451133 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 451133) = 22674816 * k + 676700 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 676700) = 11337408 * k + 338350 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 338350) = 5668704 * k + 169175 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 169175) = 8503056 * k + 253763 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 253763) = 12754584 * k + 380645 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 380645) = 19131876 * k + 570968 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 570968) = 9565938 * k + 285484 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 285484) = 4782969 * k + 142742 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (977 + 32768 * k)) - 1 = 679477248 * k + 20277953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 20277953) = 1019215872 * k + 30416930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 30416930) = 509607936 * k + 15208465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 15208465) = 764411904 * k + 22812698 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 22812698) = 382205952 * k + 11406349 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 11406349) = 573308928 * k + 17109524 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 17109524) = 286654464 * k + 8554762 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 8554762) = 143327232 * k + 4277381 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 4277381) = 214990848 * k + 6416072 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 6416072) = 107495424 * k + 3208036 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 3208036) = 53747712 * k + 1604018 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 1604018) = 26873856 * k + 802009 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 802009) = 40310784 * k + 1203014 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 1203014) = 20155392 * k + 601507 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 601507) = 30233088 * k + 902261 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 902261) = 45349632 * k + 1353392 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 1353392) = 22674816 * k + 676696 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 676696) = 11337408 * k + 338348 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 338348) = 5668704 * k + 169174 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 169174) = 2834352 * k + 84587 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 84587) = 4251528 * k + 126881 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 126881) = 6377292 * k + 190322 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 190322) = 3188646 * k + 95161 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 95161) = 4782969 * k + 142742 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_1121 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (1121 + 32768 * k)) = 1594323 * k + 54587 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (1121 + 32768 * k)) - 1) = 1594323 * k + 54587 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1121 + 32768 * k) = 75497472 * k + 2584882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 2584882) = 37748736 * k + 1292441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 1292441) = 56623104 * k + 1938662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 1938662) = 28311552 * k + 969331 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 969331) = 42467328 * k + 1453997 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 1453997) = 63700992 * k + 2180996 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 2180996) = 31850496 * k + 1090498 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 1090498) = 15925248 * k + 545249 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 545249) = 23887872 * k + 817874 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 817874) = 11943936 * k + 408937 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 408937) = 17915904 * k + 613406 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 613406) = 8957952 * k + 306703 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 306703) = 13436928 * k + 460055 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 460055) = 20155392 * k + 690083 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 690083) = 30233088 * k + 1035125 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 1035125) = 45349632 * k + 1552688 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 1552688) = 22674816 * k + 776344 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 776344) = 11337408 * k + 388172 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 388172) = 5668704 * k + 194086 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 194086) = 2834352 * k + 97043 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 97043) = 4251528 * k + 145565 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 145565) = 6377292 * k + 218348 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 218348) = 3188646 * k + 109174 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 109174) = 1594323 * k + 54587 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (1121 + 32768 * k)) - 1 = 679477248 * k + 23263937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 23263937) = 1019215872 * k + 34895906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 34895906) = 509607936 * k + 17447953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 17447953) = 764411904 * k + 26171930 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 26171930) = 382205952 * k + 13085965 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 13085965) = 573308928 * k + 19628948 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 19628948) = 286654464 * k + 9814474 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 9814474) = 143327232 * k + 4907237 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 4907237) = 214990848 * k + 7360856 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 7360856) = 107495424 * k + 3680428 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 3680428) = 53747712 * k + 1840214 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 1840214) = 26873856 * k + 920107 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 920107) = 40310784 * k + 1380161 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 1380161) = 60466176 * k + 2070242 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 2070242) = 30233088 * k + 1035121 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 1035121) = 45349632 * k + 1552682 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 1552682) = 22674816 * k + 776341 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 776341) = 34012224 * k + 1164512 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 1164512) = 17006112 * k + 582256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 582256) = 8503056 * k + 291128 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 291128) = 4251528 * k + 145564 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 145564) = 2125764 * k + 72782 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 72782) = 1062882 * k + 36391 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 36391) = 1594323 * k + 54587 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_1169 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (1169 + 32768 * k)) = 4782969 * k + 170768 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (1169 + 32768 * k)) - 1) = 4782969 * k + 170768 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1169 + 32768 * k) = 75497472 * k + 2695474 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 2695474) = 37748736 * k + 1347737 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 1347737) = 56623104 * k + 2021606 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 2021606) = 28311552 * k + 1010803 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 1010803) = 42467328 * k + 1516205 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 1516205) = 63700992 * k + 2274308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 2274308) = 31850496 * k + 1137154 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 1137154) = 15925248 * k + 568577 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 568577) = 23887872 * k + 852866 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 852866) = 11943936 * k + 426433 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 426433) = 17915904 * k + 639650 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 639650) = 8957952 * k + 319825 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 319825) = 13436928 * k + 479738 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 479738) = 6718464 * k + 239869 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 239869) = 10077696 * k + 359804 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 359804) = 5038848 * k + 179902 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 179902) = 2519424 * k + 89951 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 89951) = 3779136 * k + 134927 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 134927) = 5668704 * k + 202391 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 202391) = 8503056 * k + 303587 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 303587) = 12754584 * k + 455381 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 455381) = 19131876 * k + 683072 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 683072) = 9565938 * k + 341536 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 341536) = 4782969 * k + 170768 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (1169 + 32768 * k)) - 1 = 679477248 * k + 24259265 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 24259265) = 1019215872 * k + 36388898 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 36388898) = 509607936 * k + 18194449 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 18194449) = 764411904 * k + 27291674 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 27291674) = 382205952 * k + 13645837 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 13645837) = 573308928 * k + 20468756 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 20468756) = 286654464 * k + 10234378 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 10234378) = 143327232 * k + 5117189 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 5117189) = 214990848 * k + 7675784 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 7675784) = 107495424 * k + 3837892 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 3837892) = 53747712 * k + 1918946 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 1918946) = 26873856 * k + 959473 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 959473) = 40310784 * k + 1439210 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 1439210) = 20155392 * k + 719605 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 719605) = 30233088 * k + 1079408 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 1079408) = 15116544 * k + 539704 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 539704) = 7558272 * k + 269852 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 269852) = 3779136 * k + 134926 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 134926) = 1889568 * k + 67463 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 67463) = 2834352 * k + 101195 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 101195) = 4251528 * k + 151793 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 151793) = 6377292 * k + 227690 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 227690) = 3188646 * k + 113845 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 113845) = 4782969 * k + 170768 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_1941 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (1941 + 32768 * k)) = 1594323 * k + 94484 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (1941 + 32768 * k)) - 1) = 1594323 * k + 94484 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1941 + 32768 * k) = 75497472 * k + 4474162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 4474162) = 37748736 * k + 2237081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 2237081) = 56623104 * k + 3355622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 3355622) = 28311552 * k + 1677811 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 1677811) = 42467328 * k + 2516717 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 2516717) = 63700992 * k + 3775076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 3775076) = 31850496 * k + 1887538 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 1887538) = 15925248 * k + 943769 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 943769) = 23887872 * k + 1415654 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 1415654) = 11943936 * k + 707827 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 707827) = 17915904 * k + 1061741 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 1061741) = 26873856 * k + 1592612 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 1592612) = 13436928 * k + 796306 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 796306) = 6718464 * k + 398153 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 398153) = 10077696 * k + 597230 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 597230) = 5038848 * k + 298615 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 298615) = 7558272 * k + 447923 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 447923) = 11337408 * k + 671885 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 671885) = 17006112 * k + 1007828 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 1007828) = 8503056 * k + 503914 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 503914) = 4251528 * k + 251957 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 251957) = 6377292 * k + 377936 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 377936) = 3188646 * k + 188968 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 188968) = 1594323 * k + 94484 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (1941 + 32768 * k)) - 1 = 679477248 * k + 40267457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 40267457) = 1019215872 * k + 60401186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 60401186) = 509607936 * k + 30200593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 30200593) = 764411904 * k + 45300890 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 45300890) = 382205952 * k + 22650445 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 22650445) = 573308928 * k + 33975668 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 33975668) = 286654464 * k + 16987834 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 16987834) = 143327232 * k + 8493917 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 8493917) = 214990848 * k + 12740876 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 12740876) = 107495424 * k + 6370438 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 6370438) = 53747712 * k + 3185219 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 3185219) = 80621568 * k + 4777829 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 4777829) = 120932352 * k + 7166744 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 7166744) = 60466176 * k + 3583372 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 3583372) = 30233088 * k + 1791686 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 1791686) = 15116544 * k + 895843 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 895843) = 22674816 * k + 1343765 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 1343765) = 34012224 * k + 2015648 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 2015648) = 17006112 * k + 1007824 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 1007824) = 8503056 * k + 503912 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 503912) = 4251528 * k + 251956 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 251956) = 2125764 * k + 125978 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 125978) = 1062882 * k + 62989 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 62989) = 1594323 * k + 94484 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_2197 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (2197 + 32768 * k)) = 1594323 * k + 106940 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (2197 + 32768 * k)) - 1) = 1594323 * k + 106940 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2197 + 32768 * k) = 75497472 * k + 5063986 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 5063986) = 37748736 * k + 2531993 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 2531993) = 56623104 * k + 3797990 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 3797990) = 28311552 * k + 1898995 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 1898995) = 42467328 * k + 2848493 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 2848493) = 63700992 * k + 4272740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 4272740) = 31850496 * k + 2136370 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 2136370) = 15925248 * k + 1068185 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1068185) = 23887872 * k + 1602278 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 1602278) = 11943936 * k + 801139 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 801139) = 17915904 * k + 1201709 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 1201709) = 26873856 * k + 1802564 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 1802564) = 13436928 * k + 901282 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 901282) = 6718464 * k + 450641 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 450641) = 10077696 * k + 675962 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 675962) = 5038848 * k + 337981 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 337981) = 7558272 * k + 506972 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 506972) = 3779136 * k + 253486 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 253486) = 1889568 * k + 126743 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 126743) = 2834352 * k + 190115 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 190115) = 4251528 * k + 285173 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 285173) = 6377292 * k + 427760 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 427760) = 3188646 * k + 213880 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 213880) = 1594323 * k + 106940 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (2197 + 32768 * k)) - 1 = 679477248 * k + 45575873 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 45575873) = 1019215872 * k + 68363810 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 68363810) = 509607936 * k + 34181905 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 34181905) = 764411904 * k + 51272858 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 51272858) = 382205952 * k + 25636429 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 25636429) = 573308928 * k + 38454644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 38454644) = 286654464 * k + 19227322 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 19227322) = 143327232 * k + 9613661 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 9613661) = 214990848 * k + 14420492 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 14420492) = 107495424 * k + 7210246 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 7210246) = 53747712 * k + 3605123 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 3605123) = 80621568 * k + 5407685 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 5407685) = 120932352 * k + 8111528 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 8111528) = 60466176 * k + 4055764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 4055764) = 30233088 * k + 2027882 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 2027882) = 15116544 * k + 1013941 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1013941) = 22674816 * k + 1520912 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 1520912) = 11337408 * k + 760456 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 760456) = 5668704 * k + 380228 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 380228) = 2834352 * k + 190114 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 190114) = 1417176 * k + 95057 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 95057) = 2125764 * k + 142586 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 142586) = 1062882 * k + 71293 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 71293) = 1594323 * k + 106940 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_2417 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (2417 + 32768 * k)) = 531441 * k + 39215 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (2417 + 32768 * k)) - 1) = 531441 * k + 39215 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2417 + 32768 * k) = 75497472 * k + 5570866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 5570866) = 37748736 * k + 2785433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 2785433) = 56623104 * k + 4178150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 4178150) = 28311552 * k + 2089075 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 2089075) = 42467328 * k + 3133613 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 3133613) = 63700992 * k + 4700420 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 4700420) = 31850496 * k + 2350210 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 2350210) = 15925248 * k + 1175105 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1175105) = 23887872 * k + 1762658 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 1762658) = 11943936 * k + 881329 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 881329) = 17915904 * k + 1321994 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 1321994) = 8957952 * k + 660997 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 660997) = 13436928 * k + 991496 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 991496) = 6718464 * k + 495748 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 495748) = 3359232 * k + 247874 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 247874) = 1679616 * k + 123937 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 123937) = 2519424 * k + 185906 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 185906) = 1259712 * k + 92953 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 92953) = 1889568 * k + 139430 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 139430) = 944784 * k + 69715 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 69715) = 1417176 * k + 104573 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 104573) = 2125764 * k + 156860 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 156860) = 1062882 * k + 78430 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 78430) = 531441 * k + 39215 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (2417 + 32768 * k)) - 1 = 679477248 * k + 50137793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 50137793) = 1019215872 * k + 75206690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 75206690) = 509607936 * k + 37603345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 37603345) = 764411904 * k + 56405018 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 56405018) = 382205952 * k + 28202509 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 28202509) = 573308928 * k + 42303764 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 42303764) = 286654464 * k + 21151882 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 21151882) = 143327232 * k + 10575941 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 10575941) = 214990848 * k + 15863912 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 15863912) = 107495424 * k + 7931956 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 7931956) = 53747712 * k + 3965978 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 3965978) = 26873856 * k + 1982989 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 1982989) = 40310784 * k + 2974484 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 2974484) = 20155392 * k + 1487242 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 1487242) = 10077696 * k + 743621 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 743621) = 15116544 * k + 1115432 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1115432) = 7558272 * k + 557716 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 557716) = 3779136 * k + 278858 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 278858) = 1889568 * k + 139429 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 139429) = 2834352 * k + 209144 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 209144) = 1417176 * k + 104572 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 104572) = 708588 * k + 52286 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 52286) = 354294 * k + 26143 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 26143) = 531441 * k + 39215 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_2718 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (2718 + 32768 * k)) = 4782969 * k + 396866 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (2718 + 32768 * k)) - 1) = 4782969 * k + 396866 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2718 + 32768 * k) = 75497472 * k + 6264370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 6264370) = 37748736 * k + 3132185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 3132185) = 56623104 * k + 4698278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 4698278) = 28311552 * k + 2349139 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 2349139) = 42467328 * k + 3523709 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 3523709) = 63700992 * k + 5285564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 5285564) = 31850496 * k + 2642782 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 2642782) = 15925248 * k + 1321391 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1321391) = 23887872 * k + 1982087 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 1982087) = 35831808 * k + 2973131 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 2973131) = 53747712 * k + 4459697 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 4459697) = 80621568 * k + 6689546 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 6689546) = 40310784 * k + 3344773 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 3344773) = 60466176 * k + 5017160 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 5017160) = 30233088 * k + 2508580 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 2508580) = 15116544 * k + 1254290 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1254290) = 7558272 * k + 627145 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 627145) = 11337408 * k + 940718 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 940718) = 5668704 * k + 470359 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 470359) = 8503056 * k + 705539 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 705539) = 12754584 * k + 1058309 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 1058309) = 19131876 * k + 1587464 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 1587464) = 9565938 * k + 793732 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 793732) = 4782969 * k + 396866 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (2718 + 32768 * k)) - 1 = 679477248 * k + 56379329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 56379329) = 1019215872 * k + 84568994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 84568994) = 509607936 * k + 42284497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 42284497) = 764411904 * k + 63426746 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 63426746) = 382205952 * k + 31713373 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 31713373) = 573308928 * k + 47570060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 47570060) = 286654464 * k + 23785030 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 23785030) = 143327232 * k + 11892515 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 11892515) = 214990848 * k + 17838773 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 17838773) = 322486272 * k + 26758160 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 26758160) = 161243136 * k + 13379080 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 13379080) = 80621568 * k + 6689540 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 6689540) = 40310784 * k + 3344770 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 3344770) = 20155392 * k + 1672385 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 1672385) = 30233088 * k + 2508578 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 2508578) = 15116544 * k + 1254289 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1254289) = 22674816 * k + 1881434 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 1881434) = 11337408 * k + 940717 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 940717) = 17006112 * k + 1411076 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 1411076) = 8503056 * k + 705538 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 705538) = 4251528 * k + 352769 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 352769) = 6377292 * k + 529154 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 529154) = 3188646 * k + 264577 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 264577) = 4782969 * k + 396866 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_2750 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (2750 + 32768 * k)) = 4782969 * k + 401537 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (2750 + 32768 * k)) - 1) = 4782969 * k + 401537 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2750 + 32768 * k) = 75497472 * k + 6338098 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 6338098) = 37748736 * k + 3169049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 3169049) = 56623104 * k + 4753574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 4753574) = 28311552 * k + 2376787 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 2376787) = 42467328 * k + 3565181 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 3565181) = 63700992 * k + 5347772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 5347772) = 31850496 * k + 2673886 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 2673886) = 15925248 * k + 1336943 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1336943) = 23887872 * k + 2005415 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2005415) = 35831808 * k + 3008123 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 3008123) = 53747712 * k + 4512185 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 4512185) = 80621568 * k + 6768278 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 6768278) = 40310784 * k + 3384139 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 3384139) = 60466176 * k + 5076209 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 5076209) = 90699264 * k + 7614314 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 7614314) = 45349632 * k + 3807157 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 3807157) = 68024448 * k + 5710736 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 5710736) = 34012224 * k + 2855368 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 2855368) = 17006112 * k + 1427684 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 1427684) = 8503056 * k + 713842 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 713842) = 4251528 * k + 356921 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 356921) = 6377292 * k + 535382 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 535382) = 3188646 * k + 267691 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 267691) = 4782969 * k + 401537 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (2750 + 32768 * k)) - 1 = 679477248 * k + 57042881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 57042881) = 1019215872 * k + 85564322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 85564322) = 509607936 * k + 42782161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 42782161) = 764411904 * k + 64173242 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 64173242) = 382205952 * k + 32086621 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 32086621) = 573308928 * k + 48129932 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 48129932) = 286654464 * k + 24064966 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 24064966) = 143327232 * k + 12032483 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 12032483) = 214990848 * k + 18048725 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 18048725) = 322486272 * k + 27073088 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 27073088) = 161243136 * k + 13536544 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 13536544) = 80621568 * k + 6768272 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 6768272) = 40310784 * k + 3384136 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 3384136) = 20155392 * k + 1692068 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 1692068) = 10077696 * k + 846034 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 846034) = 5038848 * k + 423017 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 423017) = 7558272 * k + 634526 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 634526) = 3779136 * k + 317263 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 317263) = 5668704 * k + 475895 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 475895) = 8503056 * k + 713843 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 713843) = 12754584 * k + 1070765 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 1070765) = 19131876 * k + 1606148 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 1606148) = 9565938 * k + 803074 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 803074) = 4782969 * k + 401537 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_2778 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (2778 + 32768 * k)) = 1594323 * k + 135209 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (2778 + 32768 * k)) - 1) = 1594323 * k + 135209 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2778 + 32768 * k) = 75497472 * k + 6402610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 6402610) = 37748736 * k + 3201305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 3201305) = 56623104 * k + 4801958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 4801958) = 28311552 * k + 2400979 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 2400979) = 42467328 * k + 3601469 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 3601469) = 63700992 * k + 5402204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 5402204) = 31850496 * k + 2701102 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 2701102) = 15925248 * k + 1350551 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1350551) = 23887872 * k + 2025827 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2025827) = 35831808 * k + 3038741 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 3038741) = 53747712 * k + 4558112 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 4558112) = 26873856 * k + 2279056 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 2279056) = 13436928 * k + 1139528 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1139528) = 6718464 * k + 569764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 569764) = 3359232 * k + 284882 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 284882) = 1679616 * k + 142441 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 142441) = 2519424 * k + 213662 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 213662) = 1259712 * k + 106831 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 106831) = 1889568 * k + 160247 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 160247) = 2834352 * k + 240371 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 240371) = 4251528 * k + 360557 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 360557) = 6377292 * k + 540836 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 540836) = 3188646 * k + 270418 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 270418) = 1594323 * k + 135209 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (2778 + 32768 * k)) - 1 = 679477248 * k + 57623489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 57623489) = 1019215872 * k + 86435234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 86435234) = 509607936 * k + 43217617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 43217617) = 764411904 * k + 64826426 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 64826426) = 382205952 * k + 32413213 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 32413213) = 573308928 * k + 48619820 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 48619820) = 286654464 * k + 24309910 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 24309910) = 143327232 * k + 12154955 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 12154955) = 214990848 * k + 18232433 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 18232433) = 322486272 * k + 27348650 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 27348650) = 161243136 * k + 13674325 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 13674325) = 241864704 * k + 20511488 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 20511488) = 120932352 * k + 10255744 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 10255744) = 60466176 * k + 5127872 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 5127872) = 30233088 * k + 2563936 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 2563936) = 15116544 * k + 1281968 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1281968) = 7558272 * k + 640984 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 640984) = 3779136 * k + 320492 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 320492) = 1889568 * k + 160246 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 160246) = 944784 * k + 80123 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 80123) = 1417176 * k + 120185 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 120185) = 2125764 * k + 180278 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 180278) = 1062882 * k + 90139 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 90139) = 1594323 * k + 135209 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard10
