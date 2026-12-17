import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard6 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard6

open CollatzConjecture.QBDirectMeeting

theorem meet22_3358 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (3358 + 16384 * k)) = 14348907 * k + 2941697 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (3358 + 16384 * k)) - 1) = 14348907 * k + 2941697 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3358 + 16384 * k) = 37748736 * k + 7738930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7738930) = 18874368 * k + 3869465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3869465) = 28311552 * k + 5804198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5804198) = 14155776 * k + 2902099 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2902099) = 21233664 * k + 4353149 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4353149) = 31850496 * k + 6529724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6529724) = 15925248 * k + 3264862 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3264862) = 7962624 * k + 1632431 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1632431) = 11943936 * k + 2448647 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2448647) = 17915904 * k + 3672971 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3672971) = 26873856 * k + 5509457 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 5509457) = 40310784 * k + 8264186 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8264186) = 20155392 * k + 4132093 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4132093) = 30233088 * k + 6198140 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6198140) = 15116544 * k + 3099070 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3099070) = 7558272 * k + 1549535 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1549535) = 11337408 * k + 2324303 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2324303) = 17006112 * k + 3486455 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3486455) = 25509168 * k + 5229683 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5229683) = 38263752 * k + 7844525 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 7844525) = 57395628 * k + 11766788 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 11766788) = 28697814 * k + 5883394 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 5883394) = 14348907 * k + 2941697 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (3358 + 16384 * k)) - 1 = 339738624 * k + 69650369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 69650369) = 509607936 * k + 104475554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 104475554) = 254803968 * k + 52237777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 52237777) = 382205952 * k + 78356666 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 78356666) = 191102976 * k + 39178333 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 39178333) = 286654464 * k + 58767500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 58767500) = 143327232 * k + 29383750 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 29383750) = 71663616 * k + 14691875 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 14691875) = 107495424 * k + 22037813 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 22037813) = 161243136 * k + 33056720 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 33056720) = 80621568 * k + 16528360 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 16528360) = 40310784 * k + 8264180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8264180) = 20155392 * k + 4132090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4132090) = 10077696 * k + 2066045 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2066045) = 15116544 * k + 3099068 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3099068) = 7558272 * k + 1549534 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1549534) = 3779136 * k + 774767 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 774767) = 5668704 * k + 1162151 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1162151) = 8503056 * k + 1743227 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1743227) = 12754584 * k + 2614841 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2614841) = 19131876 * k + 3922262 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3922262) = 9565938 * k + 1961131 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1961131) = 14348907 * k + 2941697 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3596 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (3596 + 16384 * k)) = 177147 * k + 38891 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (3596 + 16384 * k)) - 1) = 177147 * k + 38891 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3596 + 16384 * k) = 37748736 * k + 8287282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8287282) = 18874368 * k + 4143641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4143641) = 28311552 * k + 6215462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6215462) = 14155776 * k + 3107731 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3107731) = 21233664 * k + 4661597 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4661597) = 31850496 * k + 6992396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6992396) = 15925248 * k + 3496198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3496198) = 7962624 * k + 1748099 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1748099) = 11943936 * k + 2622149 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2622149) = 17915904 * k + 3933224 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3933224) = 8957952 * k + 1966612 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1966612) = 4478976 * k + 983306 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 983306) = 2239488 * k + 491653 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 491653) = 3359232 * k + 737480 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 737480) = 1679616 * k + 368740 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 368740) = 839808 * k + 184370 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 184370) = 419904 * k + 92185 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 92185) = 629856 * k + 138278 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 138278) = 314928 * k + 69139 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 69139) = 472392 * k + 103709 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 103709) = 708588 * k + 155564 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 155564) = 354294 * k + 77782 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 77782) = 177147 * k + 38891 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (3596 + 16384 * k)) - 1 = 339738624 * k + 74585537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 74585537) = 509607936 * k + 111878306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 111878306) = 254803968 * k + 55939153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 55939153) = 382205952 * k + 83908730 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 83908730) = 191102976 * k + 41954365 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 41954365) = 286654464 * k + 62931548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 62931548) = 143327232 * k + 31465774 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 31465774) = 71663616 * k + 15732887 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 15732887) = 107495424 * k + 23599331 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 23599331) = 161243136 * k + 35398997 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 35398997) = 241864704 * k + 53098496 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 53098496) = 120932352 * k + 26549248 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 26549248) = 60466176 * k + 13274624 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 13274624) = 30233088 * k + 6637312 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6637312) = 15116544 * k + 3318656 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3318656) = 7558272 * k + 1659328 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1659328) = 3779136 * k + 829664 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 829664) = 1889568 * k + 414832 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 414832) = 944784 * k + 207416 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 207416) = 472392 * k + 103708 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 103708) = 236196 * k + 51854 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 51854) = 118098 * k + 25927 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 25927) = 177147 * k + 38891 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3857 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (3857 + 16384 * k)) = 531441 * k + 125138 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (3857 + 16384 * k)) - 1) = 531441 * k + 125138 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3857 + 16384 * k) = 37748736 * k + 8888626 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8888626) = 18874368 * k + 4444313 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4444313) = 28311552 * k + 6666470 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6666470) = 14155776 * k + 3333235 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3333235) = 21233664 * k + 4999853 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4999853) = 31850496 * k + 7499780 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7499780) = 15925248 * k + 3749890 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3749890) = 7962624 * k + 1874945 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1874945) = 11943936 * k + 2812418 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2812418) = 5971968 * k + 1406209 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1406209) = 8957952 * k + 2109314 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2109314) = 4478976 * k + 1054657 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1054657) = 6718464 * k + 1581986 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1581986) = 3359232 * k + 790993 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 790993) = 5038848 * k + 1186490 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1186490) = 2519424 * k + 593245 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 593245) = 3779136 * k + 889868 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 889868) = 1889568 * k + 444934 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 444934) = 944784 * k + 222467 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 222467) = 1417176 * k + 333701 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 333701) = 2125764 * k + 500552 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 500552) = 1062882 * k + 250276 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 250276) = 531441 * k + 125138 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (3857 + 16384 * k)) - 1 = 339738624 * k + 79997633 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 79997633) = 509607936 * k + 119996450 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 119996450) = 254803968 * k + 59998225 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 59998225) = 382205952 * k + 89997338 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 89997338) = 191102976 * k + 44998669 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 44998669) = 286654464 * k + 67498004 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 67498004) = 143327232 * k + 33749002 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 33749002) = 71663616 * k + 16874501 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 16874501) = 107495424 * k + 25311752 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 25311752) = 53747712 * k + 12655876 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 12655876) = 26873856 * k + 6327938 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6327938) = 13436928 * k + 3163969 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3163969) = 20155392 * k + 4745954 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4745954) = 10077696 * k + 2372977 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2372977) = 15116544 * k + 3559466 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3559466) = 7558272 * k + 1779733 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1779733) = 11337408 * k + 2669600 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2669600) = 5668704 * k + 1334800 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1334800) = 2834352 * k + 667400 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 667400) = 1417176 * k + 333700 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 333700) = 708588 * k + 166850 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 166850) = 354294 * k + 83425 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 83425) = 531441 * k + 125138 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3929 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (3929 + 16384 * k)) = 1594323 * k + 382421 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (3929 + 16384 * k)) - 1) = 1594323 * k + 382421 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3929 + 16384 * k) = 37748736 * k + 9054514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9054514) = 18874368 * k + 4527257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4527257) = 28311552 * k + 6790886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6790886) = 14155776 * k + 3395443 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3395443) = 21233664 * k + 5093165 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5093165) = 31850496 * k + 7639748 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7639748) = 15925248 * k + 3819874 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3819874) = 7962624 * k + 1909937 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1909937) = 11943936 * k + 2864906 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2864906) = 5971968 * k + 1432453 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1432453) = 8957952 * k + 2148680 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2148680) = 4478976 * k + 1074340 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1074340) = 2239488 * k + 537170 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 537170) = 1119744 * k + 268585 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 268585) = 1679616 * k + 402878 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 402878) = 839808 * k + 201439 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 201439) = 1259712 * k + 302159 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 302159) = 1889568 * k + 453239 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 453239) = 2834352 * k + 679859 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 679859) = 4251528 * k + 1019789 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1019789) = 6377292 * k + 1529684 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1529684) = 3188646 * k + 764842 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 764842) = 1594323 * k + 382421 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (3929 + 16384 * k)) - 1 = 339738624 * k + 81490625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 81490625) = 509607936 * k + 122235938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 122235938) = 254803968 * k + 61117969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 61117969) = 382205952 * k + 91676954 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 91676954) = 191102976 * k + 45838477 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 45838477) = 286654464 * k + 68757716 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 68757716) = 143327232 * k + 34378858 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 34378858) = 71663616 * k + 17189429 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 17189429) = 107495424 * k + 25784144 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 25784144) = 53747712 * k + 12892072 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 12892072) = 26873856 * k + 6446036 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6446036) = 13436928 * k + 3223018 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3223018) = 6718464 * k + 1611509 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1611509) = 10077696 * k + 2417264 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2417264) = 5038848 * k + 1208632 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1208632) = 2519424 * k + 604316 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 604316) = 1259712 * k + 302158 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 302158) = 629856 * k + 151079 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 151079) = 944784 * k + 226619 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 226619) = 1417176 * k + 339929 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 339929) = 2125764 * k + 509894 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 509894) = 1062882 * k + 254947 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 254947) = 1594323 * k + 382421 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4109 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (4109 + 16384 * k)) = 1594323 * k + 399935 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (4109 + 16384 * k)) - 1) = 1594323 * k + 399935 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4109 + 16384 * k) = 37748736 * k + 9469234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9469234) = 18874368 * k + 4734617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4734617) = 28311552 * k + 7101926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7101926) = 14155776 * k + 3550963 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3550963) = 21233664 * k + 5326445 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5326445) = 31850496 * k + 7989668 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7989668) = 15925248 * k + 3994834 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3994834) = 7962624 * k + 1997417 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1997417) = 11943936 * k + 2996126 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2996126) = 5971968 * k + 1498063 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1498063) = 8957952 * k + 2247095 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2247095) = 13436928 * k + 3370643 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3370643) = 20155392 * k + 5055965 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5055965) = 30233088 * k + 7583948 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7583948) = 15116544 * k + 3791974 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3791974) = 7558272 * k + 1895987 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1895987) = 11337408 * k + 2843981 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2843981) = 17006112 * k + 4265972 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4265972) = 8503056 * k + 2132986 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2132986) = 4251528 * k + 1066493 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1066493) = 6377292 * k + 1599740 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1599740) = 3188646 * k + 799870 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 799870) = 1594323 * k + 399935 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (4109 + 16384 * k)) - 1 = 339738624 * k + 85223105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 85223105) = 509607936 * k + 127834658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 127834658) = 254803968 * k + 63917329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 63917329) = 382205952 * k + 95875994 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 95875994) = 191102976 * k + 47937997 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 47937997) = 286654464 * k + 71906996 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 71906996) = 143327232 * k + 35953498 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 35953498) = 71663616 * k + 17976749 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 17976749) = 107495424 * k + 26965124 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 26965124) = 53747712 * k + 13482562 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 13482562) = 26873856 * k + 6741281 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6741281) = 40310784 * k + 10111922 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10111922) = 20155392 * k + 5055961 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5055961) = 30233088 * k + 7583942 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7583942) = 15116544 * k + 3791971 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3791971) = 22674816 * k + 5687957 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5687957) = 34012224 * k + 8531936 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8531936) = 17006112 * k + 4265968 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4265968) = 8503056 * k + 2132984 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2132984) = 4251528 * k + 1066492 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1066492) = 2125764 * k + 533246 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 533246) = 1062882 * k + 266623 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 266623) = 1594323 * k + 399935 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4157 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (4157 + 16384 * k)) = 1594323 * k + 404606 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (4157 + 16384 * k)) - 1) = 1594323 * k + 404606 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4157 + 16384 * k) = 37748736 * k + 9579826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9579826) = 18874368 * k + 4789913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4789913) = 28311552 * k + 7184870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7184870) = 14155776 * k + 3592435 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3592435) = 21233664 * k + 5388653 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5388653) = 31850496 * k + 8082980 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8082980) = 15925248 * k + 4041490 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 4041490) = 7962624 * k + 2020745 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2020745) = 11943936 * k + 3031118 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3031118) = 5971968 * k + 1515559 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1515559) = 8957952 * k + 2273339 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2273339) = 13436928 * k + 3410009 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3410009) = 20155392 * k + 5115014 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5115014) = 10077696 * k + 2557507 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2557507) = 15116544 * k + 3836261 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3836261) = 22674816 * k + 5754392 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5754392) = 11337408 * k + 2877196 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2877196) = 5668704 * k + 1438598 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1438598) = 2834352 * k + 719299 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 719299) = 4251528 * k + 1078949 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1078949) = 6377292 * k + 1618424 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1618424) = 3188646 * k + 809212 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 809212) = 1594323 * k + 404606 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (4157 + 16384 * k)) - 1 = 339738624 * k + 86218433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 86218433) = 509607936 * k + 129327650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 129327650) = 254803968 * k + 64663825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 64663825) = 382205952 * k + 96995738 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 96995738) = 191102976 * k + 48497869 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 48497869) = 286654464 * k + 72746804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 72746804) = 143327232 * k + 36373402 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 36373402) = 71663616 * k + 18186701 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 18186701) = 107495424 * k + 27280052 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 27280052) = 53747712 * k + 13640026 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 13640026) = 26873856 * k + 6820013 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6820013) = 40310784 * k + 10230020 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10230020) = 20155392 * k + 5115010 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5115010) = 10077696 * k + 2557505 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2557505) = 15116544 * k + 3836258 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3836258) = 7558272 * k + 1918129 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1918129) = 11337408 * k + 2877194 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2877194) = 5668704 * k + 1438597 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1438597) = 8503056 * k + 2157896 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2157896) = 4251528 * k + 1078948 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1078948) = 2125764 * k + 539474 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 539474) = 1062882 * k + 269737 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 269737) = 1594323 * k + 404606 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4237 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (4237 + 16384 * k)) = 1594323 * k + 412391 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (4237 + 16384 * k)) - 1) = 1594323 * k + 412391 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4237 + 16384 * k) = 37748736 * k + 9764146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9764146) = 18874368 * k + 4882073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4882073) = 28311552 * k + 7323110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7323110) = 14155776 * k + 3661555 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3661555) = 21233664 * k + 5492333 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5492333) = 31850496 * k + 8238500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8238500) = 15925248 * k + 4119250 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 4119250) = 7962624 * k + 2059625 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2059625) = 11943936 * k + 3089438 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3089438) = 5971968 * k + 1544719 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1544719) = 8957952 * k + 2317079 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2317079) = 13436928 * k + 3475619 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3475619) = 20155392 * k + 5213429 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5213429) = 30233088 * k + 7820144 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7820144) = 15116544 * k + 3910072 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3910072) = 7558272 * k + 1955036 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1955036) = 3779136 * k + 977518 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 977518) = 1889568 * k + 488759 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 488759) = 2834352 * k + 733139 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 733139) = 4251528 * k + 1099709 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1099709) = 6377292 * k + 1649564 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1649564) = 3188646 * k + 824782 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 824782) = 1594323 * k + 412391 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (4237 + 16384 * k)) - 1 = 339738624 * k + 87877313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 87877313) = 509607936 * k + 131815970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 131815970) = 254803968 * k + 65907985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 65907985) = 382205952 * k + 98861978 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 98861978) = 191102976 * k + 49430989 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 49430989) = 286654464 * k + 74146484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 74146484) = 143327232 * k + 37073242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 37073242) = 71663616 * k + 18536621 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 18536621) = 107495424 * k + 27804932 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 27804932) = 53747712 * k + 13902466 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 13902466) = 26873856 * k + 6951233 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6951233) = 40310784 * k + 10426850 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10426850) = 20155392 * k + 5213425 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5213425) = 30233088 * k + 7820138 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7820138) = 15116544 * k + 3910069 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3910069) = 22674816 * k + 5865104 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5865104) = 11337408 * k + 2932552 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2932552) = 5668704 * k + 1466276 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1466276) = 2834352 * k + 733138 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 733138) = 1417176 * k + 366569 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 366569) = 2125764 * k + 549854 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 549854) = 1062882 * k + 274927 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 274927) = 1594323 * k + 412391 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_4961 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (4961 + 16384 * k)) = 1594323 * k + 482843 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (4961 + 16384 * k)) - 1) = 1594323 * k + 482843 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4961 + 16384 * k) = 37748736 * k + 11432242 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11432242) = 18874368 * k + 5716121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5716121) = 28311552 * k + 8574182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8574182) = 14155776 * k + 4287091 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4287091) = 21233664 * k + 6430637 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6430637) = 31850496 * k + 9645956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9645956) = 15925248 * k + 4822978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 4822978) = 7962624 * k + 2411489 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2411489) = 11943936 * k + 3617234 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3617234) = 5971968 * k + 1808617 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1808617) = 8957952 * k + 2712926 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2712926) = 4478976 * k + 1356463 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1356463) = 6718464 * k + 2034695 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2034695) = 10077696 * k + 3052043 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3052043) = 15116544 * k + 4578065 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4578065) = 22674816 * k + 6867098 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6867098) = 11337408 * k + 3433549 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3433549) = 17006112 * k + 5150324 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5150324) = 8503056 * k + 2575162 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2575162) = 4251528 * k + 1287581 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1287581) = 6377292 * k + 1931372 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1931372) = 3188646 * k + 965686 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 965686) = 1594323 * k + 482843 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (4961 + 16384 * k)) - 1 = 339738624 * k + 102890177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 102890177) = 509607936 * k + 154335266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 154335266) = 254803968 * k + 77167633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 77167633) = 382205952 * k + 115751450 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 115751450) = 191102976 * k + 57875725 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 57875725) = 286654464 * k + 86813588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 86813588) = 143327232 * k + 43406794 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 43406794) = 71663616 * k + 21703397 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 21703397) = 107495424 * k + 32555096 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 32555096) = 53747712 * k + 16277548 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16277548) = 26873856 * k + 8138774 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8138774) = 13436928 * k + 4069387 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4069387) = 20155392 * k + 6104081 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6104081) = 30233088 * k + 9156122 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9156122) = 15116544 * k + 4578061 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4578061) = 22674816 * k + 6867092 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6867092) = 11337408 * k + 3433546 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3433546) = 5668704 * k + 1716773 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1716773) = 8503056 * k + 2575160 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2575160) = 4251528 * k + 1287580 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1287580) = 2125764 * k + 643790 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 643790) = 1062882 * k + 321895 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 321895) = 1594323 * k + 482843 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5073 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5073 + 16384 * k)) = 1594323 * k + 493742 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5073 + 16384 * k)) - 1) = 1594323 * k + 493742 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5073 + 16384 * k) = 37748736 * k + 11690290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11690290) = 18874368 * k + 5845145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5845145) = 28311552 * k + 8767718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8767718) = 14155776 * k + 4383859 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4383859) = 21233664 * k + 6575789 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6575789) = 31850496 * k + 9863684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9863684) = 15925248 * k + 4931842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 4931842) = 7962624 * k + 2465921 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2465921) = 11943936 * k + 3698882 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3698882) = 5971968 * k + 1849441 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1849441) = 8957952 * k + 2774162 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2774162) = 4478976 * k + 1387081 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1387081) = 6718464 * k + 2080622 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2080622) = 3359232 * k + 1040311 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1040311) = 5038848 * k + 1560467 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1560467) = 7558272 * k + 2340701 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2340701) = 11337408 * k + 3511052 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3511052) = 5668704 * k + 1755526 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1755526) = 2834352 * k + 877763 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 877763) = 4251528 * k + 1316645 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1316645) = 6377292 * k + 1974968 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1974968) = 3188646 * k + 987484 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 987484) = 1594323 * k + 493742 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5073 + 16384 * k)) - 1 = 339738624 * k + 105212609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 105212609) = 509607936 * k + 157818914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 157818914) = 254803968 * k + 78909457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 78909457) = 382205952 * k + 118364186 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 118364186) = 191102976 * k + 59182093 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 59182093) = 286654464 * k + 88773140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 88773140) = 143327232 * k + 44386570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 44386570) = 71663616 * k + 22193285 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 22193285) = 107495424 * k + 33289928 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 33289928) = 53747712 * k + 16644964 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16644964) = 26873856 * k + 8322482 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8322482) = 13436928 * k + 4161241 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4161241) = 20155392 * k + 6241862 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6241862) = 10077696 * k + 3120931 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3120931) = 15116544 * k + 4681397 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4681397) = 22674816 * k + 7022096 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7022096) = 11337408 * k + 3511048 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3511048) = 5668704 * k + 1755524 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1755524) = 2834352 * k + 877762 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 877762) = 1417176 * k + 438881 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 438881) = 2125764 * k + 658322 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 658322) = 1062882 * k + 329161 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 329161) = 1594323 * k + 493742 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5236 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5236 + 16384 * k)) = 531441 * k + 169868 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5236 + 16384 * k)) - 1) = 531441 * k + 169868 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5236 + 16384 * k) = 37748736 * k + 12065842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12065842) = 18874368 * k + 6032921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6032921) = 28311552 * k + 9049382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9049382) = 14155776 * k + 4524691 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4524691) = 21233664 * k + 6787037 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6787037) = 31850496 * k + 10180556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10180556) = 15925248 * k + 5090278 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5090278) = 7962624 * k + 2545139 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2545139) = 11943936 * k + 3817709 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3817709) = 17915904 * k + 5726564 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5726564) = 8957952 * k + 2863282 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2863282) = 4478976 * k + 1431641 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1431641) = 6718464 * k + 2147462 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2147462) = 3359232 * k + 1073731 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1073731) = 5038848 * k + 1610597 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1610597) = 7558272 * k + 2415896 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2415896) = 3779136 * k + 1207948 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1207948) = 1889568 * k + 603974 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 603974) = 944784 * k + 301987 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 301987) = 1417176 * k + 452981 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 452981) = 2125764 * k + 679472 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 679472) = 1062882 * k + 339736 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 339736) = 531441 * k + 169868 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5236 + 16384 * k)) - 1 = 339738624 * k + 108592577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 108592577) = 509607936 * k + 162888866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 162888866) = 254803968 * k + 81444433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 81444433) = 382205952 * k + 122166650 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 122166650) = 191102976 * k + 61083325 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 61083325) = 286654464 * k + 91624988 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 91624988) = 143327232 * k + 45812494 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 45812494) = 71663616 * k + 22906247 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 22906247) = 107495424 * k + 34359371 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 34359371) = 161243136 * k + 51539057 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 51539057) = 241864704 * k + 77308586 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 77308586) = 120932352 * k + 38654293 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 38654293) = 181398528 * k + 57981440 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 57981440) = 90699264 * k + 28990720 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 28990720) = 45349632 * k + 14495360 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 14495360) = 22674816 * k + 7247680 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7247680) = 11337408 * k + 3623840 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3623840) = 5668704 * k + 1811920 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1811920) = 2834352 * k + 905960 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 905960) = 1417176 * k + 452980 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 452980) = 708588 * k + 226490 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 226490) = 354294 * k + 113245 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 113245) = 531441 * k + 169868 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5265 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5265 + 16384 * k)) = 1594323 * k + 512426 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5265 + 16384 * k)) - 1) = 1594323 * k + 512426 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5265 + 16384 * k) = 37748736 * k + 12132658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12132658) = 18874368 * k + 6066329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6066329) = 28311552 * k + 9099494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9099494) = 14155776 * k + 4549747 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4549747) = 21233664 * k + 6824621 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6824621) = 31850496 * k + 10236932 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10236932) = 15925248 * k + 5118466 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5118466) = 7962624 * k + 2559233 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2559233) = 11943936 * k + 3838850 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3838850) = 5971968 * k + 1919425 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1919425) = 8957952 * k + 2879138 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2879138) = 4478976 * k + 1439569 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1439569) = 6718464 * k + 2159354 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2159354) = 3359232 * k + 1079677 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1079677) = 5038848 * k + 1619516 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1619516) = 2519424 * k + 809758 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 809758) = 1259712 * k + 404879 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 404879) = 1889568 * k + 607319 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 607319) = 2834352 * k + 910979 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 910979) = 4251528 * k + 1366469 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1366469) = 6377292 * k + 2049704 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2049704) = 3188646 * k + 1024852 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1024852) = 1594323 * k + 512426 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5265 + 16384 * k)) - 1 = 339738624 * k + 109193921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 109193921) = 509607936 * k + 163790882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 163790882) = 254803968 * k + 81895441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 81895441) = 382205952 * k + 122843162 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 122843162) = 191102976 * k + 61421581 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 61421581) = 286654464 * k + 92132372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 92132372) = 143327232 * k + 46066186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 46066186) = 71663616 * k + 23033093 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 23033093) = 107495424 * k + 34549640 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 34549640) = 53747712 * k + 17274820 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 17274820) = 26873856 * k + 8637410 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8637410) = 13436928 * k + 4318705 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4318705) = 20155392 * k + 6478058 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6478058) = 10077696 * k + 3239029 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3239029) = 15116544 * k + 4858544 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4858544) = 7558272 * k + 2429272 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2429272) = 3779136 * k + 1214636 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1214636) = 1889568 * k + 607318 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 607318) = 944784 * k + 303659 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 303659) = 1417176 * k + 455489 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 455489) = 2125764 * k + 683234 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 683234) = 1062882 * k + 341617 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 341617) = 1594323 * k + 512426 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5529 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5529 + 16384 * k)) = 531441 * k + 179372 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5529 + 16384 * k)) - 1) = 531441 * k + 179372 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5529 + 16384 * k) = 37748736 * k + 12740914 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12740914) = 18874368 * k + 6370457 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6370457) = 28311552 * k + 9555686 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9555686) = 14155776 * k + 4777843 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4777843) = 21233664 * k + 7166765 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7166765) = 31850496 * k + 10750148 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10750148) = 15925248 * k + 5375074 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5375074) = 7962624 * k + 2687537 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2687537) = 11943936 * k + 4031306 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4031306) = 5971968 * k + 2015653 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2015653) = 8957952 * k + 3023480 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3023480) = 4478976 * k + 1511740 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1511740) = 2239488 * k + 755870 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 755870) = 1119744 * k + 377935 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 377935) = 1679616 * k + 566903 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 566903) = 2519424 * k + 850355 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 850355) = 3779136 * k + 1275533 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1275533) = 5668704 * k + 1913300 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1913300) = 2834352 * k + 956650 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 956650) = 1417176 * k + 478325 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 478325) = 2125764 * k + 717488 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 717488) = 1062882 * k + 358744 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 358744) = 531441 * k + 179372 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5529 + 16384 * k)) - 1 = 339738624 * k + 114668225 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 114668225) = 509607936 * k + 172002338 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 172002338) = 254803968 * k + 86001169 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 86001169) = 382205952 * k + 129001754 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 129001754) = 191102976 * k + 64500877 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 64500877) = 286654464 * k + 96751316 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 96751316) = 143327232 * k + 48375658 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 48375658) = 71663616 * k + 24187829 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 24187829) = 107495424 * k + 36281744 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 36281744) = 53747712 * k + 18140872 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 18140872) = 26873856 * k + 9070436 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9070436) = 13436928 * k + 4535218 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4535218) = 6718464 * k + 2267609 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2267609) = 10077696 * k + 3401414 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3401414) = 5038848 * k + 1700707 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1700707) = 7558272 * k + 2551061 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2551061) = 11337408 * k + 3826592 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3826592) = 5668704 * k + 1913296 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1913296) = 2834352 * k + 956648 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 956648) = 1417176 * k + 478324 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 478324) = 708588 * k + 239162 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 239162) = 354294 * k + 119581 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 119581) = 531441 * k + 179372 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5673 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5673 + 16384 * k)) = 531441 * k + 184043 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5673 + 16384 * k)) - 1) = 531441 * k + 184043 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5673 + 16384 * k) = 37748736 * k + 13072690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13072690) = 18874368 * k + 6536345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6536345) = 28311552 * k + 9804518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9804518) = 14155776 * k + 4902259 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4902259) = 21233664 * k + 7353389 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7353389) = 31850496 * k + 11030084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11030084) = 15925248 * k + 5515042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5515042) = 7962624 * k + 2757521 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2757521) = 11943936 * k + 4136282 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4136282) = 5971968 * k + 2068141 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2068141) = 8957952 * k + 3102212 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3102212) = 4478976 * k + 1551106 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1551106) = 2239488 * k + 775553 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 775553) = 3359232 * k + 1163330 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1163330) = 1679616 * k + 581665 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 581665) = 2519424 * k + 872498 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 872498) = 1259712 * k + 436249 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 436249) = 1889568 * k + 654374 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 654374) = 944784 * k + 327187 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 327187) = 1417176 * k + 490781 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 490781) = 2125764 * k + 736172 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 736172) = 1062882 * k + 368086 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 368086) = 531441 * k + 184043 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5673 + 16384 * k)) - 1 = 339738624 * k + 117654209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 117654209) = 509607936 * k + 176481314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 176481314) = 254803968 * k + 88240657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 88240657) = 382205952 * k + 132360986 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 132360986) = 191102976 * k + 66180493 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 66180493) = 286654464 * k + 99270740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 99270740) = 143327232 * k + 49635370 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 49635370) = 71663616 * k + 24817685 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 24817685) = 107495424 * k + 37226528 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 37226528) = 53747712 * k + 18613264 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 18613264) = 26873856 * k + 9306632 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9306632) = 13436928 * k + 4653316 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4653316) = 6718464 * k + 2326658 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2326658) = 3359232 * k + 1163329 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1163329) = 5038848 * k + 1744994 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1744994) = 2519424 * k + 872497 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 872497) = 3779136 * k + 1308746 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1308746) = 1889568 * k + 654373 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 654373) = 2834352 * k + 981560 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 981560) = 1417176 * k + 490780 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 490780) = 708588 * k + 245390 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 245390) = 354294 * k + 122695 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 122695) = 531441 * k + 184043 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5678 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5678 + 16384 * k)) = 531441 * k + 184205 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5678 + 16384 * k)) - 1) = 531441 * k + 184205 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5678 + 16384 * k) = 37748736 * k + 13084210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13084210) = 18874368 * k + 6542105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6542105) = 28311552 * k + 9813158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9813158) = 14155776 * k + 4906579 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4906579) = 21233664 * k + 7359869 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7359869) = 31850496 * k + 11039804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11039804) = 15925248 * k + 5519902 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5519902) = 7962624 * k + 2759951 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2759951) = 11943936 * k + 4139927 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4139927) = 17915904 * k + 6209891 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6209891) = 26873856 * k + 9314837 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9314837) = 40310784 * k + 13972256 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 13972256) = 20155392 * k + 6986128 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6986128) = 10077696 * k + 3493064 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3493064) = 5038848 * k + 1746532 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1746532) = 2519424 * k + 873266 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 873266) = 1259712 * k + 436633 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 436633) = 1889568 * k + 654950 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 654950) = 944784 * k + 327475 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 327475) = 1417176 * k + 491213 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 491213) = 2125764 * k + 736820 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 736820) = 1062882 * k + 368410 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 368410) = 531441 * k + 184205 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5678 + 16384 * k)) - 1 = 339738624 * k + 117757889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 117757889) = 509607936 * k + 176636834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 176636834) = 254803968 * k + 88318417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 88318417) = 382205952 * k + 132477626 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 132477626) = 191102976 * k + 66238813 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 66238813) = 286654464 * k + 99358220 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 99358220) = 143327232 * k + 49679110 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 49679110) = 71663616 * k + 24839555 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 24839555) = 107495424 * k + 37259333 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 37259333) = 161243136 * k + 55889000 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 55889000) = 80621568 * k + 27944500 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 27944500) = 40310784 * k + 13972250 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 13972250) = 20155392 * k + 6986125 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6986125) = 30233088 * k + 10479188 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10479188) = 15116544 * k + 5239594 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5239594) = 7558272 * k + 2619797 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2619797) = 11337408 * k + 3929696 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3929696) = 5668704 * k + 1964848 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1964848) = 2834352 * k + 982424 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 982424) = 1417176 * k + 491212 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 491212) = 708588 * k + 245606 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 245606) = 354294 * k + 122803 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 122803) = 531441 * k + 184205 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5693 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5693 + 16384 * k)) = 4782969 * k + 1662221 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5693 + 16384 * k)) - 1) = 4782969 * k + 1662221 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5693 + 16384 * k) = 37748736 * k + 13118770 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13118770) = 18874368 * k + 6559385 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6559385) = 28311552 * k + 9839078 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9839078) = 14155776 * k + 4919539 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4919539) = 21233664 * k + 7379309 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7379309) = 31850496 * k + 11068964 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11068964) = 15925248 * k + 5534482 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5534482) = 7962624 * k + 2767241 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2767241) = 11943936 * k + 4150862 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4150862) = 5971968 * k + 2075431 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2075431) = 8957952 * k + 3113147 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3113147) = 13436928 * k + 4669721 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4669721) = 20155392 * k + 7004582 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7004582) = 10077696 * k + 3502291 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3502291) = 15116544 * k + 5253437 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5253437) = 22674816 * k + 7880156 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7880156) = 11337408 * k + 3940078 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3940078) = 5668704 * k + 1970039 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1970039) = 8503056 * k + 2955059 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2955059) = 12754584 * k + 4432589 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4432589) = 19131876 * k + 6648884 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6648884) = 9565938 * k + 3324442 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3324442) = 4782969 * k + 1662221 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5693 + 16384 * k)) - 1 = 339738624 * k + 118068929 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 118068929) = 509607936 * k + 177103394 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 177103394) = 254803968 * k + 88551697 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 88551697) = 382205952 * k + 132827546 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 132827546) = 191102976 * k + 66413773 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 66413773) = 286654464 * k + 99620660 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 99620660) = 143327232 * k + 49810330 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 49810330) = 71663616 * k + 24905165 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 24905165) = 107495424 * k + 37357748 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 37357748) = 53747712 * k + 18678874 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 18678874) = 26873856 * k + 9339437 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9339437) = 40310784 * k + 14009156 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14009156) = 20155392 * k + 7004578 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7004578) = 10077696 * k + 3502289 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3502289) = 15116544 * k + 5253434 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5253434) = 7558272 * k + 2626717 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2626717) = 11337408 * k + 3940076 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3940076) = 5668704 * k + 1970038 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1970038) = 2834352 * k + 985019 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 985019) = 4251528 * k + 1477529 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1477529) = 6377292 * k + 2216294 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2216294) = 3188646 * k + 1108147 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1108147) = 4782969 * k + 1662221 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard6
