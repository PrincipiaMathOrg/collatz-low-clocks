import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard11 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard11

open CollatzConjecture.QBDirectMeeting

theorem meet23_3126 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (3126 + 32768 * k)) = 4782969 * k + 456419 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (3126 + 32768 * k)) - 1) = 4782969 * k + 456419 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3126 + 32768 * k) = 75497472 * k + 7204402 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 7204402) = 37748736 * k + 3602201 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 3602201) = 56623104 * k + 5403302 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 5403302) = 28311552 * k + 2701651 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 2701651) = 42467328 * k + 4052477 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 4052477) = 63700992 * k + 6078716 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 6078716) = 31850496 * k + 3039358 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 3039358) = 15925248 * k + 1519679 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1519679) = 23887872 * k + 2279519 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2279519) = 35831808 * k + 3419279 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 3419279) = 53747712 * k + 5128919 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 5128919) = 80621568 * k + 7693379 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 7693379) = 120932352 * k + 11540069 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 11540069) = 181398528 * k + 17310104 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 17310104) = 90699264 * k + 8655052 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 8655052) = 45349632 * k + 4327526 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 4327526) = 22674816 * k + 2163763 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 2163763) = 34012224 * k + 3245645 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 3245645) = 51018336 * k + 4868468 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 4868468) = 25509168 * k + 2434234 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 2434234) = 12754584 * k + 1217117 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 1217117) = 19131876 * k + 1825676 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 1825676) = 9565938 * k + 912838 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 912838) = 4782969 * k + 456419 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (3126 + 32768 * k)) - 1 = 679477248 * k + 64839617 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 64839617) = 1019215872 * k + 97259426 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 97259426) = 509607936 * k + 48629713 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 48629713) = 764411904 * k + 72944570 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 72944570) = 382205952 * k + 36472285 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 36472285) = 573308928 * k + 54708428 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 54708428) = 286654464 * k + 27354214 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 27354214) = 143327232 * k + 13677107 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 13677107) = 214990848 * k + 20515661 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 20515661) = 322486272 * k + 30773492 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 30773492) = 161243136 * k + 15386746 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 15386746) = 80621568 * k + 7693373 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 7693373) = 120932352 * k + 11540060 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 11540060) = 60466176 * k + 5770030 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 5770030) = 30233088 * k + 2885015 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 2885015) = 45349632 * k + 4327523 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 4327523) = 68024448 * k + 6491285 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 6491285) = 102036672 * k + 9736928 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 9736928) = 51018336 * k + 4868464 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 4868464) = 25509168 * k + 2434232 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 2434232) = 12754584 * k + 1217116 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 1217116) = 6377292 * k + 608558 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 608558) = 3188646 * k + 304279 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 304279) = 4782969 * k + 456419 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_3581 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (3581 + 32768 * k)) = 1594323 * k + 174278 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (3581 + 32768 * k)) - 1) = 1594323 * k + 174278 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3581 + 32768 * k) = 75497472 * k + 8252722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 8252722) = 37748736 * k + 4126361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 4126361) = 56623104 * k + 6189542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 6189542) = 28311552 * k + 3094771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 3094771) = 42467328 * k + 4642157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 4642157) = 63700992 * k + 6963236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 6963236) = 31850496 * k + 3481618 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 3481618) = 15925248 * k + 1740809 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1740809) = 23887872 * k + 2611214 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2611214) = 11943936 * k + 1305607 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1305607) = 17915904 * k + 1958411 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 1958411) = 26873856 * k + 2937617 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 2937617) = 40310784 * k + 4406426 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 4406426) = 20155392 * k + 2203213 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2203213) = 30233088 * k + 3304820 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 3304820) = 15116544 * k + 1652410 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1652410) = 7558272 * k + 826205 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 826205) = 11337408 * k + 1239308 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 1239308) = 5668704 * k + 619654 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 619654) = 2834352 * k + 309827 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 309827) = 4251528 * k + 464741 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 464741) = 6377292 * k + 697112 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 697112) = 3188646 * k + 348556 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 348556) = 1594323 * k + 174278 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (3581 + 32768 * k)) - 1 = 679477248 * k + 74274497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 74274497) = 1019215872 * k + 111411746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 111411746) = 509607936 * k + 55705873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 55705873) = 764411904 * k + 83558810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 83558810) = 382205952 * k + 41779405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 41779405) = 573308928 * k + 62669108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 62669108) = 286654464 * k + 31334554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 31334554) = 143327232 * k + 15667277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 15667277) = 214990848 * k + 23500916 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 23500916) = 107495424 * k + 11750458 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 11750458) = 53747712 * k + 5875229 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 5875229) = 80621568 * k + 8812844 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 8812844) = 40310784 * k + 4406422 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 4406422) = 20155392 * k + 2203211 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2203211) = 30233088 * k + 3304817 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 3304817) = 45349632 * k + 4957226 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 4957226) = 22674816 * k + 2478613 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 2478613) = 34012224 * k + 3717920 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 3717920) = 17006112 * k + 1858960 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 1858960) = 8503056 * k + 929480 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 929480) = 4251528 * k + 464740 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 464740) = 2125764 * k + 232370 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 232370) = 1062882 * k + 116185 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 116185) = 1594323 * k + 174278 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_3869 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (3869 + 32768 * k)) = 1594323 * k + 188291 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (3869 + 32768 * k)) - 1) = 1594323 * k + 188291 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3869 + 32768 * k) = 75497472 * k + 8916274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 8916274) = 37748736 * k + 4458137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 4458137) = 56623104 * k + 6687206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 6687206) = 28311552 * k + 3343603 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 3343603) = 42467328 * k + 5015405 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 5015405) = 63700992 * k + 7523108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 7523108) = 31850496 * k + 3761554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 3761554) = 15925248 * k + 1880777 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1880777) = 23887872 * k + 2821166 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2821166) = 11943936 * k + 1410583 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1410583) = 17915904 * k + 2115875 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2115875) = 26873856 * k + 3173813 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3173813) = 40310784 * k + 4760720 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 4760720) = 20155392 * k + 2380360 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2380360) = 10077696 * k + 1190180 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1190180) = 5038848 * k + 595090 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 595090) = 2519424 * k + 297545 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 297545) = 3779136 * k + 446318 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 446318) = 1889568 * k + 223159 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 223159) = 2834352 * k + 334739 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 334739) = 4251528 * k + 502109 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 502109) = 6377292 * k + 753164 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 753164) = 3188646 * k + 376582 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 376582) = 1594323 * k + 188291 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (3869 + 32768 * k)) - 1 = 679477248 * k + 80246465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 80246465) = 1019215872 * k + 120369698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 120369698) = 509607936 * k + 60184849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 60184849) = 764411904 * k + 90277274 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 90277274) = 382205952 * k + 45138637 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 45138637) = 573308928 * k + 67707956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 67707956) = 286654464 * k + 33853978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 33853978) = 143327232 * k + 16926989 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 16926989) = 214990848 * k + 25390484 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 25390484) = 107495424 * k + 12695242 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 12695242) = 53747712 * k + 6347621 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 6347621) = 80621568 * k + 9521432 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 9521432) = 40310784 * k + 4760716 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 4760716) = 20155392 * k + 2380358 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2380358) = 10077696 * k + 1190179 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1190179) = 15116544 * k + 1785269 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1785269) = 22674816 * k + 2677904 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 2677904) = 11337408 * k + 1338952 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 1338952) = 5668704 * k + 669476 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 669476) = 2834352 * k + 334738 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 334738) = 1417176 * k + 167369 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 167369) = 2125764 * k + 251054 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 251054) = 1062882 * k + 125527 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 125527) = 1594323 * k + 188291 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_3897 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (3897 + 32768 * k)) = 531441 * k + 63218 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (3897 + 32768 * k)) - 1) = 531441 * k + 63218 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3897 + 32768 * k) = 75497472 * k + 8980786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 8980786) = 37748736 * k + 4490393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 4490393) = 56623104 * k + 6735590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 6735590) = 28311552 * k + 3367795 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 3367795) = 42467328 * k + 5051693 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 5051693) = 63700992 * k + 7577540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 7577540) = 31850496 * k + 3788770 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 3788770) = 15925248 * k + 1894385 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 1894385) = 23887872 * k + 2841578 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 2841578) = 11943936 * k + 1420789 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1420789) = 17915904 * k + 2131184 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2131184) = 8957952 * k + 1065592 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1065592) = 4478976 * k + 532796 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 532796) = 2239488 * k + 266398 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 266398) = 1119744 * k + 133199 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 133199) = 1679616 * k + 199799 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 199799) = 2519424 * k + 299699 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 299699) = 3779136 * k + 449549 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 449549) = 5668704 * k + 674324 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 674324) = 2834352 * k + 337162 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 337162) = 1417176 * k + 168581 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 168581) = 2125764 * k + 252872 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 252872) = 1062882 * k + 126436 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 126436) = 531441 * k + 63218 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (3897 + 32768 * k)) - 1 = 679477248 * k + 80827073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 80827073) = 1019215872 * k + 121240610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 121240610) = 509607936 * k + 60620305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 60620305) = 764411904 * k + 90930458 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 90930458) = 382205952 * k + 45465229 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 45465229) = 573308928 * k + 68197844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 68197844) = 286654464 * k + 34098922 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 34098922) = 143327232 * k + 17049461 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 17049461) = 214990848 * k + 25574192 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 25574192) = 107495424 * k + 12787096 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 12787096) = 53747712 * k + 6393548 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 6393548) = 26873856 * k + 3196774 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3196774) = 13436928 * k + 1598387 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1598387) = 20155392 * k + 2397581 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2397581) = 30233088 * k + 3596372 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 3596372) = 15116544 * k + 1798186 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 1798186) = 7558272 * k + 899093 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 899093) = 11337408 * k + 1348640 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 1348640) = 5668704 * k + 674320 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 674320) = 2834352 * k + 337160 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 337160) = 1417176 * k + 168580 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 168580) = 708588 * k + 84290 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 84290) = 354294 * k + 42145 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 42145) = 531441 * k + 63218 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_4185 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (4185 + 32768 * k)) = 531441 * k + 67889 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (4185 + 32768 * k)) - 1) = 531441 * k + 67889 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4185 + 32768 * k) = 75497472 * k + 9644338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 9644338) = 37748736 * k + 4822169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 4822169) = 56623104 * k + 7233254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 7233254) = 28311552 * k + 3616627 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 3616627) = 42467328 * k + 5424941 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 5424941) = 63700992 * k + 8137412 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 8137412) = 31850496 * k + 4068706 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 4068706) = 15925248 * k + 2034353 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2034353) = 23887872 * k + 3051530 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 3051530) = 11943936 * k + 1525765 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1525765) = 17915904 * k + 2288648 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2288648) = 8957952 * k + 1144324 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1144324) = 4478976 * k + 572162 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 572162) = 2239488 * k + 286081 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 286081) = 3359232 * k + 429122 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 429122) = 1679616 * k + 214561 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 214561) = 2519424 * k + 321842 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 321842) = 1259712 * k + 160921 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 160921) = 1889568 * k + 241382 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 241382) = 944784 * k + 120691 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 120691) = 1417176 * k + 181037 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 181037) = 2125764 * k + 271556 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 271556) = 1062882 * k + 135778 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 135778) = 531441 * k + 67889 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (4185 + 32768 * k)) - 1 = 679477248 * k + 86799041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 86799041) = 1019215872 * k + 130198562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 130198562) = 509607936 * k + 65099281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 65099281) = 764411904 * k + 97648922 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 97648922) = 382205952 * k + 48824461 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 48824461) = 573308928 * k + 73236692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 73236692) = 286654464 * k + 36618346 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 36618346) = 143327232 * k + 18309173 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 18309173) = 214990848 * k + 27463760 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 27463760) = 107495424 * k + 13731880 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 13731880) = 53747712 * k + 6865940 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 6865940) = 26873856 * k + 3432970 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3432970) = 13436928 * k + 1716485 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1716485) = 20155392 * k + 2574728 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2574728) = 10077696 * k + 1287364 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1287364) = 5038848 * k + 643682 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 643682) = 2519424 * k + 321841 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 321841) = 3779136 * k + 482762 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 482762) = 1889568 * k + 241381 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 241381) = 2834352 * k + 362072 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 362072) = 1417176 * k + 181036 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 181036) = 708588 * k + 90518 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 90518) = 354294 * k + 45259 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 45259) = 531441 * k + 67889 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_4273 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (4273 + 32768 * k)) = 14348907 * k + 1871525 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (4273 + 32768 * k)) - 1) = 14348907 * k + 1871525 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4273 + 32768 * k) = 75497472 * k + 9847090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 9847090) = 37748736 * k + 4923545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 4923545) = 56623104 * k + 7385318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 7385318) = 28311552 * k + 3692659 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 3692659) = 42467328 * k + 5538989 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 5538989) = 63700992 * k + 8308484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 8308484) = 31850496 * k + 4154242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 4154242) = 15925248 * k + 2077121 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2077121) = 23887872 * k + 3115682 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 3115682) = 11943936 * k + 1557841 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1557841) = 17915904 * k + 2336762 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2336762) = 8957952 * k + 1168381 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1168381) = 13436928 * k + 1752572 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1752572) = 6718464 * k + 876286 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 876286) = 3359232 * k + 438143 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 438143) = 5038848 * k + 657215 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 657215) = 7558272 * k + 985823 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 985823) = 11337408 * k + 1478735 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 1478735) = 17006112 * k + 2218103 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 2218103) = 25509168 * k + 3327155 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 3327155) = 38263752 * k + 4990733 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 4990733) = 57395628 * k + 7486100 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 7486100) = 28697814 * k + 3743050 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 3743050) = 14348907 * k + 1871525 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (4273 + 32768 * k)) - 1 = 679477248 * k + 88623809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 88623809) = 1019215872 * k + 132935714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 132935714) = 509607936 * k + 66467857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 66467857) = 764411904 * k + 99701786 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 99701786) = 382205952 * k + 49850893 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 49850893) = 573308928 * k + 74776340 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 74776340) = 286654464 * k + 37388170 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 37388170) = 143327232 * k + 18694085 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 18694085) = 214990848 * k + 28041128 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 28041128) = 107495424 * k + 14020564 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 14020564) = 53747712 * k + 7010282 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 7010282) = 26873856 * k + 3505141 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3505141) = 40310784 * k + 5257712 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 5257712) = 20155392 * k + 2628856 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2628856) = 10077696 * k + 1314428 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1314428) = 5038848 * k + 657214 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 657214) = 2519424 * k + 328607 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 328607) = 3779136 * k + 492911 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 492911) = 5668704 * k + 739367 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 739367) = 8503056 * k + 1109051 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 1109051) = 12754584 * k + 1663577 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 1663577) = 19131876 * k + 2495366 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 2495366) = 9565938 * k + 1247683 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 1247683) = 14348907 * k + 1871525 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_4665 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (4665 + 32768 * k)) = 531441 * k + 75674 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (4665 + 32768 * k)) - 1) = 531441 * k + 75674 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4665 + 32768 * k) = 75497472 * k + 10750258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 10750258) = 37748736 * k + 5375129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 5375129) = 56623104 * k + 8062694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 8062694) = 28311552 * k + 4031347 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 4031347) = 42467328 * k + 6047021 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 6047021) = 63700992 * k + 9070532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 9070532) = 31850496 * k + 4535266 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 4535266) = 15925248 * k + 2267633 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2267633) = 23887872 * k + 3401450 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 3401450) = 11943936 * k + 1700725 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1700725) = 17915904 * k + 2551088 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2551088) = 8957952 * k + 1275544 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1275544) = 4478976 * k + 637772 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 637772) = 2239488 * k + 318886 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 318886) = 1119744 * k + 159443 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 159443) = 1679616 * k + 239165 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 239165) = 2519424 * k + 358748 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 358748) = 1259712 * k + 179374 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 179374) = 629856 * k + 89687 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 89687) = 944784 * k + 134531 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 134531) = 1417176 * k + 201797 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 201797) = 2125764 * k + 302696 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 302696) = 1062882 * k + 151348 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 151348) = 531441 * k + 75674 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (4665 + 32768 * k)) - 1 = 679477248 * k + 96752321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 96752321) = 1019215872 * k + 145128482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 145128482) = 509607936 * k + 72564241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 72564241) = 764411904 * k + 108846362 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 108846362) = 382205952 * k + 54423181 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 54423181) = 573308928 * k + 81634772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 81634772) = 286654464 * k + 40817386 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 40817386) = 143327232 * k + 20408693 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 20408693) = 214990848 * k + 30613040 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 30613040) = 107495424 * k + 15306520 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 15306520) = 53747712 * k + 7653260 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 7653260) = 26873856 * k + 3826630 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3826630) = 13436928 * k + 1913315 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1913315) = 20155392 * k + 2869973 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2869973) = 30233088 * k + 4304960 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 4304960) = 15116544 * k + 2152480 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 2152480) = 7558272 * k + 1076240 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1076240) = 3779136 * k + 538120 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 538120) = 1889568 * k + 269060 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 269060) = 944784 * k + 134530 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 134530) = 472392 * k + 67265 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 67265) = 708588 * k + 100898 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 100898) = 354294 * k + 50449 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 50449) = 531441 * k + 75674 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_4753 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (4753 + 32768 * k)) = 1594323 * k + 231302 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (4753 + 32768 * k)) - 1) = 1594323 * k + 231302 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4753 + 32768 * k) = 75497472 * k + 10953010 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 10953010) = 37748736 * k + 5476505 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 5476505) = 56623104 * k + 8214758 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 8214758) = 28311552 * k + 4107379 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 4107379) = 42467328 * k + 6161069 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 6161069) = 63700992 * k + 9241604 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 9241604) = 31850496 * k + 4620802 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 4620802) = 15925248 * k + 2310401 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2310401) = 23887872 * k + 3465602 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 3465602) = 11943936 * k + 1732801 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 1732801) = 17915904 * k + 2599202 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 2599202) = 8957952 * k + 1299601 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1299601) = 13436928 * k + 1949402 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 1949402) = 6718464 * k + 974701 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 974701) = 10077696 * k + 1462052 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1462052) = 5038848 * k + 731026 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 731026) = 2519424 * k + 365513 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 365513) = 3779136 * k + 548270 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 548270) = 1889568 * k + 274135 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 274135) = 2834352 * k + 411203 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 411203) = 4251528 * k + 616805 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 616805) = 6377292 * k + 925208 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 925208) = 3188646 * k + 462604 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 462604) = 1594323 * k + 231302 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (4753 + 32768 * k)) - 1 = 679477248 * k + 98577089 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 98577089) = 1019215872 * k + 147865634 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 147865634) = 509607936 * k + 73932817 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 73932817) = 764411904 * k + 110899226 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 110899226) = 382205952 * k + 55449613 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 55449613) = 573308928 * k + 83174420 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 83174420) = 286654464 * k + 41587210 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 41587210) = 143327232 * k + 20793605 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 20793605) = 214990848 * k + 31190408 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 31190408) = 107495424 * k + 15595204 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 15595204) = 53747712 * k + 7797602 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 7797602) = 26873856 * k + 3898801 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 3898801) = 40310784 * k + 5848202 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 5848202) = 20155392 * k + 2924101 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 2924101) = 30233088 * k + 4386152 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 4386152) = 15116544 * k + 2193076 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 2193076) = 7558272 * k + 1096538 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1096538) = 3779136 * k + 548269 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 548269) = 5668704 * k + 822404 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 822404) = 2834352 * k + 411202 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 411202) = 1417176 * k + 205601 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 205601) = 2125764 * k + 308402 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 308402) = 1062882 * k + 154201 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 154201) = 1594323 * k + 231302 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_5590 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (5590 + 32768 * k)) = 14348907 * k + 2448227 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (5590 + 32768 * k)) - 1) = 14348907 * k + 2448227 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5590 + 32768 * k) = 75497472 * k + 12881458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 12881458) = 37748736 * k + 6440729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 6440729) = 56623104 * k + 9661094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 9661094) = 28311552 * k + 4830547 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 4830547) = 42467328 * k + 7245821 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 7245821) = 63700992 * k + 10868732 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 10868732) = 31850496 * k + 5434366 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 5434366) = 15925248 * k + 2717183 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2717183) = 23887872 * k + 4075775 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4075775) = 35831808 * k + 6113663 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 6113663) = 53747712 * k + 9170495 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 9170495) = 80621568 * k + 13755743 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 13755743) = 120932352 * k + 20633615 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 20633615) = 181398528 * k + 30950423 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 30950423) = 272097792 * k + 46425635 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 46425635) = 408146688 * k + 69638453 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (408146688 * k + 69638453) = 612220032 * k + 104457680 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (612220032 * k + 104457680) = 306110016 * k + 52228840 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (306110016 * k + 52228840) = 153055008 * k + 26114420 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (153055008 * k + 26114420) = 76527504 * k + 13057210 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 13057210) = 38263752 * k + 6528605 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 6528605) = 57395628 * k + 9792908 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 9792908) = 28697814 * k + 4896454 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 4896454) = 14348907 * k + 2448227 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (5590 + 32768 * k)) - 1 = 679477248 * k + 115933121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 115933121) = 1019215872 * k + 173899682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 173899682) = 509607936 * k + 86949841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 86949841) = 764411904 * k + 130424762 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 130424762) = 382205952 * k + 65212381 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 65212381) = 573308928 * k + 97818572 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 97818572) = 286654464 * k + 48909286 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 48909286) = 143327232 * k + 24454643 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 24454643) = 214990848 * k + 36681965 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 36681965) = 322486272 * k + 55022948 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 55022948) = 161243136 * k + 27511474 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 27511474) = 80621568 * k + 13755737 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 13755737) = 120932352 * k + 20633606 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 20633606) = 60466176 * k + 10316803 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 10316803) = 90699264 * k + 15475205 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 15475205) = 136048896 * k + 23212808 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 23212808) = 68024448 * k + 11606404 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 11606404) = 34012224 * k + 5803202 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 5803202) = 17006112 * k + 2901601 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 2901601) = 25509168 * k + 4352402 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 4352402) = 12754584 * k + 2176201 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 2176201) = 19131876 * k + 3264302 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 3264302) = 9565938 * k + 1632151 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 1632151) = 14348907 * k + 2448227 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_5867 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (5867 + 32768 * k)) = 531441 * k + 95168 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (5867 + 32768 * k)) - 1) = 531441 * k + 95168 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5867 + 32768 * k) = 75497472 * k + 13519666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 13519666) = 37748736 * k + 6759833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 6759833) = 56623104 * k + 10139750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 10139750) = 28311552 * k + 5069875 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 5069875) = 42467328 * k + 7604813 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 7604813) = 63700992 * k + 11407220 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 11407220) = 31850496 * k + 5703610 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 5703610) = 15925248 * k + 2851805 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2851805) = 23887872 * k + 4277708 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4277708) = 11943936 * k + 2138854 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 2138854) = 5971968 * k + 1069427 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 1069427) = 8957952 * k + 1604141 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1604141) = 13436928 * k + 2406212 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 2406212) = 6718464 * k + 1203106 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1203106) = 3359232 * k + 601553 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 601553) = 5038848 * k + 902330 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 902330) = 2519424 * k + 451165 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 451165) = 3779136 * k + 676748 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 676748) = 1889568 * k + 338374 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 338374) = 944784 * k + 169187 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 169187) = 1417176 * k + 253781 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 253781) = 2125764 * k + 380672 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 380672) = 1062882 * k + 190336 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 190336) = 531441 * k + 95168 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (5867 + 32768 * k)) - 1 = 679477248 * k + 121676993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 121676993) = 1019215872 * k + 182515490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 182515490) = 509607936 * k + 91257745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 91257745) = 764411904 * k + 136886618 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 136886618) = 382205952 * k + 68443309 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 68443309) = 573308928 * k + 102664964 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 102664964) = 286654464 * k + 51332482 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 51332482) = 143327232 * k + 25666241 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 25666241) = 214990848 * k + 38499362 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 38499362) = 107495424 * k + 19249681 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 19249681) = 161243136 * k + 28874522 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 28874522) = 80621568 * k + 14437261 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 14437261) = 120932352 * k + 21655892 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 21655892) = 60466176 * k + 10827946 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 10827946) = 30233088 * k + 5413973 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 5413973) = 45349632 * k + 8120960 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 8120960) = 22674816 * k + 4060480 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 4060480) = 11337408 * k + 2030240 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2030240) = 5668704 * k + 1015120 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1015120) = 2834352 * k + 507560 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 507560) = 1417176 * k + 253780 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 253780) = 708588 * k + 126890 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 126890) = 354294 * k + 63445 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 63445) = 531441 * k + 95168 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_5966 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (5966 + 32768 * k)) = 4782969 * k + 870959 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (5966 + 32768 * k)) - 1) = 4782969 * k + 870959 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5966 + 32768 * k) = 75497472 * k + 13747762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 13747762) = 37748736 * k + 6873881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 6873881) = 56623104 * k + 10310822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 10310822) = 28311552 * k + 5155411 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 5155411) = 42467328 * k + 7733117 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 7733117) = 63700992 * k + 11599676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 11599676) = 31850496 * k + 5799838 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 5799838) = 15925248 * k + 2899919 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 2899919) = 23887872 * k + 4349879 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4349879) = 35831808 * k + 6524819 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 6524819) = 53747712 * k + 9787229 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 9787229) = 80621568 * k + 14680844 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 14680844) = 40310784 * k + 7340422 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 7340422) = 20155392 * k + 3670211 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 3670211) = 30233088 * k + 5505317 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 5505317) = 45349632 * k + 8257976 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 8257976) = 22674816 * k + 4128988 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 4128988) = 11337408 * k + 2064494 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2064494) = 5668704 * k + 1032247 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1032247) = 8503056 * k + 1548371 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 1548371) = 12754584 * k + 2322557 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 2322557) = 19131876 * k + 3483836 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 3483836) = 9565938 * k + 1741918 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 1741918) = 4782969 * k + 870959 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (5966 + 32768 * k)) - 1 = 679477248 * k + 123729857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 123729857) = 1019215872 * k + 185594786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 185594786) = 509607936 * k + 92797393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 92797393) = 764411904 * k + 139196090 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 139196090) = 382205952 * k + 69598045 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 69598045) = 573308928 * k + 104397068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 104397068) = 286654464 * k + 52198534 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 52198534) = 143327232 * k + 26099267 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 26099267) = 214990848 * k + 39148901 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 39148901) = 322486272 * k + 58723352 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 58723352) = 161243136 * k + 29361676 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 29361676) = 80621568 * k + 14680838 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 14680838) = 40310784 * k + 7340419 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 7340419) = 60466176 * k + 11010629 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 11010629) = 90699264 * k + 16515944 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 16515944) = 45349632 * k + 8257972 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 8257972) = 22674816 * k + 4128986 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 4128986) = 11337408 * k + 2064493 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2064493) = 17006112 * k + 3096740 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 3096740) = 8503056 * k + 1548370 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 1548370) = 4251528 * k + 774185 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 774185) = 6377292 * k + 1161278 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1161278) = 3188646 * k + 580639 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 580639) = 4782969 * k + 870959 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_6185 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (6185 + 32768 * k)) = 4782969 * k + 902927 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (6185 + 32768 * k)) - 1) = 4782969 * k + 902927 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6185 + 32768 * k) = 75497472 * k + 14252338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 14252338) = 37748736 * k + 7126169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 7126169) = 56623104 * k + 10689254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 10689254) = 28311552 * k + 5344627 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 5344627) = 42467328 * k + 8016941 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 8016941) = 63700992 * k + 12025412 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 12025412) = 31850496 * k + 6012706 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 6012706) = 15925248 * k + 3006353 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3006353) = 23887872 * k + 4509530 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4509530) = 11943936 * k + 2254765 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 2254765) = 17915904 * k + 3382148 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 3382148) = 8957952 * k + 1691074 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 1691074) = 4478976 * k + 845537 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 845537) = 6718464 * k + 1268306 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1268306) = 3359232 * k + 634153 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 634153) = 5038848 * k + 951230 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 951230) = 2519424 * k + 475615 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 475615) = 3779136 * k + 713423 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 713423) = 5668704 * k + 1070135 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1070135) = 8503056 * k + 1605203 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 1605203) = 12754584 * k + 2407805 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 2407805) = 19131876 * k + 3611708 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 3611708) = 9565938 * k + 1805854 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 1805854) = 4782969 * k + 902927 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (6185 + 32768 * k)) - 1 = 679477248 * k + 128271041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 128271041) = 1019215872 * k + 192406562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 192406562) = 509607936 * k + 96203281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 96203281) = 764411904 * k + 144304922 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 144304922) = 382205952 * k + 72152461 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 72152461) = 573308928 * k + 108228692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 108228692) = 286654464 * k + 54114346 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 54114346) = 143327232 * k + 27057173 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 27057173) = 214990848 * k + 40585760 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 40585760) = 107495424 * k + 20292880 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 20292880) = 53747712 * k + 10146440 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 10146440) = 26873856 * k + 5073220 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 5073220) = 13436928 * k + 2536610 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 2536610) = 6718464 * k + 1268305 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1268305) = 10077696 * k + 1902458 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1902458) = 5038848 * k + 951229 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 951229) = 7558272 * k + 1426844 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1426844) = 3779136 * k + 713422 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 713422) = 1889568 * k + 356711 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 356711) = 2834352 * k + 535067 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 535067) = 4251528 * k + 802601 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 802601) = 6377292 * k + 1203902 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1203902) = 3188646 * k + 601951 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 601951) = 4782969 * k + 902927 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_6406 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (6406 + 32768 * k)) = 4782969 * k + 935183 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (6406 + 32768 * k)) - 1) = 4782969 * k + 935183 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6406 + 32768 * k) = 75497472 * k + 14761522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 14761522) = 37748736 * k + 7380761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 7380761) = 56623104 * k + 11071142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 11071142) = 28311552 * k + 5535571 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 5535571) = 42467328 * k + 8303357 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 8303357) = 63700992 * k + 12455036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 12455036) = 31850496 * k + 6227518 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 6227518) = 15925248 * k + 3113759 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3113759) = 23887872 * k + 4670639 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4670639) = 35831808 * k + 7005959 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 7005959) = 53747712 * k + 10508939 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 10508939) = 80621568 * k + 15763409 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 15763409) = 120932352 * k + 23645114 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 23645114) = 60466176 * k + 11822557 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 11822557) = 90699264 * k + 17733836 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 17733836) = 45349632 * k + 8866918 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 8866918) = 22674816 * k + 4433459 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 4433459) = 34012224 * k + 6650189 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 6650189) = 51018336 * k + 9975284 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 9975284) = 25509168 * k + 4987642 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 4987642) = 12754584 * k + 2493821 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 2493821) = 19131876 * k + 3740732 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 3740732) = 9565938 * k + 1870366 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 1870366) = 4782969 * k + 935183 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (6406 + 32768 * k)) - 1 = 679477248 * k + 132853697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 132853697) = 1019215872 * k + 199280546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 199280546) = 509607936 * k + 99640273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 99640273) = 764411904 * k + 149460410 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 149460410) = 382205952 * k + 74730205 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 74730205) = 573308928 * k + 112095308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 112095308) = 286654464 * k + 56047654 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 56047654) = 143327232 * k + 28023827 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 28023827) = 214990848 * k + 42035741 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 42035741) = 322486272 * k + 63053612 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 63053612) = 161243136 * k + 31526806 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 31526806) = 80621568 * k + 15763403 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 15763403) = 120932352 * k + 23645105 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 23645105) = 181398528 * k + 35467658 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 35467658) = 90699264 * k + 17733829 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 17733829) = 136048896 * k + 26600744 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 26600744) = 68024448 * k + 13300372 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 13300372) = 34012224 * k + 6650186 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 6650186) = 17006112 * k + 3325093 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 3325093) = 25509168 * k + 4987640 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 4987640) = 12754584 * k + 2493820 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 2493820) = 6377292 * k + 1246910 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1246910) = 3188646 * k + 623455 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 623455) = 4782969 * k + 935183 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_6493 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (6493 + 32768 * k)) = 43046721 * k + 8530940 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (6493 + 32768 * k)) - 1) = 43046721 * k + 8530940 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6493 + 32768 * k) = 75497472 * k + 14961970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 14961970) = 37748736 * k + 7480985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 7480985) = 56623104 * k + 11221478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 11221478) = 28311552 * k + 5610739 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 5610739) = 42467328 * k + 8416109 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 8416109) = 63700992 * k + 12624164 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 12624164) = 31850496 * k + 6312082 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 6312082) = 15925248 * k + 3156041 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3156041) = 23887872 * k + 4734062 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 4734062) = 11943936 * k + 2367031 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 2367031) = 17915904 * k + 3550547 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 3550547) = 26873856 * k + 5325821 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 5325821) = 40310784 * k + 7988732 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 7988732) = 20155392 * k + 3994366 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 3994366) = 10077696 * k + 1997183 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1997183) = 15116544 * k + 2995775 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 2995775) = 22674816 * k + 4493663 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 4493663) = 34012224 * k + 6740495 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 6740495) = 51018336 * k + 10110743 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 10110743) = 76527504 * k + 15166115 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 15166115) = 114791256 * k + 22749173 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (114791256 * k + 22749173) = 172186884 * k + 34123760 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (172186884 * k + 34123760) = 86093442 * k + 17061880 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (86093442 * k + 17061880) = 43046721 * k + 8530940 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (6493 + 32768 * k)) - 1 = 679477248 * k + 134657729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 134657729) = 1019215872 * k + 201986594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 201986594) = 509607936 * k + 100993297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 100993297) = 764411904 * k + 151489946 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 151489946) = 382205952 * k + 75744973 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 75744973) = 573308928 * k + 113617460 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 113617460) = 286654464 * k + 56808730 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 56808730) = 143327232 * k + 28404365 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 28404365) = 214990848 * k + 42606548 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 42606548) = 107495424 * k + 21303274 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 21303274) = 53747712 * k + 10651637 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 10651637) = 80621568 * k + 15977456 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 15977456) = 40310784 * k + 7988728 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 7988728) = 20155392 * k + 3994364 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 3994364) = 10077696 * k + 1997182 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 1997182) = 5038848 * k + 998591 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 998591) = 7558272 * k + 1497887 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1497887) = 11337408 * k + 2246831 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2246831) = 17006112 * k + 3370247 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 3370247) = 25509168 * k + 5055371 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 5055371) = 38263752 * k + 7583057 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 7583057) = 57395628 * k + 11374586 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 11374586) = 28697814 * k + 5687293 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 5687293) = 43046721 * k + 8530940 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_7414 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (7414 + 32768 * k)) = 43046721 * k + 9740837 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (7414 + 32768 * k)) - 1) = 43046721 * k + 9740837 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7414 + 32768 * k) = 75497472 * k + 17083954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 17083954) = 37748736 * k + 8541977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 8541977) = 56623104 * k + 12812966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 12812966) = 28311552 * k + 6406483 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 6406483) = 42467328 * k + 9609725 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 9609725) = 63700992 * k + 14414588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 14414588) = 31850496 * k + 7207294 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 7207294) = 15925248 * k + 3603647 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3603647) = 23887872 * k + 5405471 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 5405471) = 35831808 * k + 8108207 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 8108207) = 53747712 * k + 12162311 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 12162311) = 80621568 * k + 18243467 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 18243467) = 120932352 * k + 27365201 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 27365201) = 181398528 * k + 41047802 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 41047802) = 90699264 * k + 20523901 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 20523901) = 136048896 * k + 30785852 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 30785852) = 68024448 * k + 15392926 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 15392926) = 34012224 * k + 7696463 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 7696463) = 51018336 * k + 11544695 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 11544695) = 76527504 * k + 17317043 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 17317043) = 114791256 * k + 25975565 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (114791256 * k + 25975565) = 172186884 * k + 38963348 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (172186884 * k + 38963348) = 86093442 * k + 19481674 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (86093442 * k + 19481674) = 43046721 * k + 9740837 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (7414 + 32768 * k)) - 1 = 679477248 * k + 153755585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 153755585) = 1019215872 * k + 230633378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 230633378) = 509607936 * k + 115316689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 115316689) = 764411904 * k + 172975034 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 172975034) = 382205952 * k + 86487517 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 86487517) = 573308928 * k + 129731276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 129731276) = 286654464 * k + 64865638 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 64865638) = 143327232 * k + 32432819 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 32432819) = 214990848 * k + 48649229 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 48649229) = 322486272 * k + 72973844 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 72973844) = 161243136 * k + 36486922 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 36486922) = 80621568 * k + 18243461 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 18243461) = 120932352 * k + 27365192 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 27365192) = 60466176 * k + 13682596 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 13682596) = 30233088 * k + 6841298 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 6841298) = 15116544 * k + 3420649 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 3420649) = 22674816 * k + 5130974 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 5130974) = 11337408 * k + 2565487 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2565487) = 17006112 * k + 3848231 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 3848231) = 25509168 * k + 5772347 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 5772347) = 38263752 * k + 8658521 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 8658521) = 57395628 * k + 12987782 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 12987782) = 28697814 * k + 6493891 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 6493891) = 43046721 * k + 9740837 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard11
