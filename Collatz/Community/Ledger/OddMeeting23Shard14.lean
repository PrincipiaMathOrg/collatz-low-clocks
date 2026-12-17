import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard14 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard14

open CollatzConjecture.QBDirectMeeting

theorem meet23_13401 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13401 + 32768 * k)) = 1594323 * k + 652070 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13401 + 32768 * k)) - 1) = 1594323 * k + 652070 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13401 + 32768 * k) = 75497472 * k + 30878002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 30878002) = 37748736 * k + 15439001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 15439001) = 56623104 * k + 23158502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 23158502) = 28311552 * k + 11579251 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11579251) = 42467328 * k + 17368877 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 17368877) = 63700992 * k + 26053316 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 26053316) = 31850496 * k + 13026658 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13026658) = 15925248 * k + 6513329 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6513329) = 23887872 * k + 9769994 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9769994) = 11943936 * k + 4884997 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4884997) = 17915904 * k + 7327496 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 7327496) = 8957952 * k + 3663748 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3663748) = 4478976 * k + 1831874 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1831874) = 2239488 * k + 915937 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 915937) = 3359232 * k + 1373906 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1373906) = 1679616 * k + 686953 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 686953) = 2519424 * k + 1030430 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1030430) = 1259712 * k + 515215 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 515215) = 1889568 * k + 772823 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 772823) = 2834352 * k + 1159235 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1159235) = 4251528 * k + 1738853 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1738853) = 6377292 * k + 2608280 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2608280) = 3188646 * k + 1304140 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1304140) = 1594323 * k + 652070 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13401 + 32768 * k)) - 1 = 679477248 * k + 277902017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 277902017) = 1019215872 * k + 416853026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 416853026) = 509607936 * k + 208426513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 208426513) = 764411904 * k + 312639770 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 312639770) = 382205952 * k + 156319885 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 156319885) = 573308928 * k + 234479828 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 234479828) = 286654464 * k + 117239914 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 117239914) = 143327232 * k + 58619957 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 58619957) = 214990848 * k + 87929936 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 87929936) = 107495424 * k + 43964968 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 43964968) = 53747712 * k + 21982484 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 21982484) = 26873856 * k + 10991242 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 10991242) = 13436928 * k + 5495621 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 5495621) = 20155392 * k + 8243432 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 8243432) = 10077696 * k + 4121716 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4121716) = 5038848 * k + 2060858 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2060858) = 2519424 * k + 1030429 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1030429) = 3779136 * k + 1545644 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1545644) = 1889568 * k + 772822 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 772822) = 944784 * k + 386411 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 386411) = 1417176 * k + 579617 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 579617) = 2125764 * k + 869426 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 869426) = 1062882 * k + 434713 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 434713) = 1594323 * k + 652070 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_13453 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13453 + 32768 * k)) = 1594323 * k + 654599 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13453 + 32768 * k)) - 1) = 1594323 * k + 654599 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13453 + 32768 * k) = 75497472 * k + 30997810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 30997810) = 37748736 * k + 15498905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 15498905) = 56623104 * k + 23248358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 23248358) = 28311552 * k + 11624179 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11624179) = 42467328 * k + 17436269 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 17436269) = 63700992 * k + 26154404 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 26154404) = 31850496 * k + 13077202 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13077202) = 15925248 * k + 6538601 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6538601) = 23887872 * k + 9807902 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9807902) = 11943936 * k + 4903951 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4903951) = 17915904 * k + 7355927 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 7355927) = 26873856 * k + 11033891 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 11033891) = 40310784 * k + 16550837 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 16550837) = 60466176 * k + 24826256 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 24826256) = 30233088 * k + 12413128 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 12413128) = 15116544 * k + 6206564 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 6206564) = 7558272 * k + 3103282 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3103282) = 3779136 * k + 1551641 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1551641) = 5668704 * k + 2327462 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2327462) = 2834352 * k + 1163731 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1163731) = 4251528 * k + 1745597 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1745597) = 6377292 * k + 2618396 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2618396) = 3188646 * k + 1309198 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1309198) = 1594323 * k + 654599 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13453 + 32768 * k)) - 1 = 679477248 * k + 278980289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 278980289) = 1019215872 * k + 418470434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 418470434) = 509607936 * k + 209235217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 209235217) = 764411904 * k + 313852826 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 313852826) = 382205952 * k + 156926413 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 156926413) = 573308928 * k + 235389620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 235389620) = 286654464 * k + 117694810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 117694810) = 143327232 * k + 58847405 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 58847405) = 214990848 * k + 88271108 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 88271108) = 107495424 * k + 44135554 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 44135554) = 53747712 * k + 22067777 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 22067777) = 80621568 * k + 33101666 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 33101666) = 40310784 * k + 16550833 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 16550833) = 60466176 * k + 24826250 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 24826250) = 30233088 * k + 12413125 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 12413125) = 45349632 * k + 18619688 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 18619688) = 22674816 * k + 9309844 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 9309844) = 11337408 * k + 4654922 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4654922) = 5668704 * k + 2327461 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2327461) = 8503056 * k + 3491192 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3491192) = 4251528 * k + 1745596 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1745596) = 2125764 * k + 872798 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 872798) = 1062882 * k + 436399 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 436399) = 1594323 * k + 654599 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_13537 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13537 + 32768 * k)) = 4782969 * k + 1976057 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13537 + 32768 * k)) - 1) = 4782969 * k + 1976057 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13537 + 32768 * k) = 75497472 * k + 31191346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 31191346) = 37748736 * k + 15595673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 15595673) = 56623104 * k + 23393510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 23393510) = 28311552 * k + 11696755 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11696755) = 42467328 * k + 17545133 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 17545133) = 63700992 * k + 26317700 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 26317700) = 31850496 * k + 13158850 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13158850) = 15925248 * k + 6579425 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6579425) = 23887872 * k + 9869138 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9869138) = 11943936 * k + 4934569 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4934569) = 17915904 * k + 7401854 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 7401854) = 8957952 * k + 3700927 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3700927) = 13436928 * k + 5551391 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 5551391) = 20155392 * k + 8327087 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 8327087) = 30233088 * k + 12490631 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 12490631) = 45349632 * k + 18735947 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 18735947) = 68024448 * k + 28103921 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 28103921) = 102036672 * k + 42155882 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 42155882) = 51018336 * k + 21077941 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 21077941) = 76527504 * k + 31616912 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 31616912) = 38263752 * k + 15808456 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 15808456) = 19131876 * k + 7904228 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 7904228) = 9565938 * k + 3952114 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3952114) = 4782969 * k + 1976057 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13537 + 32768 * k)) - 1 = 679477248 * k + 280722113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 280722113) = 1019215872 * k + 421083170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 421083170) = 509607936 * k + 210541585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 210541585) = 764411904 * k + 315812378 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 315812378) = 382205952 * k + 157906189 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 157906189) = 573308928 * k + 236859284 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 236859284) = 286654464 * k + 118429642 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 118429642) = 143327232 * k + 59214821 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 59214821) = 214990848 * k + 88822232 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 88822232) = 107495424 * k + 44411116 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 44411116) = 53747712 * k + 22205558 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 22205558) = 26873856 * k + 11102779 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 11102779) = 40310784 * k + 16654169 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 16654169) = 60466176 * k + 24981254 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 24981254) = 30233088 * k + 12490627 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 12490627) = 45349632 * k + 18735941 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 18735941) = 68024448 * k + 28103912 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 28103912) = 34012224 * k + 14051956 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 14051956) = 17006112 * k + 7025978 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7025978) = 8503056 * k + 3512989 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3512989) = 12754584 * k + 5269484 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 5269484) = 6377292 * k + 2634742 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2634742) = 3188646 * k + 1317371 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1317371) = 4782969 * k + 1976057 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_13929 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13929 + 32768 * k)) = 531441 * k + 225920 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13929 + 32768 * k)) - 1) = 531441 * k + 225920 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13929 + 32768 * k) = 75497472 * k + 32094514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 32094514) = 37748736 * k + 16047257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 16047257) = 56623104 * k + 24070886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 24070886) = 28311552 * k + 12035443 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 12035443) = 42467328 * k + 18053165 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 18053165) = 63700992 * k + 27079748 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 27079748) = 31850496 * k + 13539874 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13539874) = 15925248 * k + 6769937 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6769937) = 23887872 * k + 10154906 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 10154906) = 11943936 * k + 5077453 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5077453) = 17915904 * k + 7616180 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 7616180) = 8957952 * k + 3808090 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3808090) = 4478976 * k + 1904045 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1904045) = 6718464 * k + 2856068 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2856068) = 3359232 * k + 1428034 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1428034) = 1679616 * k + 714017 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 714017) = 2519424 * k + 1071026 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1071026) = 1259712 * k + 535513 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 535513) = 1889568 * k + 803270 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 803270) = 944784 * k + 401635 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 401635) = 1417176 * k + 602453 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 602453) = 2125764 * k + 903680 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 903680) = 1062882 * k + 451840 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 451840) = 531441 * k + 225920 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13929 + 32768 * k)) - 1 = 679477248 * k + 288850625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 288850625) = 1019215872 * k + 433275938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 433275938) = 509607936 * k + 216637969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 216637969) = 764411904 * k + 324956954 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 324956954) = 382205952 * k + 162478477 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 162478477) = 573308928 * k + 243717716 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 243717716) = 286654464 * k + 121858858 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 121858858) = 143327232 * k + 60929429 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 60929429) = 214990848 * k + 91394144 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 91394144) = 107495424 * k + 45697072 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 45697072) = 53747712 * k + 22848536 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 22848536) = 26873856 * k + 11424268 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 11424268) = 13436928 * k + 5712134 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 5712134) = 6718464 * k + 2856067 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2856067) = 10077696 * k + 4284101 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4284101) = 15116544 * k + 6426152 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 6426152) = 7558272 * k + 3213076 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3213076) = 3779136 * k + 1606538 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1606538) = 1889568 * k + 803269 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 803269) = 2834352 * k + 1204904 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1204904) = 1417176 * k + 602452 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 602452) = 708588 * k + 301226 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 301226) = 354294 * k + 150613 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 150613) = 531441 * k + 225920 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_14134 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (14134 + 32768 * k)) = 4782969 * k + 2063198 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (14134 + 32768 * k)) - 1) = 4782969 * k + 2063198 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14134 + 32768 * k) = 75497472 * k + 32566834 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 32566834) = 37748736 * k + 16283417 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 16283417) = 56623104 * k + 24425126 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 24425126) = 28311552 * k + 12212563 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 12212563) = 42467328 * k + 18318845 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 18318845) = 63700992 * k + 27478268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 27478268) = 31850496 * k + 13739134 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13739134) = 15925248 * k + 6869567 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6869567) = 23887872 * k + 10304351 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 10304351) = 35831808 * k + 15456527 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 15456527) = 53747712 * k + 23184791 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 23184791) = 80621568 * k + 34777187 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 34777187) = 120932352 * k + 52165781 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 52165781) = 181398528 * k + 78248672 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 78248672) = 90699264 * k + 39124336 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 39124336) = 45349632 * k + 19562168 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 19562168) = 22674816 * k + 9781084 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 9781084) = 11337408 * k + 4890542 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4890542) = 5668704 * k + 2445271 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2445271) = 8503056 * k + 3667907 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3667907) = 12754584 * k + 5501861 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 5501861) = 19131876 * k + 8252792 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 8252792) = 9565938 * k + 4126396 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4126396) = 4782969 * k + 2063198 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (14134 + 32768 * k)) - 1 = 679477248 * k + 293101505 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 293101505) = 1019215872 * k + 439652258 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 439652258) = 509607936 * k + 219826129 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 219826129) = 764411904 * k + 329739194 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 329739194) = 382205952 * k + 164869597 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 164869597) = 573308928 * k + 247304396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 247304396) = 286654464 * k + 123652198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 123652198) = 143327232 * k + 61826099 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 61826099) = 214990848 * k + 92739149 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 92739149) = 322486272 * k + 139108724 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 139108724) = 161243136 * k + 69554362 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 69554362) = 80621568 * k + 34777181 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 34777181) = 120932352 * k + 52165772 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 52165772) = 60466176 * k + 26082886 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 26082886) = 30233088 * k + 13041443 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 13041443) = 45349632 * k + 19562165 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 19562165) = 68024448 * k + 29343248 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 29343248) = 34012224 * k + 14671624 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 14671624) = 17006112 * k + 7335812 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7335812) = 8503056 * k + 3667906 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3667906) = 4251528 * k + 1833953 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1833953) = 6377292 * k + 2750930 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2750930) = 3188646 * k + 1375465 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1375465) = 4782969 * k + 2063198 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_14195 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (14195 + 32768 * k)) = 177147 * k + 76745 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (14195 + 32768 * k)) - 1) = 177147 * k + 76745 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14195 + 32768 * k) = 75497472 * k + 32707378 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 32707378) = 37748736 * k + 16353689 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 16353689) = 56623104 * k + 24530534 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 24530534) = 28311552 * k + 12265267 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 12265267) = 42467328 * k + 18397901 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 18397901) = 63700992 * k + 27596852 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 27596852) = 31850496 * k + 13798426 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13798426) = 15925248 * k + 6899213 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6899213) = 23887872 * k + 10348820 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 10348820) = 11943936 * k + 5174410 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5174410) = 5971968 * k + 2587205 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 2587205) = 8957952 * k + 3880808 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3880808) = 4478976 * k + 1940404 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1940404) = 2239488 * k + 970202 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 970202) = 1119744 * k + 485101 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 485101) = 1679616 * k + 727652 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 727652) = 839808 * k + 363826 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 363826) = 419904 * k + 181913 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (419904 * k + 181913) = 629856 * k + 272870 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 272870) = 314928 * k + 136435 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (314928 * k + 136435) = 472392 * k + 204653 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 204653) = 708588 * k + 306980 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 306980) = 354294 * k + 153490 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 153490) = 177147 * k + 76745 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (14195 + 32768 * k)) - 1 = 679477248 * k + 294366401 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 294366401) = 1019215872 * k + 441549602 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 441549602) = 509607936 * k + 220774801 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 220774801) = 764411904 * k + 331162202 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 331162202) = 382205952 * k + 165581101 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 165581101) = 573308928 * k + 248371652 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 248371652) = 286654464 * k + 124185826 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 124185826) = 143327232 * k + 62092913 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 62092913) = 214990848 * k + 93139370 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 93139370) = 107495424 * k + 46569685 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 46569685) = 161243136 * k + 69854528 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 69854528) = 80621568 * k + 34927264 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 34927264) = 40310784 * k + 17463632 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 17463632) = 20155392 * k + 8731816 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 8731816) = 10077696 * k + 4365908 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4365908) = 5038848 * k + 2182954 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2182954) = 2519424 * k + 1091477 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1091477) = 3779136 * k + 1637216 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1637216) = 1889568 * k + 818608 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 818608) = 944784 * k + 409304 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 409304) = 472392 * k + 204652 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 204652) = 236196 * k + 102326 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (236196 * k + 102326) = 118098 * k + 51163 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (118098 * k + 51163) = 177147 * k + 76745 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_14241 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (14241 + 32768 * k)) = 1594323 * k + 692939 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (14241 + 32768 * k)) - 1) = 1594323 * k + 692939 := by
  constructor
  · have arg_eq : 2098 + 2304 * (14241 + 32768 * k) = 75497472 * k + 32813362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 32813362) = 37748736 * k + 16406681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 16406681) = 56623104 * k + 24610022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 24610022) = 28311552 * k + 12305011 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 12305011) = 42467328 * k + 18457517 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 18457517) = 63700992 * k + 27686276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 27686276) = 31850496 * k + 13843138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 13843138) = 15925248 * k + 6921569 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6921569) = 23887872 * k + 10382354 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 10382354) = 11943936 * k + 5191177 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5191177) = 17915904 * k + 7786766 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 7786766) = 8957952 * k + 3893383 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3893383) = 13436928 * k + 5840075 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 5840075) = 20155392 * k + 8760113 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 8760113) = 30233088 * k + 13140170 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 13140170) = 15116544 * k + 6570085 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 6570085) = 22674816 * k + 9855128 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 9855128) = 11337408 * k + 4927564 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4927564) = 5668704 * k + 2463782 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2463782) = 2834352 * k + 1231891 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1231891) = 4251528 * k + 1847837 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1847837) = 6377292 * k + 2771756 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2771756) = 3188646 * k + 1385878 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1385878) = 1594323 * k + 692939 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (14241 + 32768 * k)) - 1 = 679477248 * k + 295320257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 295320257) = 1019215872 * k + 442980386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 442980386) = 509607936 * k + 221490193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 221490193) = 764411904 * k + 332235290 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 332235290) = 382205952 * k + 166117645 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 166117645) = 573308928 * k + 249176468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 249176468) = 286654464 * k + 124588234 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 124588234) = 143327232 * k + 62294117 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 62294117) = 214990848 * k + 93441176 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 93441176) = 107495424 * k + 46720588 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 46720588) = 53747712 * k + 23360294 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 23360294) = 26873856 * k + 11680147 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 11680147) = 40310784 * k + 17520221 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 17520221) = 60466176 * k + 26280332 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 26280332) = 30233088 * k + 13140166 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 13140166) = 15116544 * k + 6570083 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 6570083) = 22674816 * k + 9855125 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 9855125) = 34012224 * k + 14782688 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 14782688) = 17006112 * k + 7391344 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7391344) = 8503056 * k + 3695672 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3695672) = 4251528 * k + 1847836 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1847836) = 2125764 * k + 923918 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 923918) = 1062882 * k + 461959 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 461959) = 1594323 * k + 692939 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15142 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15142 + 32768 * k)) = 4782969 * k + 2210330 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15142 + 32768 * k)) - 1) = 4782969 * k + 2210330 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15142 + 32768 * k) = 75497472 * k + 34889266 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 34889266) = 37748736 * k + 17444633 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17444633) = 56623104 * k + 26166950 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26166950) = 28311552 * k + 13083475 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13083475) = 42467328 * k + 19625213 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 19625213) = 63700992 * k + 29437820 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 29437820) = 31850496 * k + 14718910 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 14718910) = 15925248 * k + 7359455 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7359455) = 23887872 * k + 11039183 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11039183) = 35831808 * k + 16558775 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 16558775) = 53747712 * k + 24838163 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 24838163) = 80621568 * k + 37257245 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 37257245) = 120932352 * k + 55885868 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 55885868) = 60466176 * k + 27942934 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 27942934) = 30233088 * k + 13971467 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 13971467) = 45349632 * k + 20957201 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 20957201) = 68024448 * k + 31435802 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 31435802) = 34012224 * k + 15717901 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 15717901) = 51018336 * k + 23576852 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 23576852) = 25509168 * k + 11788426 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 11788426) = 12754584 * k + 5894213 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 5894213) = 19131876 * k + 8841320 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 8841320) = 9565938 * k + 4420660 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4420660) = 4782969 * k + 2210330 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15142 + 32768 * k)) - 1 = 679477248 * k + 314003393 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 314003393) = 1019215872 * k + 471005090 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 471005090) = 509607936 * k + 235502545 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 235502545) = 764411904 * k + 353253818 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 353253818) = 382205952 * k + 176626909 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 176626909) = 573308928 * k + 264940364 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 264940364) = 286654464 * k + 132470182 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 132470182) = 143327232 * k + 66235091 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 66235091) = 214990848 * k + 99352637 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 99352637) = 322486272 * k + 149028956 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 149028956) = 161243136 * k + 74514478 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 74514478) = 80621568 * k + 37257239 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 37257239) = 120932352 * k + 55885859 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 55885859) = 181398528 * k + 83828789 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 83828789) = 272097792 * k + 125743184 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 125743184) = 136048896 * k + 62871592 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 62871592) = 68024448 * k + 31435796 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 31435796) = 34012224 * k + 15717898 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 15717898) = 17006112 * k + 7858949 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7858949) = 25509168 * k + 11788424 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 11788424) = 12754584 * k + 5894212 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 5894212) = 6377292 * k + 2947106 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2947106) = 3188646 * k + 1473553 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1473553) = 4782969 * k + 2210330 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15226 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15226 + 32768 * k)) = 1594323 * k + 740864 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15226 + 32768 * k)) - 1) = 1594323 * k + 740864 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15226 + 32768 * k) = 75497472 * k + 35082802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 35082802) = 37748736 * k + 17541401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17541401) = 56623104 * k + 26312102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26312102) = 28311552 * k + 13156051 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13156051) = 42467328 * k + 19734077 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 19734077) = 63700992 * k + 29601116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 29601116) = 31850496 * k + 14800558 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 14800558) = 15925248 * k + 7400279 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7400279) = 23887872 * k + 11100419 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11100419) = 35831808 * k + 16650629 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 16650629) = 53747712 * k + 24975944 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 24975944) = 26873856 * k + 12487972 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 12487972) = 13436928 * k + 6243986 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6243986) = 6718464 * k + 3121993 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3121993) = 10077696 * k + 4682990 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4682990) = 5038848 * k + 2341495 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2341495) = 7558272 * k + 3512243 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3512243) = 11337408 * k + 5268365 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5268365) = 17006112 * k + 7902548 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7902548) = 8503056 * k + 3951274 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3951274) = 4251528 * k + 1975637 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1975637) = 6377292 * k + 2963456 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2963456) = 3188646 * k + 1481728 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1481728) = 1594323 * k + 740864 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15226 + 32768 * k)) - 1 = 679477248 * k + 315745217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 315745217) = 1019215872 * k + 473617826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 473617826) = 509607936 * k + 236808913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 236808913) = 764411904 * k + 355213370 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 355213370) = 382205952 * k + 177606685 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 177606685) = 573308928 * k + 266410028 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 266410028) = 286654464 * k + 133205014 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 133205014) = 143327232 * k + 66602507 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 66602507) = 214990848 * k + 99903761 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 99903761) = 322486272 * k + 149855642 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 149855642) = 161243136 * k + 74927821 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 74927821) = 241864704 * k + 112391732 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 112391732) = 120932352 * k + 56195866 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 56195866) = 60466176 * k + 28097933 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28097933) = 90699264 * k + 42146900 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 42146900) = 45349632 * k + 21073450 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 21073450) = 22674816 * k + 10536725 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10536725) = 34012224 * k + 15805088 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 15805088) = 17006112 * k + 7902544 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 7902544) = 8503056 * k + 3951272 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3951272) = 4251528 * k + 1975636 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1975636) = 2125764 * k + 987818 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 987818) = 1062882 * k + 493909 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 493909) = 1594323 * k + 740864 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15381 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15381 + 32768 * k)) = 1594323 * k + 748406 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15381 + 32768 * k)) - 1) = 1594323 * k + 748406 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15381 + 32768 * k) = 75497472 * k + 35439922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 35439922) = 37748736 * k + 17719961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17719961) = 56623104 * k + 26579942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26579942) = 28311552 * k + 13289971 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13289971) = 42467328 * k + 19934957 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 19934957) = 63700992 * k + 29902436 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 29902436) = 31850496 * k + 14951218 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 14951218) = 15925248 * k + 7475609 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7475609) = 23887872 * k + 11213414 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11213414) = 11943936 * k + 5606707 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5606707) = 17915904 * k + 8410061 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8410061) = 26873856 * k + 12615092 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 12615092) = 13436928 * k + 6307546 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6307546) = 6718464 * k + 3153773 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3153773) = 10077696 * k + 4730660 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4730660) = 5038848 * k + 2365330 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2365330) = 2519424 * k + 1182665 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1182665) = 3779136 * k + 1773998 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1773998) = 1889568 * k + 886999 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 886999) = 2834352 * k + 1330499 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1330499) = 4251528 * k + 1995749 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1995749) = 6377292 * k + 2993624 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2993624) = 3188646 * k + 1496812 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1496812) = 1594323 * k + 748406 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15381 + 32768 * k)) - 1 = 679477248 * k + 318959297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 318959297) = 1019215872 * k + 478438946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 478438946) = 509607936 * k + 239219473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 239219473) = 764411904 * k + 358829210 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 358829210) = 382205952 * k + 179414605 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 179414605) = 573308928 * k + 269121908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 269121908) = 286654464 * k + 134560954 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 134560954) = 143327232 * k + 67280477 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 67280477) = 214990848 * k + 100920716 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 100920716) = 107495424 * k + 50460358 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 50460358) = 53747712 * k + 25230179 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25230179) = 80621568 * k + 37845269 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 37845269) = 120932352 * k + 56767904 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 56767904) = 60466176 * k + 28383952 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28383952) = 30233088 * k + 14191976 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14191976) = 15116544 * k + 7095988 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7095988) = 7558272 * k + 3547994 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3547994) = 3779136 * k + 1773997 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1773997) = 5668704 * k + 2660996 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2660996) = 2834352 * k + 1330498 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1330498) = 1417176 * k + 665249 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 665249) = 2125764 * k + 997874 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 997874) = 1062882 * k + 498937 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 498937) = 1594323 * k + 748406 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15409 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15409 + 32768 * k)) = 531441 * k + 249923 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15409 + 32768 * k)) - 1) = 531441 * k + 249923 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15409 + 32768 * k) = 75497472 * k + 35504434 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 35504434) = 37748736 * k + 17752217 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17752217) = 56623104 * k + 26628326 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26628326) = 28311552 * k + 13314163 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13314163) = 42467328 * k + 19971245 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 19971245) = 63700992 * k + 29956868 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 29956868) = 31850496 * k + 14978434 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 14978434) = 15925248 * k + 7489217 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7489217) = 23887872 * k + 11233826 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11233826) = 11943936 * k + 5616913 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5616913) = 17915904 * k + 8425370 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8425370) = 8957952 * k + 4212685 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4212685) = 13436928 * k + 6319028 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6319028) = 6718464 * k + 3159514 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3159514) = 3359232 * k + 1579757 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1579757) = 5038848 * k + 2369636 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2369636) = 2519424 * k + 1184818 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1184818) = 1259712 * k + 592409 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 592409) = 1889568 * k + 888614 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 888614) = 944784 * k + 444307 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 444307) = 1417176 * k + 666461 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 666461) = 2125764 * k + 999692 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 999692) = 1062882 * k + 499846 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 499846) = 531441 * k + 249923 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15409 + 32768 * k)) - 1 = 679477248 * k + 319539905 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 319539905) = 1019215872 * k + 479309858 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 479309858) = 509607936 * k + 239654929 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 239654929) = 764411904 * k + 359482394 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 359482394) = 382205952 * k + 179741197 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 179741197) = 573308928 * k + 269611796 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 269611796) = 286654464 * k + 134805898 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 134805898) = 143327232 * k + 67402949 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 67402949) = 214990848 * k + 101104424 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 101104424) = 107495424 * k + 50552212 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 50552212) = 53747712 * k + 25276106 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25276106) = 26873856 * k + 12638053 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 12638053) = 40310784 * k + 18957080 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 18957080) = 20155392 * k + 9478540 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9478540) = 10077696 * k + 4739270 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4739270) = 5038848 * k + 2369635 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2369635) = 7558272 * k + 3554453 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3554453) = 11337408 * k + 5331680 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5331680) = 5668704 * k + 2665840 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2665840) = 2834352 * k + 1332920 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1332920) = 1417176 * k + 666460 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 666460) = 708588 * k + 333230 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 333230) = 354294 * k + 166615 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 166615) = 531441 * k + 249923 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15430 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15430 + 32768 * k)) = 14348907 * k + 6757103 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15430 + 32768 * k)) - 1) = 14348907 * k + 6757103 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15430 + 32768 * k) = 75497472 * k + 35552818 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 35552818) = 37748736 * k + 17776409 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17776409) = 56623104 * k + 26664614 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26664614) = 28311552 * k + 13332307 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13332307) = 42467328 * k + 19998461 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 19998461) = 63700992 * k + 29997692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 29997692) = 31850496 * k + 14998846 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 14998846) = 15925248 * k + 7499423 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7499423) = 23887872 * k + 11249135 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11249135) = 35831808 * k + 16873703 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 16873703) = 53747712 * k + 25310555 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25310555) = 80621568 * k + 37965833 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 37965833) = 120932352 * k + 56948750 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 56948750) = 60466176 * k + 28474375 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28474375) = 90699264 * k + 42711563 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 42711563) = 136048896 * k + 64067345 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 64067345) = 204073344 * k + 96101018 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (204073344 * k + 96101018) = 102036672 * k + 48050509 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 48050509) = 153055008 * k + 72075764 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (153055008 * k + 72075764) = 76527504 * k + 36037882 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 36037882) = 38263752 * k + 18018941 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 18018941) = 57395628 * k + 27028412 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 27028412) = 28697814 * k + 13514206 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 13514206) = 14348907 * k + 6757103 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15430 + 32768 * k)) - 1 = 679477248 * k + 319975361 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 319975361) = 1019215872 * k + 479963042 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 479963042) = 509607936 * k + 239981521 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 239981521) = 764411904 * k + 359972282 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 359972282) = 382205952 * k + 179986141 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 179986141) = 573308928 * k + 269979212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 269979212) = 286654464 * k + 134989606 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 134989606) = 143327232 * k + 67494803 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 67494803) = 214990848 * k + 101242205 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 101242205) = 322486272 * k + 151863308 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 151863308) = 161243136 * k + 75931654 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 75931654) = 80621568 * k + 37965827 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 37965827) = 120932352 * k + 56948741 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 56948741) = 181398528 * k + 85423112 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 85423112) = 90699264 * k + 42711556 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 42711556) = 45349632 * k + 21355778 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 21355778) = 22674816 * k + 10677889 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10677889) = 34012224 * k + 16016834 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 16016834) = 17006112 * k + 8008417 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8008417) = 25509168 * k + 12012626 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 12012626) = 12754584 * k + 6006313 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6006313) = 19131876 * k + 9009470 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9009470) = 9565938 * k + 4504735 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4504735) = 14348907 * k + 6757103 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15482 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15482 + 32768 * k)) = 1594323 * k + 753320 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15482 + 32768 * k)) - 1) = 1594323 * k + 753320 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15482 + 32768 * k) = 75497472 * k + 35672626 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 35672626) = 37748736 * k + 17836313 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 17836313) = 56623104 * k + 26754470 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 26754470) = 28311552 * k + 13377235 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13377235) = 42467328 * k + 20065853 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20065853) = 63700992 * k + 30098780 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30098780) = 31850496 * k + 15049390 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15049390) = 15925248 * k + 7524695 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7524695) = 23887872 * k + 11287043 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11287043) = 35831808 * k + 16930565 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 16930565) = 53747712 * k + 25395848 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25395848) = 26873856 * k + 12697924 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 12697924) = 13436928 * k + 6348962 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6348962) = 6718464 * k + 3174481 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3174481) = 10077696 * k + 4761722 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4761722) = 5038848 * k + 2380861 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2380861) = 7558272 * k + 3571292 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3571292) = 3779136 * k + 1785646 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1785646) = 1889568 * k + 892823 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 892823) = 2834352 * k + 1339235 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1339235) = 4251528 * k + 2008853 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2008853) = 6377292 * k + 3013280 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3013280) = 3188646 * k + 1506640 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1506640) = 1594323 * k + 753320 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15482 + 32768 * k)) - 1 = 679477248 * k + 321053633 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 321053633) = 1019215872 * k + 481580450 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 481580450) = 509607936 * k + 240790225 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 240790225) = 764411904 * k + 361185338 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 361185338) = 382205952 * k + 180592669 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 180592669) = 573308928 * k + 270889004 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 270889004) = 286654464 * k + 135444502 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 135444502) = 143327232 * k + 67722251 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 67722251) = 214990848 * k + 101583377 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 101583377) = 322486272 * k + 152375066 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 152375066) = 161243136 * k + 76187533 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 76187533) = 241864704 * k + 114281300 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 114281300) = 120932352 * k + 57140650 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 57140650) = 60466176 * k + 28570325 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28570325) = 90699264 * k + 42855488 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 42855488) = 45349632 * k + 21427744 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 21427744) = 22674816 * k + 10713872 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10713872) = 11337408 * k + 5356936 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5356936) = 5668704 * k + 2678468 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2678468) = 2834352 * k + 1339234 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1339234) = 1417176 * k + 669617 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 669617) = 2125764 * k + 1004426 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1004426) = 1062882 * k + 502213 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 502213) = 1594323 * k + 753320 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15646 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15646 + 32768 * k)) = 43046721 * k + 20555066 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15646 + 32768 * k)) - 1) = 43046721 * k + 20555066 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15646 + 32768 * k) = 75497472 * k + 36050482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 36050482) = 37748736 * k + 18025241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18025241) = 56623104 * k + 27037862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27037862) = 28311552 * k + 13518931 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13518931) = 42467328 * k + 20278397 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20278397) = 63700992 * k + 30417596 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30417596) = 31850496 * k + 15208798 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15208798) = 15925248 * k + 7604399 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7604399) = 23887872 * k + 11406599 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11406599) = 35831808 * k + 17109899 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17109899) = 53747712 * k + 25664849 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25664849) = 80621568 * k + 38497274 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38497274) = 40310784 * k + 19248637 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19248637) = 60466176 * k + 28872956 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28872956) = 30233088 * k + 14436478 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14436478) = 15116544 * k + 7218239 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7218239) = 22674816 * k + 10827359 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10827359) = 34012224 * k + 16241039 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 16241039) = 51018336 * k + 24361559 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 24361559) = 76527504 * k + 36542339 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 36542339) = 114791256 * k + 54813509 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (114791256 * k + 54813509) = 172186884 * k + 82220264 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (172186884 * k + 82220264) = 86093442 * k + 41110132 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (86093442 * k + 41110132) = 43046721 * k + 20555066 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15646 + 32768 * k)) - 1 = 679477248 * k + 324454337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 324454337) = 1019215872 * k + 486681506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 486681506) = 509607936 * k + 243340753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 243340753) = 764411904 * k + 365011130 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 365011130) = 382205952 * k + 182505565 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 182505565) = 573308928 * k + 273758348 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 273758348) = 286654464 * k + 136879174 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 136879174) = 143327232 * k + 68439587 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 68439587) = 214990848 * k + 102659381 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 102659381) = 322486272 * k + 153989072 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 153989072) = 161243136 * k + 76994536 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 76994536) = 80621568 * k + 38497268 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38497268) = 40310784 * k + 19248634 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19248634) = 20155392 * k + 9624317 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9624317) = 30233088 * k + 14436476 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14436476) = 15116544 * k + 7218238 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7218238) = 7558272 * k + 3609119 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3609119) = 11337408 * k + 5413679 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5413679) = 17006112 * k + 8120519 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8120519) = 25509168 * k + 12180779 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 12180779) = 38263752 * k + 18271169 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 18271169) = 57395628 * k + 27406754 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 27406754) = 28697814 * k + 13703377 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 13703377) = 43046721 * k + 20555066 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15694 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15694 + 32768 * k)) = 14348907 * k + 6872708 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15694 + 32768 * k)) - 1) = 14348907 * k + 6872708 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15694 + 32768 * k) = 75497472 * k + 36161074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 36161074) = 37748736 * k + 18080537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18080537) = 56623104 * k + 27120806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27120806) = 28311552 * k + 13560403 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13560403) = 42467328 * k + 20340605 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20340605) = 63700992 * k + 30510908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30510908) = 31850496 * k + 15255454 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15255454) = 15925248 * k + 7627727 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7627727) = 23887872 * k + 11441591 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11441591) = 35831808 * k + 17162387 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17162387) = 53747712 * k + 25743581 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25743581) = 80621568 * k + 38615372 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38615372) = 40310784 * k + 19307686 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19307686) = 20155392 * k + 9653843 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9653843) = 30233088 * k + 14480765 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14480765) = 45349632 * k + 21721148 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 21721148) = 22674816 * k + 10860574 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10860574) = 11337408 * k + 5430287 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5430287) = 17006112 * k + 8145431 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8145431) = 25509168 * k + 12218147 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 12218147) = 38263752 * k + 18327221 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 18327221) = 57395628 * k + 27490832 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 27490832) = 28697814 * k + 13745416 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 13745416) = 14348907 * k + 6872708 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15694 + 32768 * k)) - 1 = 679477248 * k + 325449665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 325449665) = 1019215872 * k + 488174498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 488174498) = 509607936 * k + 244087249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 244087249) = 764411904 * k + 366130874 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 366130874) = 382205952 * k + 183065437 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 183065437) = 573308928 * k + 274598156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 274598156) = 286654464 * k + 137299078 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 137299078) = 143327232 * k + 68649539 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 68649539) = 214990848 * k + 102974309 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 102974309) = 322486272 * k + 154461464 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 154461464) = 161243136 * k + 77230732 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 77230732) = 80621568 * k + 38615366 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38615366) = 40310784 * k + 19307683 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19307683) = 60466176 * k + 28961525 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 28961525) = 90699264 * k + 43442288 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 43442288) = 45349632 * k + 21721144 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 21721144) = 22674816 * k + 10860572 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 10860572) = 11337408 * k + 5430286 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5430286) = 5668704 * k + 2715143 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2715143) = 8503056 * k + 4072715 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4072715) = 12754584 * k + 6109073 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6109073) = 19131876 * k + 9163610 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9163610) = 9565938 * k + 4581805 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4581805) = 14348907 * k + 6872708 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard14
