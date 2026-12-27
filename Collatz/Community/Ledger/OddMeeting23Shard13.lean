import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard13 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard13

open CollatzConjecture.QBDirectMeeting

theorem meet23_10979 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (10979 + 32768 * k)) = 531441 * k + 178076 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (10979 + 32768 * k)) - 1) = 531441 * k + 178076 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10979 + 32768 * k) = 75497472 * k + 25297714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 25297714) = 37748736 * k + 12648857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 12648857) = 56623104 * k + 18973286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 18973286) = 28311552 * k + 9486643 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 9486643) = 42467328 * k + 14229965 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 14229965) = 63700992 * k + 21344948 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 21344948) = 31850496 * k + 10672474 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 10672474) = 15925248 * k + 5336237 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5336237) = 23887872 * k + 8004356 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8004356) = 11943936 * k + 4002178 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4002178) = 5971968 * k + 2001089 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 2001089) = 8957952 * k + 3001634 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3001634) = 4478976 * k + 1500817 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1500817) = 6718464 * k + 2251226 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2251226) = 3359232 * k + 1125613 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1125613) = 5038848 * k + 1688420 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1688420) = 2519424 * k + 844210 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 844210) = 1259712 * k + 422105 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 422105) = 1889568 * k + 633158 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 633158) = 944784 * k + 316579 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 316579) = 1417176 * k + 474869 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 474869) = 2125764 * k + 712304 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 712304) = 1062882 * k + 356152 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 356152) = 531441 * k + 178076 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (10979 + 32768 * k)) - 1 = 679477248 * k + 227679425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 227679425) = 1019215872 * k + 341519138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 341519138) = 509607936 * k + 170759569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 170759569) = 764411904 * k + 256139354 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 256139354) = 382205952 * k + 128069677 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 128069677) = 573308928 * k + 192104516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 192104516) = 286654464 * k + 96052258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 96052258) = 143327232 * k + 48026129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 48026129) = 214990848 * k + 72039194 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 72039194) = 107495424 * k + 36019597 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 36019597) = 161243136 * k + 54029396 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 54029396) = 80621568 * k + 27014698 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 27014698) = 40310784 * k + 13507349 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 13507349) = 60466176 * k + 20261024 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 20261024) = 30233088 * k + 10130512 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10130512) = 15116544 * k + 5065256 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5065256) = 7558272 * k + 2532628 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2532628) = 3779136 * k + 1266314 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1266314) = 1889568 * k + 633157 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 633157) = 2834352 * k + 949736 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 949736) = 1417176 * k + 474868 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 474868) = 708588 * k + 237434 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 237434) = 354294 * k + 118717 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 118717) = 531441 * k + 178076 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11323 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11323 + 32768 * k)) = 1594323 * k + 550964 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11323 + 32768 * k)) - 1) = 1594323 * k + 550964 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11323 + 32768 * k) = 75497472 * k + 26090290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 26090290) = 37748736 * k + 13045145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13045145) = 56623104 * k + 19567718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 19567718) = 28311552 * k + 9783859 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 9783859) = 42467328 * k + 14675789 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 14675789) = 63700992 * k + 22013684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22013684) = 31850496 * k + 11006842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11006842) = 15925248 * k + 5503421 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5503421) = 23887872 * k + 8255132 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8255132) = 11943936 * k + 4127566 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4127566) = 5971968 * k + 2063783 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 2063783) = 8957952 * k + 3095675 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3095675) = 13436928 * k + 4643513 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4643513) = 20155392 * k + 6965270 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6965270) = 10077696 * k + 3482635 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3482635) = 15116544 * k + 5223953 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5223953) = 22674816 * k + 7835930 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 7835930) = 11337408 * k + 3917965 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3917965) = 17006112 * k + 5876948 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5876948) = 8503056 * k + 2938474 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2938474) = 4251528 * k + 1469237 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1469237) = 6377292 * k + 2203856 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2203856) = 3188646 * k + 1101928 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1101928) = 1594323 * k + 550964 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11323 + 32768 * k)) - 1 = 679477248 * k + 234812609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 234812609) = 1019215872 * k + 352218914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 352218914) = 509607936 * k + 176109457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 176109457) = 764411904 * k + 264164186 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 264164186) = 382205952 * k + 132082093 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 132082093) = 573308928 * k + 198123140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 198123140) = 286654464 * k + 99061570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 99061570) = 143327232 * k + 49530785 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 49530785) = 214990848 * k + 74296178 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 74296178) = 107495424 * k + 37148089 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 37148089) = 161243136 * k + 55722134 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 55722134) = 80621568 * k + 27861067 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 27861067) = 120932352 * k + 41791601 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 41791601) = 181398528 * k + 62687402 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 62687402) = 90699264 * k + 31343701 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 31343701) = 136048896 * k + 47015552 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 47015552) = 68024448 * k + 23507776 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 23507776) = 34012224 * k + 11753888 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 11753888) = 17006112 * k + 5876944 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5876944) = 8503056 * k + 2938472 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2938472) = 4251528 * k + 1469236 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1469236) = 2125764 * k + 734618 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 734618) = 1062882 * k + 367309 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 367309) = 1594323 * k + 550964 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11358 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11358 + 32768 * k)) = 4782969 * k + 1658000 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11358 + 32768 * k)) - 1) = 4782969 * k + 1658000 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11358 + 32768 * k) = 75497472 * k + 26170930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 26170930) = 37748736 * k + 13085465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13085465) = 56623104 * k + 19628198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 19628198) = 28311552 * k + 9814099 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 9814099) = 42467328 * k + 14721149 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 14721149) = 63700992 * k + 22081724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22081724) = 31850496 * k + 11040862 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11040862) = 15925248 * k + 5520431 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5520431) = 23887872 * k + 8280647 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8280647) = 35831808 * k + 12420971 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 12420971) = 53747712 * k + 18631457 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 18631457) = 80621568 * k + 27947186 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 27947186) = 40310784 * k + 13973593 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 13973593) = 60466176 * k + 20960390 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 20960390) = 30233088 * k + 10480195 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10480195) = 45349632 * k + 15720293 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 15720293) = 68024448 * k + 23580440 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 23580440) = 34012224 * k + 11790220 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 11790220) = 17006112 * k + 5895110 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5895110) = 8503056 * k + 2947555 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2947555) = 12754584 * k + 4421333 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4421333) = 19131876 * k + 6632000 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 6632000) = 9565938 * k + 3316000 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3316000) = 4782969 * k + 1658000 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11358 + 32768 * k)) - 1 = 679477248 * k + 235538369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 235538369) = 1019215872 * k + 353307554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 353307554) = 509607936 * k + 176653777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 176653777) = 764411904 * k + 264980666 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 264980666) = 382205952 * k + 132490333 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 132490333) = 573308928 * k + 198735500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 198735500) = 286654464 * k + 99367750 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 99367750) = 143327232 * k + 49683875 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 49683875) = 214990848 * k + 74525813 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 74525813) = 322486272 * k + 111788720 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 111788720) = 161243136 * k + 55894360 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 55894360) = 80621568 * k + 27947180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 27947180) = 40310784 * k + 13973590 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 13973590) = 20155392 * k + 6986795 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6986795) = 30233088 * k + 10480193 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10480193) = 45349632 * k + 15720290 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 15720290) = 22674816 * k + 7860145 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 7860145) = 34012224 * k + 11790218 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 11790218) = 17006112 * k + 5895109 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5895109) = 25509168 * k + 8842664 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 8842664) = 12754584 * k + 4421332 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4421332) = 6377292 * k + 2210666 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2210666) = 3188646 * k + 1105333 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1105333) = 4782969 * k + 1658000 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11387 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11387 + 32768 * k)) = 1594323 * k + 554078 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11387 + 32768 * k)) - 1) = 1594323 * k + 554078 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11387 + 32768 * k) = 75497472 * k + 26237746 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 26237746) = 37748736 * k + 13118873 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13118873) = 56623104 * k + 19678310 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 19678310) = 28311552 * k + 9839155 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 9839155) = 42467328 * k + 14758733 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 14758733) = 63700992 * k + 22138100 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22138100) = 31850496 * k + 11069050 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11069050) = 15925248 * k + 5534525 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5534525) = 23887872 * k + 8301788 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8301788) = 11943936 * k + 4150894 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4150894) = 5971968 * k + 2075447 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 2075447) = 8957952 * k + 3113171 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3113171) = 13436928 * k + 4669757 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4669757) = 20155392 * k + 7004636 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7004636) = 10077696 * k + 3502318 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3502318) = 5038848 * k + 1751159 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1751159) = 7558272 * k + 2626739 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2626739) = 11337408 * k + 3940109 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3940109) = 17006112 * k + 5910164 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5910164) = 8503056 * k + 2955082 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2955082) = 4251528 * k + 1477541 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1477541) = 6377292 * k + 2216312 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2216312) = 3188646 * k + 1108156 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1108156) = 1594323 * k + 554078 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11387 + 32768 * k)) - 1 = 679477248 * k + 236139713 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 236139713) = 1019215872 * k + 354209570 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 354209570) = 509607936 * k + 177104785 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 177104785) = 764411904 * k + 265657178 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 265657178) = 382205952 * k + 132828589 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 132828589) = 573308928 * k + 199242884 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 199242884) = 286654464 * k + 99621442 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 99621442) = 143327232 * k + 49810721 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 49810721) = 214990848 * k + 74716082 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 74716082) = 107495424 * k + 37358041 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 37358041) = 161243136 * k + 56037062 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 56037062) = 80621568 * k + 28018531 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 28018531) = 120932352 * k + 42027797 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 42027797) = 181398528 * k + 63041696 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 63041696) = 90699264 * k + 31520848 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 31520848) = 45349632 * k + 15760424 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 15760424) = 22674816 * k + 7880212 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 7880212) = 11337408 * k + 3940106 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3940106) = 5668704 * k + 1970053 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1970053) = 8503056 * k + 2955080 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2955080) = 4251528 * k + 1477540 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1477540) = 2125764 * k + 738770 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 738770) = 1062882 * k + 369385 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 369385) = 1594323 * k + 554078 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11605 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11605 + 32768 * k)) = 4782969 * k + 1694054 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11605 + 32768 * k)) - 1) = 4782969 * k + 1694054 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11605 + 32768 * k) = 75497472 * k + 26740018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 26740018) = 37748736 * k + 13370009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13370009) = 56623104 * k + 20055014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 20055014) = 28311552 * k + 10027507 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10027507) = 42467328 * k + 15041261 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 15041261) = 63700992 * k + 22561892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22561892) = 31850496 * k + 11280946 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11280946) = 15925248 * k + 5640473 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5640473) = 23887872 * k + 8460710 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8460710) = 11943936 * k + 4230355 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4230355) = 17915904 * k + 6345533 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 6345533) = 26873856 * k + 9518300 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 9518300) = 13436928 * k + 4759150 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4759150) = 6718464 * k + 2379575 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2379575) = 10077696 * k + 3569363 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3569363) = 15116544 * k + 5354045 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5354045) = 22674816 * k + 8031068 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8031068) = 11337408 * k + 4015534 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4015534) = 5668704 * k + 2007767 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2007767) = 8503056 * k + 3011651 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3011651) = 12754584 * k + 4517477 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4517477) = 19131876 * k + 6776216 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 6776216) = 9565938 * k + 3388108 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3388108) = 4782969 * k + 1694054 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11605 + 32768 * k)) - 1 = 679477248 * k + 240660161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 240660161) = 1019215872 * k + 360990242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 360990242) = 509607936 * k + 180495121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 180495121) = 764411904 * k + 270742682 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 270742682) = 382205952 * k + 135371341 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 135371341) = 573308928 * k + 203057012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 203057012) = 286654464 * k + 101528506 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 101528506) = 143327232 * k + 50764253 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 50764253) = 214990848 * k + 76146380 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 76146380) = 107495424 * k + 38073190 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 38073190) = 53747712 * k + 19036595 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 19036595) = 80621568 * k + 28554893 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 28554893) = 120932352 * k + 42832340 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 42832340) = 60466176 * k + 21416170 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 21416170) = 30233088 * k + 10708085 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10708085) = 45349632 * k + 16062128 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 16062128) = 22674816 * k + 8031064 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8031064) = 11337408 * k + 4015532 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4015532) = 5668704 * k + 2007766 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2007766) = 2834352 * k + 1003883 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1003883) = 4251528 * k + 1505825 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1505825) = 6377292 * k + 2258738 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2258738) = 3188646 * k + 1129369 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1129369) = 4782969 * k + 1694054 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11633 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11633 + 32768 * k)) = 1594323 * k + 566048 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11633 + 32768 * k)) - 1) = 1594323 * k + 566048 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11633 + 32768 * k) = 75497472 * k + 26804530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 26804530) = 37748736 * k + 13402265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13402265) = 56623104 * k + 20103398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 20103398) = 28311552 * k + 10051699 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10051699) = 42467328 * k + 15077549 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 15077549) = 63700992 * k + 22616324 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22616324) = 31850496 * k + 11308162 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11308162) = 15925248 * k + 5654081 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5654081) = 23887872 * k + 8481122 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8481122) = 11943936 * k + 4240561 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4240561) = 17915904 * k + 6360842 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 6360842) = 8957952 * k + 3180421 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3180421) = 13436928 * k + 4770632 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4770632) = 6718464 * k + 2385316 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2385316) = 3359232 * k + 1192658 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1192658) = 1679616 * k + 596329 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 596329) = 2519424 * k + 894494 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 894494) = 1259712 * k + 447247 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 447247) = 1889568 * k + 670871 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 670871) = 2834352 * k + 1006307 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1006307) = 4251528 * k + 1509461 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1509461) = 6377292 * k + 2264192 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2264192) = 3188646 * k + 1132096 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1132096) = 1594323 * k + 566048 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11633 + 32768 * k)) - 1 = 679477248 * k + 241240769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 241240769) = 1019215872 * k + 361861154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 361861154) = 509607936 * k + 180930577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 180930577) = 764411904 * k + 271395866 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 271395866) = 382205952 * k + 135697933 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 135697933) = 573308928 * k + 203546900 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 203546900) = 286654464 * k + 101773450 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 101773450) = 143327232 * k + 50886725 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 50886725) = 214990848 * k + 76330088 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 76330088) = 107495424 * k + 38165044 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 38165044) = 53747712 * k + 19082522 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 19082522) = 26873856 * k + 9541261 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 9541261) = 40310784 * k + 14311892 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 14311892) = 20155392 * k + 7155946 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7155946) = 10077696 * k + 3577973 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3577973) = 15116544 * k + 5366960 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5366960) = 7558272 * k + 2683480 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2683480) = 3779136 * k + 1341740 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1341740) = 1889568 * k + 670870 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 670870) = 944784 * k + 335435 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 335435) = 1417176 * k + 503153 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 503153) = 2125764 * k + 754730 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 754730) = 1062882 * k + 377365 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 377365) = 1594323 * k + 566048 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11749 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11749 + 32768 * k)) = 1594323 * k + 571691 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11749 + 32768 * k)) - 1) = 1594323 * k + 571691 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11749 + 32768 * k) = 75497472 * k + 27071794 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 27071794) = 37748736 * k + 13535897 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13535897) = 56623104 * k + 20303846 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 20303846) = 28311552 * k + 10151923 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10151923) = 42467328 * k + 15227885 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 15227885) = 63700992 * k + 22841828 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22841828) = 31850496 * k + 11420914 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11420914) = 15925248 * k + 5710457 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5710457) = 23887872 * k + 8565686 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8565686) = 11943936 * k + 4282843 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4282843) = 17915904 * k + 6424265 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 6424265) = 26873856 * k + 9636398 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 9636398) = 13436928 * k + 4818199 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4818199) = 20155392 * k + 7227299 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7227299) = 30233088 * k + 10840949 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10840949) = 45349632 * k + 16261424 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 16261424) = 22674816 * k + 8130712 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8130712) = 11337408 * k + 4065356 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4065356) = 5668704 * k + 2032678 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2032678) = 2834352 * k + 1016339 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1016339) = 4251528 * k + 1524509 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1524509) = 6377292 * k + 2286764 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2286764) = 3188646 * k + 1143382 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1143382) = 1594323 * k + 571691 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11749 + 32768 * k)) - 1 = 679477248 * k + 243646145 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 243646145) = 1019215872 * k + 365469218 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 365469218) = 509607936 * k + 182734609 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 182734609) = 764411904 * k + 274101914 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 274101914) = 382205952 * k + 137050957 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 137050957) = 573308928 * k + 205576436 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 205576436) = 286654464 * k + 102788218 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 102788218) = 143327232 * k + 51394109 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 51394109) = 214990848 * k + 77091164 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 77091164) = 107495424 * k + 38545582 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 38545582) = 53747712 * k + 19272791 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 19272791) = 80621568 * k + 28909187 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 28909187) = 120932352 * k + 43363781 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 43363781) = 181398528 * k + 65045672 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 65045672) = 90699264 * k + 32522836 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 32522836) = 45349632 * k + 16261418 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 16261418) = 22674816 * k + 8130709 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8130709) = 34012224 * k + 12196064 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 12196064) = 17006112 * k + 6098032 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6098032) = 8503056 * k + 3049016 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3049016) = 4251528 * k + 1524508 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1524508) = 2125764 * k + 762254 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 762254) = 1062882 * k + 381127 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 381127) = 1594323 * k + 571691 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11797 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11797 + 32768 * k)) = 4782969 * k + 1722080 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11797 + 32768 * k)) - 1) = 4782969 * k + 1722080 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11797 + 32768 * k) = 75497472 * k + 27182386 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 27182386) = 37748736 * k + 13591193 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13591193) = 56623104 * k + 20386790 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 20386790) = 28311552 * k + 10193395 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10193395) = 42467328 * k + 15290093 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 15290093) = 63700992 * k + 22935140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 22935140) = 31850496 * k + 11467570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11467570) = 15925248 * k + 5733785 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5733785) = 23887872 * k + 8600678 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8600678) = 11943936 * k + 4300339 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4300339) = 17915904 * k + 6450509 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 6450509) = 26873856 * k + 9675764 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 9675764) = 13436928 * k + 4837882 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4837882) = 6718464 * k + 2418941 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2418941) = 10077696 * k + 3628412 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3628412) = 5038848 * k + 1814206 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1814206) = 2519424 * k + 907103 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 907103) = 3779136 * k + 1360655 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1360655) = 5668704 * k + 2040983 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2040983) = 8503056 * k + 3061475 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3061475) = 12754584 * k + 4592213 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4592213) = 19131876 * k + 6888320 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 6888320) = 9565938 * k + 3444160 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3444160) = 4782969 * k + 1722080 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11797 + 32768 * k)) - 1 = 679477248 * k + 244641473 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 244641473) = 1019215872 * k + 366962210 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 366962210) = 509607936 * k + 183481105 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 183481105) = 764411904 * k + 275221658 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 275221658) = 382205952 * k + 137610829 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 137610829) = 573308928 * k + 206416244 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 206416244) = 286654464 * k + 103208122 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 103208122) = 143327232 * k + 51604061 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 51604061) = 214990848 * k + 77406092 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 77406092) = 107495424 * k + 38703046 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 38703046) = 53747712 * k + 19351523 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 19351523) = 80621568 * k + 29027285 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 29027285) = 120932352 * k + 43540928 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 43540928) = 60466176 * k + 21770464 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 21770464) = 30233088 * k + 10885232 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 10885232) = 15116544 * k + 5442616 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5442616) = 7558272 * k + 2721308 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2721308) = 3779136 * k + 1360654 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1360654) = 1889568 * k + 680327 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 680327) = 2834352 * k + 1020491 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1020491) = 4251528 * k + 1530737 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1530737) = 6377292 * k + 2296106 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2296106) = 3188646 * k + 1148053 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1148053) = 4782969 * k + 1722080 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_11981 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (11981 + 32768 * k)) = 4782969 * k + 1748936 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (11981 + 32768 * k)) - 1) = 4782969 * k + 1748936 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11981 + 32768 * k) = 75497472 * k + 27606322 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 27606322) = 37748736 * k + 13803161 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 13803161) = 56623104 * k + 20704742 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 20704742) = 28311552 * k + 10352371 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10352371) = 42467328 * k + 15528557 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 15528557) = 63700992 * k + 23292836 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 23292836) = 31850496 * k + 11646418 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 11646418) = 15925248 * k + 5823209 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5823209) = 23887872 * k + 8734814 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 8734814) = 11943936 * k + 4367407 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4367407) = 17915904 * k + 6551111 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 6551111) = 26873856 * k + 9826667 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 9826667) = 40310784 * k + 14740001 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 14740001) = 60466176 * k + 22110002 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 22110002) = 30233088 * k + 11055001 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11055001) = 45349632 * k + 16582502 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 16582502) = 22674816 * k + 8291251 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8291251) = 34012224 * k + 12436877 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 12436877) = 51018336 * k + 18655316 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 18655316) = 25509168 * k + 9327658 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 9327658) = 12754584 * k + 4663829 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4663829) = 19131876 * k + 6995744 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 6995744) = 9565938 * k + 3497872 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3497872) = 4782969 * k + 1748936 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (11981 + 32768 * k)) - 1 = 679477248 * k + 248456897 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 248456897) = 1019215872 * k + 372685346 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 372685346) = 509607936 * k + 186342673 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 186342673) = 764411904 * k + 279514010 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 279514010) = 382205952 * k + 139757005 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 139757005) = 573308928 * k + 209635508 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 209635508) = 286654464 * k + 104817754 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 104817754) = 143327232 * k + 52408877 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 52408877) = 214990848 * k + 78613316 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 78613316) = 107495424 * k + 39306658 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 39306658) = 53747712 * k + 19653329 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 19653329) = 80621568 * k + 29479994 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 29479994) = 40310784 * k + 14739997 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 14739997) = 60466176 * k + 22109996 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 22109996) = 30233088 * k + 11054998 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11054998) = 15116544 * k + 5527499 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5527499) = 22674816 * k + 8291249 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8291249) = 34012224 * k + 12436874 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 12436874) = 17006112 * k + 6218437 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6218437) = 25509168 * k + 9327656 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 9327656) = 12754584 * k + 4663828 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4663828) = 6377292 * k + 2331914 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2331914) = 3188646 * k + 1165957 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1165957) = 4782969 * k + 1748936 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_12382 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (12382 + 32768 * k)) = 14348907 * k + 5422403 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (12382 + 32768 * k)) - 1) = 14348907 * k + 5422403 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12382 + 32768 * k) = 75497472 * k + 28530226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 28530226) = 37748736 * k + 14265113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 14265113) = 56623104 * k + 21397670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 21397670) = 28311552 * k + 10698835 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10698835) = 42467328 * k + 16048253 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 16048253) = 63700992 * k + 24072380 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 24072380) = 31850496 * k + 12036190 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12036190) = 15925248 * k + 6018095 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6018095) = 23887872 * k + 9027143 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9027143) = 35831808 * k + 13540715 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 13540715) = 53747712 * k + 20311073 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 20311073) = 80621568 * k + 30466610 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 30466610) = 40310784 * k + 15233305 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15233305) = 60466176 * k + 22849958 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 22849958) = 30233088 * k + 11424979 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11424979) = 45349632 * k + 17137469 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 17137469) = 68024448 * k + 25706204 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 25706204) = 34012224 * k + 12853102 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 12853102) = 17006112 * k + 6426551 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6426551) = 25509168 * k + 9639827 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 9639827) = 38263752 * k + 14459741 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 14459741) = 57395628 * k + 21689612 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 21689612) = 28697814 * k + 10844806 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 10844806) = 14348907 * k + 5422403 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (12382 + 32768 * k)) - 1 = 679477248 * k + 256772033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 256772033) = 1019215872 * k + 385158050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 385158050) = 509607936 * k + 192579025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 192579025) = 764411904 * k + 288868538 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 288868538) = 382205952 * k + 144434269 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 144434269) = 573308928 * k + 216651404 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 216651404) = 286654464 * k + 108325702 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 108325702) = 143327232 * k + 54162851 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 54162851) = 214990848 * k + 81244277 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 81244277) = 322486272 * k + 121866416 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 121866416) = 161243136 * k + 60933208 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 60933208) = 80621568 * k + 30466604 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 30466604) = 40310784 * k + 15233302 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15233302) = 20155392 * k + 7616651 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7616651) = 30233088 * k + 11424977 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11424977) = 45349632 * k + 17137466 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 17137466) = 22674816 * k + 8568733 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8568733) = 34012224 * k + 12853100 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 12853100) = 17006112 * k + 6426550 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6426550) = 8503056 * k + 3213275 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3213275) = 12754584 * k + 4819913 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4819913) = 19131876 * k + 7229870 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 7229870) = 9565938 * k + 3614935 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3614935) = 14348907 * k + 5422403 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_12446 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (12446 + 32768 * k)) = 14348907 * k + 5450429 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (12446 + 32768 * k)) - 1) = 14348907 * k + 5450429 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12446 + 32768 * k) = 75497472 * k + 28677682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 28677682) = 37748736 * k + 14338841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 14338841) = 56623104 * k + 21508262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 21508262) = 28311552 * k + 10754131 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 10754131) = 42467328 * k + 16131197 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 16131197) = 63700992 * k + 24196796 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 24196796) = 31850496 * k + 12098398 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12098398) = 15925248 * k + 6049199 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6049199) = 23887872 * k + 9073799 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9073799) = 35831808 * k + 13610699 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 13610699) = 53747712 * k + 20416049 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 20416049) = 80621568 * k + 30624074 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 30624074) = 40310784 * k + 15312037 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15312037) = 60466176 * k + 22968056 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 22968056) = 30233088 * k + 11484028 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11484028) = 15116544 * k + 5742014 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5742014) = 7558272 * k + 2871007 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2871007) = 11337408 * k + 4306511 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4306511) = 17006112 * k + 6459767 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6459767) = 25509168 * k + 9689651 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 9689651) = 38263752 * k + 14534477 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 14534477) = 57395628 * k + 21801716 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 21801716) = 28697814 * k + 10900858 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 10900858) = 14348907 * k + 5450429 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (12446 + 32768 * k)) - 1 = 679477248 * k + 258099137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 258099137) = 1019215872 * k + 387148706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 387148706) = 509607936 * k + 193574353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 193574353) = 764411904 * k + 290361530 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 290361530) = 382205952 * k + 145180765 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 145180765) = 573308928 * k + 217771148 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 217771148) = 286654464 * k + 108885574 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 108885574) = 143327232 * k + 54442787 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 54442787) = 214990848 * k + 81664181 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 81664181) = 322486272 * k + 122496272 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 122496272) = 161243136 * k + 61248136 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 61248136) = 80621568 * k + 30624068 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 30624068) = 40310784 * k + 15312034 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15312034) = 20155392 * k + 7656017 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7656017) = 30233088 * k + 11484026 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11484026) = 15116544 * k + 5742013 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 5742013) = 22674816 * k + 8613020 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8613020) = 11337408 * k + 4306510 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4306510) = 5668704 * k + 2153255 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2153255) = 8503056 * k + 3229883 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3229883) = 12754584 * k + 4844825 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 4844825) = 19131876 * k + 7267238 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 7267238) = 9565938 * k + 3633619 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3633619) = 14348907 * k + 5450429 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_12850 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (12850 + 32768 * k)) = 4782969 * k + 1875779 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (12850 + 32768 * k)) - 1) = 4782969 * k + 1875779 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12850 + 32768 * k) = 75497472 * k + 29608498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 29608498) = 37748736 * k + 14804249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 14804249) = 56623104 * k + 22206374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 22206374) = 28311552 * k + 11103187 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11103187) = 42467328 * k + 16654781 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 16654781) = 63700992 * k + 24982172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 24982172) = 31850496 * k + 12491086 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12491086) = 15925248 * k + 6245543 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6245543) = 23887872 * k + 9368315 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9368315) = 35831808 * k + 14052473 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 14052473) = 53747712 * k + 21078710 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 21078710) = 26873856 * k + 10539355 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 10539355) = 40310784 * k + 15809033 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15809033) = 60466176 * k + 23713550 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 23713550) = 30233088 * k + 11856775 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 11856775) = 45349632 * k + 17785163 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 17785163) = 68024448 * k + 26677745 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 26677745) = 102036672 * k + 40016618 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 40016618) = 51018336 * k + 20008309 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 20008309) = 76527504 * k + 30012464 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 30012464) = 38263752 * k + 15006232 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 15006232) = 19131876 * k + 7503116 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 7503116) = 9565938 * k + 3751558 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 3751558) = 4782969 * k + 1875779 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (12850 + 32768 * k)) - 1 = 679477248 * k + 266476481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 266476481) = 1019215872 * k + 399714722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 399714722) = 509607936 * k + 199857361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 199857361) = 764411904 * k + 299786042 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 299786042) = 382205952 * k + 149893021 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 149893021) = 573308928 * k + 224839532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 224839532) = 286654464 * k + 112419766 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 112419766) = 143327232 * k + 56209883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 56209883) = 214990848 * k + 84314825 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 84314825) = 322486272 * k + 126472238 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 126472238) = 161243136 * k + 63236119 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 63236119) = 241864704 * k + 94854179 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 94854179) = 362797056 * k + 142281269 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 142281269) = 544195584 * k + 213421904 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (544195584 * k + 213421904) = 272097792 * k + 106710952 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 106710952) = 136048896 * k + 53355476 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 53355476) = 68024448 * k + 26677738 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 26677738) = 34012224 * k + 13338869 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 13338869) = 51018336 * k + 20008304 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 20008304) = 25509168 * k + 10004152 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 10004152) = 12754584 * k + 5002076 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 5002076) = 6377292 * k + 2501038 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2501038) = 3188646 * k + 1250519 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1250519) = 4782969 * k + 1875779 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_12862 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (12862 + 32768 * k)) = 1594323 * k + 625844 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (12862 + 32768 * k)) - 1) = 1594323 * k + 625844 := by
  constructor
  · have arg_eq : 2098 + 2304 * (12862 + 32768 * k) = 75497472 * k + 29636146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 29636146) = 37748736 * k + 14818073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 14818073) = 56623104 * k + 22227110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 22227110) = 28311552 * k + 11113555 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11113555) = 42467328 * k + 16670333 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 16670333) = 63700992 * k + 25005500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 25005500) = 31850496 * k + 12502750 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12502750) = 15925248 * k + 6251375 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6251375) = 23887872 * k + 9377063 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9377063) = 35831808 * k + 14065595 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 14065595) = 53747712 * k + 21098393 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 21098393) = 80621568 * k + 31647590 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 31647590) = 40310784 * k + 15823795 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15823795) = 60466176 * k + 23735693 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 23735693) = 90699264 * k + 35603540 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 35603540) = 45349632 * k + 17801770 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 17801770) = 22674816 * k + 8900885 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 8900885) = 34012224 * k + 13351328 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 13351328) = 17006112 * k + 6675664 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 6675664) = 8503056 * k + 3337832 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 3337832) = 4251528 * k + 1668916 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1668916) = 2125764 * k + 834458 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 834458) = 1062882 * k + 417229 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 417229) = 1594323 * k + 625844 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (12862 + 32768 * k)) - 1 = 679477248 * k + 266725313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 266725313) = 1019215872 * k + 400087970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 400087970) = 509607936 * k + 200043985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 200043985) = 764411904 * k + 300065978 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 300065978) = 382205952 * k + 150032989 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 150032989) = 573308928 * k + 225049484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 225049484) = 286654464 * k + 112524742 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 112524742) = 143327232 * k + 56262371 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 56262371) = 214990848 * k + 84393557 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 84393557) = 322486272 * k + 126590336 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 126590336) = 161243136 * k + 63295168 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 63295168) = 80621568 * k + 31647584 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 31647584) = 40310784 * k + 15823792 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 15823792) = 20155392 * k + 7911896 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 7911896) = 10077696 * k + 3955948 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3955948) = 5038848 * k + 1977974 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1977974) = 2519424 * k + 988987 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 988987) = 3779136 * k + 1483481 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1483481) = 5668704 * k + 2225222 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2225222) = 2834352 * k + 1112611 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1112611) = 4251528 * k + 1668917 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1668917) = 6377292 * k + 2503376 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2503376) = 3188646 * k + 1251688 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1251688) = 1594323 * k + 625844 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_13118 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13118 + 32768 * k)) = 1594323 * k + 638300 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13118 + 32768 * k)) - 1) = 1594323 * k + 638300 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13118 + 32768 * k) = 75497472 * k + 30225970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 30225970) = 37748736 * k + 15112985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 15112985) = 56623104 * k + 22669478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 22669478) = 28311552 * k + 11334739 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11334739) = 42467328 * k + 17002109 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 17002109) = 63700992 * k + 25503164 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 25503164) = 31850496 * k + 12751582 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12751582) = 15925248 * k + 6375791 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6375791) = 23887872 * k + 9563687 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9563687) = 35831808 * k + 14345531 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 14345531) = 53747712 * k + 21518297 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 21518297) = 80621568 * k + 32277446 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 32277446) = 40310784 * k + 16138723 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 16138723) = 60466176 * k + 24208085 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 24208085) = 90699264 * k + 36312128 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 36312128) = 45349632 * k + 18156064 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 18156064) = 22674816 * k + 9078032 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 9078032) = 11337408 * k + 4539016 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 4539016) = 5668704 * k + 2269508 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2269508) = 2834352 * k + 1134754 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1134754) = 1417176 * k + 567377 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 567377) = 2125764 * k + 851066 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 851066) = 1062882 * k + 425533 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 425533) = 1594323 * k + 638300 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13118 + 32768 * k)) - 1 = 679477248 * k + 272033729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 272033729) = 1019215872 * k + 408050594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 408050594) = 509607936 * k + 204025297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 204025297) = 764411904 * k + 306037946 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 306037946) = 382205952 * k + 153018973 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 153018973) = 573308928 * k + 229528460 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 229528460) = 286654464 * k + 114764230 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 114764230) = 143327232 * k + 57382115 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 57382115) = 214990848 * k + 86073173 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 86073173) = 322486272 * k + 129109760 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 129109760) = 161243136 * k + 64554880 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 64554880) = 80621568 * k + 32277440 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 32277440) = 40310784 * k + 16138720 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 16138720) = 20155392 * k + 8069360 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 8069360) = 10077696 * k + 4034680 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4034680) = 5038848 * k + 2017340 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2017340) = 2519424 * k + 1008670 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1008670) = 1259712 * k + 504335 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 504335) = 1889568 * k + 756503 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 756503) = 2834352 * k + 1134755 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1134755) = 4251528 * k + 1702133 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1702133) = 6377292 * k + 2553200 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2553200) = 3188646 * k + 1276600 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1276600) = 1594323 * k + 638300 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_13227 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (13227 + 32768 * k)) = 531441 * k + 214535 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (13227 + 32768 * k)) - 1) = 531441 * k + 214535 := by
  constructor
  · have arg_eq : 2098 + 2304 * (13227 + 32768 * k) = 75497472 * k + 30477106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 30477106) = 37748736 * k + 15238553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 15238553) = 56623104 * k + 22857830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 22857830) = 28311552 * k + 11428915 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 11428915) = 42467328 * k + 17143373 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 17143373) = 63700992 * k + 25715060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 25715060) = 31850496 * k + 12857530 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 12857530) = 15925248 * k + 6428765 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 6428765) = 23887872 * k + 9643148 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 9643148) = 11943936 * k + 4821574 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 4821574) = 5971968 * k + 2410787 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 2410787) = 8957952 * k + 3616181 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 3616181) = 13436928 * k + 5424272 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 5424272) = 6718464 * k + 2712136 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2712136) = 3359232 * k + 1356068 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1356068) = 1679616 * k + 678034 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 678034) = 839808 * k + 339017 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 339017) = 1259712 * k + 508526 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 508526) = 629856 * k + 254263 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 254263) = 944784 * k + 381395 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 381395) = 1417176 * k + 572093 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 572093) = 2125764 * k + 858140 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 858140) = 1062882 * k + 429070 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 429070) = 531441 * k + 214535 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (13227 + 32768 * k)) - 1 = 679477248 * k + 274293953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 274293953) = 1019215872 * k + 411440930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 411440930) = 509607936 * k + 205720465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 205720465) = 764411904 * k + 308580698 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 308580698) = 382205952 * k + 154290349 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 154290349) = 573308928 * k + 231435524 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 231435524) = 286654464 * k + 115717762 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 115717762) = 143327232 * k + 57858881 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 57858881) = 214990848 * k + 86788322 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 86788322) = 107495424 * k + 43394161 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 43394161) = 161243136 * k + 65091242 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 65091242) = 80621568 * k + 32545621 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 32545621) = 120932352 * k + 48818432 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 48818432) = 60466176 * k + 24409216 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 24409216) = 30233088 * k + 12204608 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 12204608) = 15116544 * k + 6102304 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 6102304) = 7558272 * k + 3051152 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3051152) = 3779136 * k + 1525576 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1525576) = 1889568 * k + 762788 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 762788) = 944784 * k + 381394 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 381394) = 472392 * k + 190697 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 190697) = 708588 * k + 286046 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 286046) = 354294 * k + 143023 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 143023) = 531441 * k + 214535 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard13
