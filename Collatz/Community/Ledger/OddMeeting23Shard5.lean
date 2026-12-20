import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard5 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard5

open CollatzConjecture.QBDirectMeeting

theorem meet22_119 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (119 + 16384 * k)) = 531441 * k + 3890 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (119 + 16384 * k)) - 1) = 531441 * k + 3890 := by
  constructor
  · have arg_eq : 2098 + 2304 * (119 + 16384 * k) = 37748736 * k + 276274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 276274) = 18874368 * k + 138137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 138137) = 28311552 * k + 207206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 207206) = 14155776 * k + 103603 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 103603) = 21233664 * k + 155405 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 155405) = 31850496 * k + 233108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 233108) = 15925248 * k + 116554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 116554) = 7962624 * k + 58277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 58277) = 11943936 * k + 87416 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 87416) = 5971968 * k + 43708 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 43708) = 2985984 * k + 21854 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 21854) = 1492992 * k + 10927 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1492992 * k + 10927) = 2239488 * k + 16391 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 16391) = 3359232 * k + 24587 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 24587) = 5038848 * k + 36881 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 36881) = 7558272 * k + 55322 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 55322) = 3779136 * k + 27661 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 27661) = 5668704 * k + 41492 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 41492) = 2834352 * k + 20746 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 20746) = 1417176 * k + 10373 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 10373) = 2125764 * k + 15560 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 15560) = 1062882 * k + 7780 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 7780) = 531441 * k + 3890 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (119 + 16384 * k)) - 1 = 339738624 * k + 2486465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 2486465) = 509607936 * k + 3729698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 3729698) = 254803968 * k + 1864849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 1864849) = 382205952 * k + 2797274 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 2797274) = 191102976 * k + 1398637 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 1398637) = 286654464 * k + 2097956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 2097956) = 143327232 * k + 1048978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 1048978) = 71663616 * k + 524489 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 524489) = 107495424 * k + 786734 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 786734) = 53747712 * k + 393367 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 393367) = 80621568 * k + 590051 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 590051) = 120932352 * k + 885077 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 885077) = 181398528 * k + 1327616 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 1327616) = 90699264 * k + 663808 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 663808) = 45349632 * k + 331904 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 331904) = 22674816 * k + 165952 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 165952) = 11337408 * k + 82976 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 82976) = 5668704 * k + 41488 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 41488) = 2834352 * k + 20744 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 20744) = 1417176 * k + 10372 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 10372) = 708588 * k + 5186 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 5186) = 354294 * k + 2593 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 2593) = 531441 * k + 3890 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_177 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (177 + 16384 * k)) = 4782969 * k + 51941 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (177 + 16384 * k)) - 1) = 4782969 * k + 51941 := by
  constructor
  · have arg_eq : 2098 + 2304 * (177 + 16384 * k) = 37748736 * k + 409906 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 409906) = 18874368 * k + 204953 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 204953) = 28311552 * k + 307430 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 307430) = 14155776 * k + 153715 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 153715) = 21233664 * k + 230573 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 230573) = 31850496 * k + 345860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 345860) = 15925248 * k + 172930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 172930) = 7962624 * k + 86465 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 86465) = 11943936 * k + 129698 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 129698) = 5971968 * k + 64849 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 64849) = 8957952 * k + 97274 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 97274) = 4478976 * k + 48637 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 48637) = 6718464 * k + 72956 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 72956) = 3359232 * k + 36478 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 36478) = 1679616 * k + 18239 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 18239) = 2519424 * k + 27359 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 27359) = 3779136 * k + 41039 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 41039) = 5668704 * k + 61559 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 61559) = 8503056 * k + 92339 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 92339) = 12754584 * k + 138509 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 138509) = 19131876 * k + 207764 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 207764) = 9565938 * k + 103882 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 103882) = 4782969 * k + 51941 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (177 + 16384 * k)) - 1 = 339738624 * k + 3689153 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 3689153) = 509607936 * k + 5533730 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 5533730) = 254803968 * k + 2766865 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 2766865) = 382205952 * k + 4150298 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 4150298) = 191102976 * k + 2075149 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 2075149) = 286654464 * k + 3112724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 3112724) = 143327232 * k + 1556362 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 1556362) = 71663616 * k + 778181 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 778181) = 107495424 * k + 1167272 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 1167272) = 53747712 * k + 583636 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 583636) = 26873856 * k + 291818 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 291818) = 13436928 * k + 145909 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 145909) = 20155392 * k + 218864 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 218864) = 10077696 * k + 109432 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 109432) = 5038848 * k + 54716 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 54716) = 2519424 * k + 27358 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 27358) = 1259712 * k + 13679 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 13679) = 1889568 * k + 20519 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 20519) = 2834352 * k + 30779 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 30779) = 4251528 * k + 46169 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 46169) = 6377292 * k + 69254 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 69254) = 3188646 * k + 34627 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 34627) = 4782969 * k + 51941 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_222 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (222 + 16384 * k)) = 1594323 * k + 21692 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (222 + 16384 * k)) - 1) = 1594323 * k + 21692 := by
  constructor
  · have arg_eq : 2098 + 2304 * (222 + 16384 * k) = 37748736 * k + 513586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 513586) = 18874368 * k + 256793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 256793) = 28311552 * k + 385190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 385190) = 14155776 * k + 192595 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 192595) = 21233664 * k + 288893 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 288893) = 31850496 * k + 433340 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 433340) = 15925248 * k + 216670 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 216670) = 7962624 * k + 108335 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 108335) = 11943936 * k + 162503 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 162503) = 17915904 * k + 243755 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 243755) = 26873856 * k + 365633 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 365633) = 40310784 * k + 548450 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 548450) = 20155392 * k + 274225 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 274225) = 30233088 * k + 411338 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 411338) = 15116544 * k + 205669 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 205669) = 22674816 * k + 308504 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 308504) = 11337408 * k + 154252 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 154252) = 5668704 * k + 77126 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 77126) = 2834352 * k + 38563 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 38563) = 4251528 * k + 57845 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 57845) = 6377292 * k + 86768 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 86768) = 3188646 * k + 43384 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 43384) = 1594323 * k + 21692 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (222 + 16384 * k)) - 1 = 339738624 * k + 4622273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 4622273) = 509607936 * k + 6933410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 6933410) = 254803968 * k + 3466705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 3466705) = 382205952 * k + 5200058 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 5200058) = 191102976 * k + 2600029 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 2600029) = 286654464 * k + 3900044 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 3900044) = 143327232 * k + 1950022 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 1950022) = 71663616 * k + 975011 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 975011) = 107495424 * k + 1462517 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 1462517) = 161243136 * k + 2193776 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 2193776) = 80621568 * k + 1096888 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1096888) = 40310784 * k + 548444 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 548444) = 20155392 * k + 274222 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 274222) = 10077696 * k + 137111 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 137111) = 15116544 * k + 205667 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 205667) = 22674816 * k + 308501 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 308501) = 34012224 * k + 462752 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 462752) = 17006112 * k + 231376 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 231376) = 8503056 * k + 115688 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 115688) = 4251528 * k + 57844 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 57844) = 2125764 * k + 28922 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 28922) = 1062882 * k + 14461 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 14461) = 1594323 * k + 21692 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_406 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (406 + 16384 * k)) = 4782969 * k + 118790 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (406 + 16384 * k)) - 1) = 4782969 * k + 118790 := by
  constructor
  · have arg_eq : 2098 + 2304 * (406 + 16384 * k) = 37748736 * k + 937522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 937522) = 18874368 * k + 468761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 468761) = 28311552 * k + 703142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 703142) = 14155776 * k + 351571 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 351571) = 21233664 * k + 527357 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 527357) = 31850496 * k + 791036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 791036) = 15925248 * k + 395518 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 395518) = 7962624 * k + 197759 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 197759) = 11943936 * k + 296639 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 296639) = 17915904 * k + 444959 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 444959) = 26873856 * k + 667439 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 667439) = 40310784 * k + 1001159 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 1001159) = 60466176 * k + 1501739 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1501739) = 90699264 * k + 2252609 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 2252609) = 136048896 * k + 3378914 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 3378914) = 68024448 * k + 1689457 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 1689457) = 102036672 * k + 2534186 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 2534186) = 51018336 * k + 1267093 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 1267093) = 76527504 * k + 1900640 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 1900640) = 38263752 * k + 950320 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 950320) = 19131876 * k + 475160 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 475160) = 9565938 * k + 237580 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 237580) = 4782969 * k + 118790 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (406 + 16384 * k)) - 1 = 339738624 * k + 8437697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 8437697) = 509607936 * k + 12656546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 12656546) = 254803968 * k + 6328273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 6328273) = 382205952 * k + 9492410 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 9492410) = 191102976 * k + 4746205 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 4746205) = 286654464 * k + 7119308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 7119308) = 143327232 * k + 3559654 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 3559654) = 71663616 * k + 1779827 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 1779827) = 107495424 * k + 2669741 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 2669741) = 161243136 * k + 4004612 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 4004612) = 80621568 * k + 2002306 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 2002306) = 40310784 * k + 1001153 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 1001153) = 60466176 * k + 1501730 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1501730) = 30233088 * k + 750865 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 750865) = 45349632 * k + 1126298 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 1126298) = 22674816 * k + 563149 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 563149) = 34012224 * k + 844724 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 844724) = 17006112 * k + 422362 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 422362) = 8503056 * k + 211181 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 211181) = 12754584 * k + 316772 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 316772) = 6377292 * k + 158386 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 158386) = 3188646 * k + 79193 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 79193) = 4782969 * k + 118790 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_657 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (657 + 16384 * k)) = 531441 * k + 21341 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (657 + 16384 * k)) - 1) = 531441 * k + 21341 := by
  constructor
  · have arg_eq : 2098 + 2304 * (657 + 16384 * k) = 37748736 * k + 1515826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 1515826) = 18874368 * k + 757913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 757913) = 28311552 * k + 1136870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1136870) = 14155776 * k + 568435 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 568435) = 21233664 * k + 852653 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 852653) = 31850496 * k + 1278980 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1278980) = 15925248 * k + 639490 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 639490) = 7962624 * k + 319745 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 319745) = 11943936 * k + 479618 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 479618) = 5971968 * k + 239809 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 239809) = 8957952 * k + 359714 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 359714) = 4478976 * k + 179857 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 179857) = 6718464 * k + 269786 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 269786) = 3359232 * k + 134893 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 134893) = 5038848 * k + 202340 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 202340) = 2519424 * k + 101170 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 101170) = 1259712 * k + 50585 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 50585) = 1889568 * k + 75878 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 75878) = 944784 * k + 37939 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 37939) = 1417176 * k + 56909 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 56909) = 2125764 * k + 85364 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 85364) = 1062882 * k + 42682 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 42682) = 531441 * k + 21341 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (657 + 16384 * k)) - 1 = 339738624 * k + 13642433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 13642433) = 509607936 * k + 20463650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 20463650) = 254803968 * k + 10231825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 10231825) = 382205952 * k + 15347738 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 15347738) = 191102976 * k + 7673869 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 7673869) = 286654464 * k + 11510804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 11510804) = 143327232 * k + 5755402 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 5755402) = 71663616 * k + 2877701 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 2877701) = 107495424 * k + 4316552 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 4316552) = 53747712 * k + 2158276 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2158276) = 26873856 * k + 1079138 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1079138) = 13436928 * k + 539569 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 539569) = 20155392 * k + 809354 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 809354) = 10077696 * k + 404677 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 404677) = 15116544 * k + 607016 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 607016) = 7558272 * k + 303508 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 303508) = 3779136 * k + 151754 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 151754) = 1889568 * k + 75877 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 75877) = 2834352 * k + 113816 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 113816) = 1417176 * k + 56908 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 56908) = 708588 * k + 28454 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 28454) = 354294 * k + 14227 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 14227) = 531441 * k + 21341 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_939 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (939 + 16384 * k)) = 177147 * k + 10163 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (939 + 16384 * k)) - 1) = 177147 * k + 10163 := by
  constructor
  · have arg_eq : 2098 + 2304 * (939 + 16384 * k) = 37748736 * k + 2165554 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2165554) = 18874368 * k + 1082777 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1082777) = 28311552 * k + 1624166 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1624166) = 14155776 * k + 812083 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 812083) = 21233664 * k + 1218125 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1218125) = 31850496 * k + 1827188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1827188) = 15925248 * k + 913594 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 913594) = 7962624 * k + 456797 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 456797) = 11943936 * k + 685196 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 685196) = 5971968 * k + 342598 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 342598) = 2985984 * k + 171299 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 171299) = 4478976 * k + 256949 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 256949) = 6718464 * k + 385424 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 385424) = 3359232 * k + 192712 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 192712) = 1679616 * k + 96356 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 96356) = 839808 * k + 48178 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 48178) = 419904 * k + 24089 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 24089) = 629856 * k + 36134 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 36134) = 314928 * k + 18067 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 18067) = 472392 * k + 27101 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 27101) = 708588 * k + 40652 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 40652) = 354294 * k + 20326 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 20326) = 177147 * k + 10163 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (939 + 16384 * k)) - 1 = 339738624 * k + 19489985 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 19489985) = 509607936 * k + 29234978 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 29234978) = 254803968 * k + 14617489 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 14617489) = 382205952 * k + 21926234 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 21926234) = 191102976 * k + 10963117 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 10963117) = 286654464 * k + 16444676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 16444676) = 143327232 * k + 8222338 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 8222338) = 71663616 * k + 4111169 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 4111169) = 107495424 * k + 6166754 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 6166754) = 53747712 * k + 3083377 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 3083377) = 80621568 * k + 4625066 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 4625066) = 40310784 * k + 2312533 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 2312533) = 60466176 * k + 3468800 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 3468800) = 30233088 * k + 1734400 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1734400) = 15116544 * k + 867200 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 867200) = 7558272 * k + 433600 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 433600) = 3779136 * k + 216800 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 216800) = 1889568 * k + 108400 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 108400) = 944784 * k + 54200 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 54200) = 472392 * k + 27100 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 27100) = 236196 * k + 13550 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 13550) = 118098 * k + 6775 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 6775) = 177147 * k + 10163 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1261 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (1261 + 16384 * k)) = 4782969 * k + 368390 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (1261 + 16384 * k)) - 1) = 4782969 * k + 368390 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1261 + 16384 * k) = 37748736 * k + 2907442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 2907442) = 18874368 * k + 1453721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1453721) = 28311552 * k + 2180582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2180582) = 14155776 * k + 1090291 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1090291) = 21233664 * k + 1635437 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1635437) = 31850496 * k + 2453156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2453156) = 15925248 * k + 1226578 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 1226578) = 7962624 * k + 613289 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 613289) = 11943936 * k + 919934 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 919934) = 5971968 * k + 459967 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 459967) = 8957952 * k + 689951 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 689951) = 13436928 * k + 1034927 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1034927) = 20155392 * k + 1552391 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1552391) = 30233088 * k + 2328587 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2328587) = 45349632 * k + 3492881 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3492881) = 68024448 * k + 5239322 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 5239322) = 34012224 * k + 2619661 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 2619661) = 51018336 * k + 3929492 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 3929492) = 25509168 * k + 1964746 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 1964746) = 12754584 * k + 982373 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 982373) = 19131876 * k + 1473560 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1473560) = 9565938 * k + 736780 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 736780) = 4782969 * k + 368390 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (1261 + 16384 * k)) - 1 = 339738624 * k + 26166977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 26166977) = 509607936 * k + 39250466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 39250466) = 254803968 * k + 19625233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 19625233) = 382205952 * k + 29437850 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 29437850) = 191102976 * k + 14718925 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 14718925) = 286654464 * k + 22078388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 22078388) = 143327232 * k + 11039194 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 11039194) = 71663616 * k + 5519597 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 5519597) = 107495424 * k + 8279396 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 8279396) = 53747712 * k + 4139698 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 4139698) = 26873856 * k + 2069849 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2069849) = 40310784 * k + 3104774 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3104774) = 20155392 * k + 1552387 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 1552387) = 30233088 * k + 2328581 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2328581) = 45349632 * k + 3492872 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 3492872) = 22674816 * k + 1746436 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 1746436) = 11337408 * k + 873218 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 873218) = 5668704 * k + 436609 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 436609) = 8503056 * k + 654914 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 654914) = 4251528 * k + 327457 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 327457) = 6377292 * k + 491186 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 491186) = 3188646 * k + 245593 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 245593) = 4782969 * k + 368390 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1494 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (1494 + 16384 * k)) = 4782969 * k + 436409 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (1494 + 16384 * k)) - 1) = 4782969 * k + 436409 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1494 + 16384 * k) = 37748736 * k + 3444274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3444274) = 18874368 * k + 1722137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1722137) = 28311552 * k + 2583206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2583206) = 14155776 * k + 1291603 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1291603) = 21233664 * k + 1937405 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 1937405) = 31850496 * k + 2906108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 2906108) = 15925248 * k + 1453054 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 1453054) = 7962624 * k + 726527 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 726527) = 11943936 * k + 1089791 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1089791) = 17915904 * k + 1634687 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 1634687) = 26873856 * k + 2452031 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2452031) = 40310784 * k + 3678047 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3678047) = 60466176 * k + 5517071 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 5517071) = 90699264 * k + 8275607 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 8275607) = 136048896 * k + 12413411 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 12413411) = 204073344 * k + 18620117 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 18620117) = 306110016 * k + 27930176 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (306110016 * k + 27930176) = 153055008 * k + 13965088 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 13965088) = 76527504 * k + 6982544 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 6982544) = 38263752 * k + 3491272 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 3491272) = 19131876 * k + 1745636 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 1745636) = 9565938 * k + 872818 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 872818) = 4782969 * k + 436409 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (1494 + 16384 * k)) - 1 = 339738624 * k + 30998465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 30998465) = 509607936 * k + 46497698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 46497698) = 254803968 * k + 23248849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 23248849) = 382205952 * k + 34873274 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 34873274) = 191102976 * k + 17436637 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 17436637) = 286654464 * k + 26154956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 26154956) = 143327232 * k + 13077478 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 13077478) = 71663616 * k + 6538739 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 6538739) = 107495424 * k + 9808109 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 9808109) = 161243136 * k + 14712164 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 14712164) = 80621568 * k + 7356082 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 7356082) = 40310784 * k + 3678041 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 3678041) = 60466176 * k + 5517062 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 5517062) = 30233088 * k + 2758531 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 2758531) = 45349632 * k + 4137797 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 4137797) = 68024448 * k + 6206696 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 6206696) = 34012224 * k + 3103348 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3103348) = 17006112 * k + 1551674 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1551674) = 8503056 * k + 775837 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 775837) = 12754584 * k + 1163756 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1163756) = 6377292 * k + 581878 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 581878) = 3188646 * k + 290939 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 290939) = 4782969 * k + 436409 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1697 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (1697 + 16384 * k)) = 1594323 * k + 165224 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (1697 + 16384 * k)) - 1) = 1594323 * k + 165224 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1697 + 16384 * k) = 37748736 * k + 3911986 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 3911986) = 18874368 * k + 1955993 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 1955993) = 28311552 * k + 2933990 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 2933990) = 14155776 * k + 1466995 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1466995) = 21233664 * k + 2200493 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2200493) = 31850496 * k + 3300740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3300740) = 15925248 * k + 1650370 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 1650370) = 7962624 * k + 825185 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 825185) = 11943936 * k + 1237778 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1237778) = 5971968 * k + 618889 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 618889) = 8957952 * k + 928334 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 928334) = 4478976 * k + 464167 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 464167) = 6718464 * k + 696251 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 696251) = 10077696 * k + 1044377 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1044377) = 15116544 * k + 1566566 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1566566) = 7558272 * k + 783283 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 783283) = 11337408 * k + 1174925 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1174925) = 17006112 * k + 1762388 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1762388) = 8503056 * k + 881194 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 881194) = 4251528 * k + 440597 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 440597) = 6377292 * k + 660896 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 660896) = 3188646 * k + 330448 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 330448) = 1594323 * k + 165224 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (1697 + 16384 * k)) - 1 = 339738624 * k + 35207873 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 35207873) = 509607936 * k + 52811810 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 52811810) = 254803968 * k + 26405905 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 26405905) = 382205952 * k + 39608858 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 39608858) = 191102976 * k + 19804429 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 19804429) = 286654464 * k + 29706644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 29706644) = 143327232 * k + 14853322 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 14853322) = 71663616 * k + 7426661 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 7426661) = 107495424 * k + 11139992 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 11139992) = 53747712 * k + 5569996 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5569996) = 26873856 * k + 2784998 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2784998) = 13436928 * k + 1392499 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1392499) = 20155392 * k + 2088749 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 2088749) = 30233088 * k + 3133124 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3133124) = 15116544 * k + 1566562 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1566562) = 7558272 * k + 783281 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 783281) = 11337408 * k + 1174922 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1174922) = 5668704 * k + 587461 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 587461) = 8503056 * k + 881192 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 881192) = 4251528 * k + 440596 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 440596) = 2125764 * k + 220298 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 220298) = 1062882 * k + 110149 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 110149) = 1594323 * k + 165224 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1825 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (1825 + 16384 * k)) = 1594323 * k + 177680 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (1825 + 16384 * k)) - 1) = 1594323 * k + 177680 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1825 + 16384 * k) = 37748736 * k + 4206898 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 4206898) = 18874368 * k + 2103449 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2103449) = 28311552 * k + 3155174 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3155174) = 14155776 * k + 1577587 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1577587) = 21233664 * k + 2366381 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2366381) = 31850496 * k + 3549572 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3549572) = 15925248 * k + 1774786 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 1774786) = 7962624 * k + 887393 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 887393) = 11943936 * k + 1331090 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1331090) = 5971968 * k + 665545 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 665545) = 8957952 * k + 998318 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 998318) = 4478976 * k + 499159 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 499159) = 6718464 * k + 748739 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 748739) = 10077696 * k + 1123109 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1123109) = 15116544 * k + 1684664 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1684664) = 7558272 * k + 842332 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 842332) = 3779136 * k + 421166 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 421166) = 1889568 * k + 210583 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 210583) = 2834352 * k + 315875 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 315875) = 4251528 * k + 473813 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 473813) = 6377292 * k + 710720 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 710720) = 3188646 * k + 355360 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 355360) = 1594323 * k + 177680 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (1825 + 16384 * k)) - 1 = 339738624 * k + 37862081 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 37862081) = 509607936 * k + 56793122 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 56793122) = 254803968 * k + 28396561 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 28396561) = 382205952 * k + 42594842 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 42594842) = 191102976 * k + 21297421 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 21297421) = 286654464 * k + 31946132 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 31946132) = 143327232 * k + 15973066 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 15973066) = 71663616 * k + 7986533 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 7986533) = 107495424 * k + 11979800 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 11979800) = 53747712 * k + 5989900 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 5989900) = 26873856 * k + 2994950 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 2994950) = 13436928 * k + 1497475 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1497475) = 20155392 * k + 2246213 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 2246213) = 30233088 * k + 3369320 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3369320) = 15116544 * k + 1684660 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1684660) = 7558272 * k + 842330 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 842330) = 3779136 * k + 421165 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 421165) = 5668704 * k + 631748 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 631748) = 2834352 * k + 315874 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 315874) = 1417176 * k + 157937 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 157937) = 2125764 * k + 236906 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 236906) = 1062882 * k + 118453 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 118453) = 1594323 * k + 177680 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1846 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (1846 + 16384 * k)) = 1594323 * k + 179723 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (1846 + 16384 * k)) - 1) = 1594323 * k + 179723 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1846 + 16384 * k) = 37748736 * k + 4255282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 4255282) = 18874368 * k + 2127641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2127641) = 28311552 * k + 3191462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3191462) = 14155776 * k + 1595731 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1595731) = 21233664 * k + 2393597 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2393597) = 31850496 * k + 3590396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 3590396) = 15925248 * k + 1795198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 1795198) = 7962624 * k + 897599 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 897599) = 11943936 * k + 1346399 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1346399) = 17915904 * k + 2019599 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 2019599) = 26873856 * k + 3029399 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3029399) = 40310784 * k + 4544099 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4544099) = 60466176 * k + 6816149 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6816149) = 90699264 * k + 10224224 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 10224224) = 45349632 * k + 5112112 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 5112112) = 22674816 * k + 2556056 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2556056) = 11337408 * k + 1278028 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1278028) = 5668704 * k + 639014 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 639014) = 2834352 * k + 319507 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 319507) = 4251528 * k + 479261 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 479261) = 6377292 * k + 718892 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 718892) = 3188646 * k + 359446 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 359446) = 1594323 * k + 179723 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (1846 + 16384 * k)) - 1 = 339738624 * k + 38297537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 38297537) = 509607936 * k + 57446306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 57446306) = 254803968 * k + 28723153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 28723153) = 382205952 * k + 43084730 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 43084730) = 191102976 * k + 21542365 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 21542365) = 286654464 * k + 32313548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 32313548) = 143327232 * k + 16156774 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 16156774) = 71663616 * k + 8078387 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 8078387) = 107495424 * k + 12117581 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 12117581) = 161243136 * k + 18176372 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 18176372) = 80621568 * k + 9088186 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 9088186) = 40310784 * k + 4544093 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 4544093) = 60466176 * k + 6816140 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 6816140) = 30233088 * k + 3408070 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 3408070) = 15116544 * k + 1704035 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 1704035) = 22674816 * k + 2556053 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 2556053) = 34012224 * k + 3834080 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 3834080) = 17006112 * k + 1917040 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 1917040) = 8503056 * k + 958520 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 958520) = 4251528 * k + 479260 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 479260) = 2125764 * k + 239630 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 239630) = 1062882 * k + 119815 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 119815) = 1594323 * k + 179723 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_2246 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (2246 + 16384 * k)) = 4782969 * k + 655940 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (2246 + 16384 * k)) - 1) = 4782969 * k + 655940 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2246 + 16384 * k) = 37748736 * k + 5176882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5176882) = 18874368 * k + 2588441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2588441) = 28311552 * k + 3882662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3882662) = 14155776 * k + 1941331 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1941331) = 21233664 * k + 2911997 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2911997) = 31850496 * k + 4367996 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4367996) = 15925248 * k + 2183998 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 2183998) = 7962624 * k + 1091999 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1091999) = 11943936 * k + 1637999 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1637999) = 17915904 * k + 2456999 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 2456999) = 26873856 * k + 3685499 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3685499) = 40310784 * k + 5528249 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 5528249) = 60466176 * k + 8292374 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8292374) = 30233088 * k + 4146187 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4146187) = 45349632 * k + 6219281 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 6219281) = 68024448 * k + 9328922 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 9328922) = 34012224 * k + 4664461 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 4664461) = 51018336 * k + 6996692 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 6996692) = 25509168 * k + 3498346 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 3498346) = 12754584 * k + 1749173 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 1749173) = 19131876 * k + 2623760 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 2623760) = 9565938 * k + 1311880 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1311880) = 4782969 * k + 655940 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (2246 + 16384 * k)) - 1 = 339738624 * k + 46591937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 46591937) = 509607936 * k + 69887906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 69887906) = 254803968 * k + 34943953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 34943953) = 382205952 * k + 52415930 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 52415930) = 191102976 * k + 26207965 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 26207965) = 286654464 * k + 39311948 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 39311948) = 143327232 * k + 19655974 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 19655974) = 71663616 * k + 9827987 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 9827987) = 107495424 * k + 14741981 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 14741981) = 161243136 * k + 22112972 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 22112972) = 80621568 * k + 11056486 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 11056486) = 40310784 * k + 5528243 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 5528243) = 60466176 * k + 8292365 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 8292365) = 90699264 * k + 12438548 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 12438548) = 45349632 * k + 6219274 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 6219274) = 22674816 * k + 3109637 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3109637) = 34012224 * k + 4664456 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 4664456) = 17006112 * k + 2332228 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2332228) = 8503056 * k + 1166114 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1166114) = 4251528 * k + 583057 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 583057) = 6377292 * k + 874586 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 874586) = 3188646 * k + 437293 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 437293) = 4782969 * k + 655940 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_2265 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (2265 + 16384 * k)) = 177147 * k + 24500 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (2265 + 16384 * k)) - 1) = 177147 * k + 24500 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2265 + 16384 * k) = 37748736 * k + 5220658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5220658) = 18874368 * k + 2610329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2610329) = 28311552 * k + 3915494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 3915494) = 14155776 * k + 1957747 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 1957747) = 21233664 * k + 2936621 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 2936621) = 31850496 * k + 4404932 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 4404932) = 15925248 * k + 2202466 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 2202466) = 7962624 * k + 1101233 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1101233) = 11943936 * k + 1651850 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1651850) = 5971968 * k + 825925 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 825925) = 8957952 * k + 1238888 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1238888) = 4478976 * k + 619444 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 619444) = 2239488 * k + 309722 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 309722) = 1119744 * k + 154861 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 154861) = 1679616 * k + 232292 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 232292) = 839808 * k + 116146 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 116146) = 419904 * k + 58073 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 58073) = 629856 * k + 87110 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 87110) = 314928 * k + 43555 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 43555) = 472392 * k + 65333 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 65333) = 708588 * k + 98000 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 98000) = 354294 * k + 49000 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 49000) = 177147 * k + 24500 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (2265 + 16384 * k)) - 1 = 339738624 * k + 46985921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 46985921) = 509607936 * k + 70478882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 70478882) = 254803968 * k + 35239441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 35239441) = 382205952 * k + 52859162 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 52859162) = 191102976 * k + 26429581 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 26429581) = 286654464 * k + 39644372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 39644372) = 143327232 * k + 19822186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 19822186) = 71663616 * k + 9911093 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 9911093) = 107495424 * k + 14866640 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 14866640) = 53747712 * k + 7433320 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 7433320) = 26873856 * k + 3716660 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 3716660) = 13436928 * k + 1858330 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 1858330) = 6718464 * k + 929165 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 929165) = 10077696 * k + 1393748 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1393748) = 5038848 * k + 696874 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 696874) = 2519424 * k + 348437 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 348437) = 3779136 * k + 522656 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 522656) = 1889568 * k + 261328 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 261328) = 944784 * k + 130664 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 130664) = 472392 * k + 65332 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 65332) = 236196 * k + 32666 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 32666) = 118098 * k + 16333 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 16333) = 177147 * k + 24500 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_2665 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (2665 + 16384 * k)) = 531441 * k + 86474 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (2665 + 16384 * k)) - 1) = 531441 * k + 86474 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2665 + 16384 * k) = 37748736 * k + 6142258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6142258) = 18874368 * k + 3071129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3071129) = 28311552 * k + 4606694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4606694) = 14155776 * k + 2303347 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2303347) = 21233664 * k + 3455021 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3455021) = 31850496 * k + 5182532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5182532) = 15925248 * k + 2591266 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 2591266) = 7962624 * k + 1295633 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1295633) = 11943936 * k + 1943450 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 1943450) = 5971968 * k + 971725 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 971725) = 8957952 * k + 1457588 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1457588) = 4478976 * k + 728794 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 728794) = 2239488 * k + 364397 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 364397) = 3359232 * k + 546596 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 546596) = 1679616 * k + 273298 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 273298) = 839808 * k + 136649 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 136649) = 1259712 * k + 204974 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 204974) = 629856 * k + 102487 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 102487) = 944784 * k + 153731 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 153731) = 1417176 * k + 230597 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 230597) = 2125764 * k + 345896 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 345896) = 1062882 * k + 172948 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 172948) = 531441 * k + 86474 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (2665 + 16384 * k)) - 1 = 339738624 * k + 55280321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 55280321) = 509607936 * k + 82920482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 82920482) = 254803968 * k + 41460241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 41460241) = 382205952 * k + 62190362 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 62190362) = 191102976 * k + 31095181 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 31095181) = 286654464 * k + 46642772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 46642772) = 143327232 * k + 23321386 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 23321386) = 71663616 * k + 11660693 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 11660693) = 107495424 * k + 17491040 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 17491040) = 53747712 * k + 8745520 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 8745520) = 26873856 * k + 4372760 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4372760) = 13436928 * k + 2186380 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2186380) = 6718464 * k + 1093190 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1093190) = 3359232 * k + 546595 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 546595) = 5038848 * k + 819893 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 819893) = 7558272 * k + 1229840 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1229840) = 3779136 * k + 614920 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 614920) = 1889568 * k + 307460 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 307460) = 944784 * k + 153730 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 153730) = 472392 * k + 76865 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 76865) = 708588 * k + 115298 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 115298) = 354294 * k + 57649 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 57649) = 531441 * k + 86474 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3350 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (3350 + 16384 * k)) = 4782969 * k + 978230 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (3350 + 16384 * k)) - 1) = 4782969 * k + 978230 := by
  constructor
  · have arg_eq : 2098 + 2304 * (3350 + 16384 * k) = 37748736 * k + 7720498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7720498) = 18874368 * k + 3860249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3860249) = 28311552 * k + 5790374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5790374) = 14155776 * k + 2895187 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2895187) = 21233664 * k + 4342781 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4342781) = 31850496 * k + 6514172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6514172) = 15925248 * k + 3257086 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 3257086) = 7962624 * k + 1628543 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 1628543) = 11943936 * k + 2442815 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2442815) = 17915904 * k + 3664223 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3664223) = 26873856 * k + 5496335 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 5496335) = 40310784 * k + 8244503 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8244503) = 60466176 * k + 12366755 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 12366755) = 90699264 * k + 18550133 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 18550133) = 136048896 * k + 27825200 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 27825200) = 68024448 * k + 13912600 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 13912600) = 34012224 * k + 6956300 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 6956300) = 17006112 * k + 3478150 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3478150) = 8503056 * k + 1739075 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1739075) = 12754584 * k + 2608613 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2608613) = 19131876 * k + 3912920 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3912920) = 9565938 * k + 1956460 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1956460) = 4782969 * k + 978230 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (3350 + 16384 * k)) - 1 = 339738624 * k + 69484481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 69484481) = 509607936 * k + 104226722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 104226722) = 254803968 * k + 52113361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 52113361) = 382205952 * k + 78170042 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 78170042) = 191102976 * k + 39085021 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 39085021) = 286654464 * k + 58627532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 58627532) = 143327232 * k + 29313766 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 29313766) = 71663616 * k + 14656883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 14656883) = 107495424 * k + 21985325 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 21985325) = 161243136 * k + 32977988 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 32977988) = 80621568 * k + 16488994 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 16488994) = 40310784 * k + 8244497 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8244497) = 60466176 * k + 12366746 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 12366746) = 30233088 * k + 6183373 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6183373) = 45349632 * k + 9275060 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 9275060) = 22674816 * k + 4637530 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4637530) = 11337408 * k + 2318765 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2318765) = 17006112 * k + 3478148 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3478148) = 8503056 * k + 1739074 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1739074) = 4251528 * k + 869537 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 869537) = 6377292 * k + 1304306 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1304306) = 3188646 * k + 652153 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 652153) = 4782969 * k + 978230 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard5
