import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard19 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard19

open CollatzConjecture.QBDirectMeeting

theorem meet23_26921 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26921 + 32768 * k)) = 531441 * k + 436628 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26921 + 32768 * k)) - 1) = 531441 * k + 436628 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26921 + 32768 * k) = 75497472 * k + 62028082 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 62028082) = 37748736 * k + 31014041 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31014041) = 56623104 * k + 46521062 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 46521062) = 28311552 * k + 23260531 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23260531) = 42467328 * k + 34890797 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34890797) = 63700992 * k + 52336196 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 52336196) = 31850496 * k + 26168098 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26168098) = 15925248 * k + 13084049 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13084049) = 23887872 * k + 19626074 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19626074) = 11943936 * k + 9813037 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9813037) = 17915904 * k + 14719556 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14719556) = 8957952 * k + 7359778 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7359778) = 4478976 * k + 3679889 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3679889) = 6718464 * k + 5519834 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5519834) = 3359232 * k + 2759917 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2759917) = 5038848 * k + 4139876 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4139876) = 2519424 * k + 2069938 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2069938) = 1259712 * k + 1034969 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1034969) = 1889568 * k + 1552454 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1552454) = 944784 * k + 776227 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 776227) = 1417176 * k + 1164341 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1164341) = 2125764 * k + 1746512 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1746512) = 1062882 * k + 873256 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 873256) = 531441 * k + 436628 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26921 + 32768 * k)) - 1 = 679477248 * k + 558252737 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 558252737) = 1019215872 * k + 837379106 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 837379106) = 509607936 * k + 418689553 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 418689553) = 764411904 * k + 628034330 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 628034330) = 382205952 * k + 314017165 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 314017165) = 573308928 * k + 471025748 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 471025748) = 286654464 * k + 235512874 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 235512874) = 143327232 * k + 117756437 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 117756437) = 214990848 * k + 176634656 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 176634656) = 107495424 * k + 88317328 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 88317328) = 53747712 * k + 44158664 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 44158664) = 26873856 * k + 22079332 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22079332) = 13436928 * k + 11039666 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11039666) = 6718464 * k + 5519833 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5519833) = 10077696 * k + 8279750 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8279750) = 5038848 * k + 4139875 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4139875) = 7558272 * k + 6209813 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6209813) = 11337408 * k + 9314720 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9314720) = 5668704 * k + 4657360 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4657360) = 2834352 * k + 2328680 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2328680) = 1417176 * k + 1164340 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1164340) = 708588 * k + 582170 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 582170) = 354294 * k + 291085 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 291085) = 531441 * k + 436628 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27187 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27187 + 32768 * k)) = 177147 * k + 146981 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27187 + 32768 * k)) - 1) = 177147 * k + 146981 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27187 + 32768 * k) = 75497472 * k + 62640946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 62640946) = 37748736 * k + 31320473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31320473) = 56623104 * k + 46980710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 46980710) = 28311552 * k + 23490355 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23490355) = 42467328 * k + 35235533 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35235533) = 63700992 * k + 52853300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 52853300) = 31850496 * k + 26426650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26426650) = 15925248 * k + 13213325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13213325) = 23887872 * k + 19819988 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19819988) = 11943936 * k + 9909994 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9909994) = 5971968 * k + 4954997 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 4954997) = 8957952 * k + 7432496 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7432496) = 4478976 * k + 3716248 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3716248) = 2239488 * k + 1858124 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1858124) = 1119744 * k + 929062 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 929062) = 559872 * k + 464531 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (559872 * k + 464531) = 839808 * k + 696797 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 696797) = 1259712 * k + 1045196 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1045196) = 629856 * k + 522598 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 522598) = 314928 * k + 261299 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (314928 * k + 261299) = 472392 * k + 391949 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 391949) = 708588 * k + 587924 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 587924) = 354294 * k + 293962 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 293962) = 177147 * k + 146981 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27187 + 32768 * k)) - 1 = 679477248 * k + 563768513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 563768513) = 1019215872 * k + 845652770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 845652770) = 509607936 * k + 422826385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 422826385) = 764411904 * k + 634239578 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 634239578) = 382205952 * k + 317119789 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 317119789) = 573308928 * k + 475679684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 475679684) = 286654464 * k + 237839842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 237839842) = 143327232 * k + 118919921 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 118919921) = 214990848 * k + 178379882 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 178379882) = 107495424 * k + 89189941 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 89189941) = 161243136 * k + 133784912 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 133784912) = 80621568 * k + 66892456 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 66892456) = 40310784 * k + 33446228 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33446228) = 20155392 * k + 16723114 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16723114) = 10077696 * k + 8361557 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8361557) = 15116544 * k + 12542336 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12542336) = 7558272 * k + 6271168 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6271168) = 3779136 * k + 3135584 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3135584) = 1889568 * k + 1567792 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1567792) = 944784 * k + 783896 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 783896) = 472392 * k + 391948 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 391948) = 236196 * k + 195974 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (236196 * k + 195974) = 118098 * k + 97987 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (118098 * k + 97987) = 177147 * k + 146981 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27219 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27219 + 32768 * k)) = 531441 * k + 441461 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27219 + 32768 * k)) - 1) = 531441 * k + 441461 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27219 + 32768 * k) = 75497472 * k + 62714674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 62714674) = 37748736 * k + 31357337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31357337) = 56623104 * k + 47036006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47036006) = 28311552 * k + 23518003 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23518003) = 42467328 * k + 35277005 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35277005) = 63700992 * k + 52915508 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 52915508) = 31850496 * k + 26457754 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26457754) = 15925248 * k + 13228877 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13228877) = 23887872 * k + 19843316 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19843316) = 11943936 * k + 9921658 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9921658) = 5971968 * k + 4960829 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 4960829) = 8957952 * k + 7441244 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7441244) = 4478976 * k + 3720622 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3720622) = 2239488 * k + 1860311 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1860311) = 3359232 * k + 2790467 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2790467) = 5038848 * k + 4185701 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4185701) = 7558272 * k + 6278552 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6278552) = 3779136 * k + 3139276 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3139276) = 1889568 * k + 1569638 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1569638) = 944784 * k + 784819 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 784819) = 1417176 * k + 1177229 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1177229) = 2125764 * k + 1765844 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1765844) = 1062882 * k + 882922 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 882922) = 531441 * k + 441461 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27219 + 32768 * k)) - 1 = 679477248 * k + 564432065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 564432065) = 1019215872 * k + 846648098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 846648098) = 509607936 * k + 423324049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 423324049) = 764411904 * k + 634986074 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 634986074) = 382205952 * k + 317493037 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 317493037) = 573308928 * k + 476239556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 476239556) = 286654464 * k + 238119778 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 238119778) = 143327232 * k + 119059889 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 119059889) = 214990848 * k + 178589834 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 178589834) = 107495424 * k + 89294917 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 89294917) = 161243136 * k + 133942376 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 133942376) = 80621568 * k + 66971188 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 66971188) = 40310784 * k + 33485594 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33485594) = 20155392 * k + 16742797 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16742797) = 30233088 * k + 25114196 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 25114196) = 15116544 * k + 12557098 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12557098) = 7558272 * k + 6278549 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6278549) = 11337408 * k + 9417824 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9417824) = 5668704 * k + 4708912 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4708912) = 2834352 * k + 2354456 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2354456) = 1417176 * k + 1177228 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1177228) = 708588 * k + 588614 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 588614) = 354294 * k + 294307 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 294307) = 531441 * k + 441461 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27245 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27245 + 32768 * k)) = 4782969 * k + 3976940 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27245 + 32768 * k)) - 1) = 4782969 * k + 3976940 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27245 + 32768 * k) = 75497472 * k + 62774578 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 62774578) = 37748736 * k + 31387289 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31387289) = 56623104 * k + 47080934 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47080934) = 28311552 * k + 23540467 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23540467) = 42467328 * k + 35310701 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35310701) = 63700992 * k + 52966052 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 52966052) = 31850496 * k + 26483026 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26483026) = 15925248 * k + 13241513 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13241513) = 23887872 * k + 19862270 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19862270) = 11943936 * k + 9931135 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9931135) = 17915904 * k + 14896703 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14896703) = 26873856 * k + 22345055 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22345055) = 40310784 * k + 33517583 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33517583) = 60466176 * k + 50276375 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 50276375) = 90699264 * k + 75414563 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 75414563) = 136048896 * k + 113121845 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 113121845) = 204073344 * k + 169682768 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (204073344 * k + 169682768) = 102036672 * k + 84841384 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 84841384) = 51018336 * k + 42420692 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 42420692) = 25509168 * k + 21210346 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 21210346) = 12754584 * k + 10605173 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10605173) = 19131876 * k + 15907760 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15907760) = 9565938 * k + 7953880 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7953880) = 4782969 * k + 3976940 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27245 + 32768 * k)) - 1 = 679477248 * k + 564971201 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 564971201) = 1019215872 * k + 847456802 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 847456802) = 509607936 * k + 423728401 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 423728401) = 764411904 * k + 635592602 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 635592602) = 382205952 * k + 317796301 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 317796301) = 573308928 * k + 476694452 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 476694452) = 286654464 * k + 238347226 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 238347226) = 143327232 * k + 119173613 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 119173613) = 214990848 * k + 178760420 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 178760420) = 107495424 * k + 89380210 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 89380210) = 53747712 * k + 44690105 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 44690105) = 80621568 * k + 67035158 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 67035158) = 40310784 * k + 33517579 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33517579) = 60466176 * k + 50276369 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 50276369) = 90699264 * k + 75414554 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 75414554) = 45349632 * k + 37707277 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 37707277) = 68024448 * k + 56560916 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 56560916) = 34012224 * k + 28280458 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 28280458) = 17006112 * k + 14140229 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14140229) = 25509168 * k + 21210344 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 21210344) = 12754584 * k + 10605172 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10605172) = 6377292 * k + 5302586 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5302586) = 3188646 * k + 2651293 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2651293) = 4782969 * k + 3976940 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27329 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27329 + 32768 * k)) = 1594323 * k + 1329734 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27329 + 32768 * k)) - 1) = 1594323 * k + 1329734 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27329 + 32768 * k) = 75497472 * k + 62968114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 62968114) = 37748736 * k + 31484057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31484057) = 56623104 * k + 47226086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47226086) = 28311552 * k + 23613043 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23613043) = 42467328 * k + 35419565 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35419565) = 63700992 * k + 53129348 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 53129348) = 31850496 * k + 26564674 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26564674) = 15925248 * k + 13282337 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13282337) = 23887872 * k + 19923506 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19923506) = 11943936 * k + 9961753 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9961753) = 17915904 * k + 14942630 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14942630) = 8957952 * k + 7471315 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7471315) = 13436928 * k + 11206973 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11206973) = 20155392 * k + 16810460 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16810460) = 10077696 * k + 8405230 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8405230) = 5038848 * k + 4202615 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4202615) = 7558272 * k + 6303923 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6303923) = 11337408 * k + 9455885 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9455885) = 17006112 * k + 14183828 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14183828) = 8503056 * k + 7091914 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7091914) = 4251528 * k + 3545957 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3545957) = 6377292 * k + 5318936 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5318936) = 3188646 * k + 2659468 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2659468) = 1594323 * k + 1329734 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27329 + 32768 * k)) - 1 = 679477248 * k + 566713025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 566713025) = 1019215872 * k + 850069538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 850069538) = 509607936 * k + 425034769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 425034769) = 764411904 * k + 637552154 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 637552154) = 382205952 * k + 318776077 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 318776077) = 573308928 * k + 478164116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 478164116) = 286654464 * k + 239082058 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 239082058) = 143327232 * k + 119541029 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 119541029) = 214990848 * k + 179311544 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 179311544) = 107495424 * k + 89655772 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 89655772) = 53747712 * k + 44827886 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 44827886) = 26873856 * k + 22413943 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22413943) = 40310784 * k + 33620915 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33620915) = 60466176 * k + 50431373 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 50431373) = 90699264 * k + 75647060 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 75647060) = 45349632 * k + 37823530 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 37823530) = 22674816 * k + 18911765 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18911765) = 34012224 * k + 28367648 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 28367648) = 17006112 * k + 14183824 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14183824) = 8503056 * k + 7091912 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7091912) = 4251528 * k + 3545956 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3545956) = 2125764 * k + 1772978 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1772978) = 1062882 * k + 886489 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 886489) = 1594323 * k + 1329734 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27425 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27425 + 32768 * k)) = 1594323 * k + 1334405 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27425 + 32768 * k)) - 1) = 1594323 * k + 1334405 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27425 + 32768 * k) = 75497472 * k + 63189298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 63189298) = 37748736 * k + 31594649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31594649) = 56623104 * k + 47391974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47391974) = 28311552 * k + 23695987 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23695987) = 42467328 * k + 35543981 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35543981) = 63700992 * k + 53315972 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 53315972) = 31850496 * k + 26657986 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26657986) = 15925248 * k + 13328993 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13328993) = 23887872 * k + 19993490 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19993490) = 11943936 * k + 9996745 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9996745) = 17915904 * k + 14995118 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14995118) = 8957952 * k + 7497559 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7497559) = 13436928 * k + 11246339 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11246339) = 20155392 * k + 16869509 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16869509) = 30233088 * k + 25304264 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 25304264) = 15116544 * k + 12652132 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12652132) = 7558272 * k + 6326066 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6326066) = 3779136 * k + 3163033 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3163033) = 5668704 * k + 4744550 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4744550) = 2834352 * k + 2372275 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2372275) = 4251528 * k + 3558413 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3558413) = 6377292 * k + 5337620 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5337620) = 3188646 * k + 2668810 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2668810) = 1594323 * k + 1334405 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27425 + 32768 * k)) - 1 = 679477248 * k + 568703681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 568703681) = 1019215872 * k + 853055522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 853055522) = 509607936 * k + 426527761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 426527761) = 764411904 * k + 639791642 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 639791642) = 382205952 * k + 319895821 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 319895821) = 573308928 * k + 479843732 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 479843732) = 286654464 * k + 239921866 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 239921866) = 143327232 * k + 119960933 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 119960933) = 214990848 * k + 179941400 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 179941400) = 107495424 * k + 89970700 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 89970700) = 53747712 * k + 44985350 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 44985350) = 26873856 * k + 22492675 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22492675) = 40310784 * k + 33739013 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33739013) = 60466176 * k + 50608520 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 50608520) = 30233088 * k + 25304260 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 25304260) = 15116544 * k + 12652130 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12652130) = 7558272 * k + 6326065 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6326065) = 11337408 * k + 9489098 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9489098) = 5668704 * k + 4744549 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4744549) = 8503056 * k + 7116824 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7116824) = 4251528 * k + 3558412 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3558412) = 2125764 * k + 1779206 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1779206) = 1062882 * k + 889603 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 889603) = 1594323 * k + 1334405 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27441 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27441 + 32768 * k)) = 4782969 * k + 4005551 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27441 + 32768 * k)) - 1) = 4782969 * k + 4005551 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27441 + 32768 * k) = 75497472 * k + 63226162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 63226162) = 37748736 * k + 31613081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31613081) = 56623104 * k + 47419622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47419622) = 28311552 * k + 23709811 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23709811) = 42467328 * k + 35564717 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35564717) = 63700992 * k + 53347076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 53347076) = 31850496 * k + 26673538 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26673538) = 15925248 * k + 13336769 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13336769) = 23887872 * k + 20005154 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 20005154) = 11943936 * k + 10002577 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 10002577) = 17915904 * k + 15003866 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 15003866) = 8957952 * k + 7501933 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7501933) = 13436928 * k + 11252900 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11252900) = 6718464 * k + 5626450 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5626450) = 3359232 * k + 2813225 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2813225) = 5038848 * k + 4219838 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4219838) = 2519424 * k + 2109919 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2109919) = 3779136 * k + 3164879 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3164879) = 5668704 * k + 4747319 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4747319) = 8503056 * k + 7120979 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7120979) = 12754584 * k + 10681469 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10681469) = 19131876 * k + 16022204 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 16022204) = 9565938 * k + 8011102 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8011102) = 4782969 * k + 4005551 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27441 + 32768 * k)) - 1 = 679477248 * k + 569035457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 569035457) = 1019215872 * k + 853553186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 853553186) = 509607936 * k + 426776593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 426776593) = 764411904 * k + 640164890 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 640164890) = 382205952 * k + 320082445 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 320082445) = 573308928 * k + 480123668 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 480123668) = 286654464 * k + 240061834 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 240061834) = 143327232 * k + 120030917 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 120030917) = 214990848 * k + 180046376 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 180046376) = 107495424 * k + 90023188 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 90023188) = 53747712 * k + 45011594 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 45011594) = 26873856 * k + 22505797 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22505797) = 40310784 * k + 33758696 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33758696) = 20155392 * k + 16879348 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16879348) = 10077696 * k + 8439674 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8439674) = 5038848 * k + 4219837 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4219837) = 7558272 * k + 6329756 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6329756) = 3779136 * k + 3164878 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3164878) = 1889568 * k + 1582439 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1582439) = 2834352 * k + 2373659 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2373659) = 4251528 * k + 3560489 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3560489) = 6377292 * k + 5340734 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5340734) = 3188646 * k + 2670367 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2670367) = 4782969 * k + 4005551 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27585 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27585 + 32768 * k)) = 1594323 * k + 1342190 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27585 + 32768 * k)) - 1) = 1594323 * k + 1342190 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27585 + 32768 * k) = 75497472 * k + 63557938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 63557938) = 37748736 * k + 31778969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31778969) = 56623104 * k + 47668454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47668454) = 28311552 * k + 23834227 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23834227) = 42467328 * k + 35751341 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35751341) = 63700992 * k + 53627012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 53627012) = 31850496 * k + 26813506 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26813506) = 15925248 * k + 13406753 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13406753) = 23887872 * k + 20110130 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 20110130) = 11943936 * k + 10055065 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 10055065) = 17915904 * k + 15082598 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 15082598) = 8957952 * k + 7541299 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7541299) = 13436928 * k + 11311949 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11311949) = 20155392 * k + 16967924 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16967924) = 10077696 * k + 8483962 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8483962) = 5038848 * k + 4241981 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4241981) = 7558272 * k + 6362972 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6362972) = 3779136 * k + 3181486 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3181486) = 1889568 * k + 1590743 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1590743) = 2834352 * k + 2386115 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2386115) = 4251528 * k + 3579173 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3579173) = 6377292 * k + 5368760 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5368760) = 3188646 * k + 2684380 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2684380) = 1594323 * k + 1342190 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27585 + 32768 * k)) - 1 = 679477248 * k + 572021441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 572021441) = 1019215872 * k + 858032162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 858032162) = 509607936 * k + 429016081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 429016081) = 764411904 * k + 643524122 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 643524122) = 382205952 * k + 321762061 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 321762061) = 573308928 * k + 482643092 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 482643092) = 286654464 * k + 241321546 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 241321546) = 143327232 * k + 120660773 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 120660773) = 214990848 * k + 180991160 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 180991160) = 107495424 * k + 90495580 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 90495580) = 53747712 * k + 45247790 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 45247790) = 26873856 * k + 22623895 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22623895) = 40310784 * k + 33935843 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 33935843) = 60466176 * k + 50903765 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 50903765) = 90699264 * k + 76355648 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 76355648) = 45349632 * k + 38177824 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 38177824) = 22674816 * k + 19088912 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19088912) = 11337408 * k + 9544456 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9544456) = 5668704 * k + 4772228 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4772228) = 2834352 * k + 2386114 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2386114) = 1417176 * k + 1193057 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1193057) = 2125764 * k + 1789586 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1789586) = 1062882 * k + 894793 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 894793) = 1594323 * k + 1342190 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27726 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27726 + 32768 * k)) = 4782969 * k + 4047149 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27726 + 32768 * k)) - 1) = 4782969 * k + 4047149 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27726 + 32768 * k) = 75497472 * k + 63882802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 63882802) = 37748736 * k + 31941401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 31941401) = 56623104 * k + 47912102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 47912102) = 28311552 * k + 23956051 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 23956051) = 42467328 * k + 35934077 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 35934077) = 63700992 * k + 53901116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 53901116) = 31850496 * k + 26950558 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 26950558) = 15925248 * k + 13475279 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13475279) = 23887872 * k + 20212919 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 20212919) = 35831808 * k + 30319379 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 30319379) = 53747712 * k + 45479069 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 45479069) = 80621568 * k + 68218604 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 68218604) = 40310784 * k + 34109302 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 34109302) = 20155392 * k + 17054651 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17054651) = 30233088 * k + 25581977 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 25581977) = 45349632 * k + 38372966 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 38372966) = 22674816 * k + 19186483 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19186483) = 34012224 * k + 28779725 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 28779725) = 51018336 * k + 43169588 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 43169588) = 25509168 * k + 21584794 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 21584794) = 12754584 * k + 10792397 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10792397) = 19131876 * k + 16188596 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 16188596) = 9565938 * k + 8094298 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8094298) = 4782969 * k + 4047149 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27726 + 32768 * k)) - 1 = 679477248 * k + 574945217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 574945217) = 1019215872 * k + 862417826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 862417826) = 509607936 * k + 431208913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 431208913) = 764411904 * k + 646813370 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 646813370) = 382205952 * k + 323406685 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 323406685) = 573308928 * k + 485110028 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 485110028) = 286654464 * k + 242555014 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 242555014) = 143327232 * k + 121277507 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 121277507) = 214990848 * k + 181916261 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 181916261) = 322486272 * k + 272874392 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 272874392) = 161243136 * k + 136437196 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 136437196) = 80621568 * k + 68218598 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 68218598) = 40310784 * k + 34109299 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 34109299) = 60466176 * k + 51163949 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 51163949) = 90699264 * k + 76745924 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 76745924) = 45349632 * k + 38372962 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 38372962) = 22674816 * k + 19186481 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19186481) = 34012224 * k + 28779722 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 28779722) = 17006112 * k + 14389861 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14389861) = 25509168 * k + 21584792 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 21584792) = 12754584 * k + 10792396 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10792396) = 6377292 * k + 5396198 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5396198) = 3188646 * k + 2698099 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2698099) = 4782969 * k + 4047149 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_27877 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (27877 + 32768 * k)) = 4782969 * k + 4069190 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (27877 + 32768 * k)) - 1) = 4782969 * k + 4069190 := by
  constructor
  · have arg_eq : 2098 + 2304 * (27877 + 32768 * k) = 75497472 * k + 64230706 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 64230706) = 37748736 * k + 32115353 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 32115353) = 56623104 * k + 48173030 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 48173030) = 28311552 * k + 24086515 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 24086515) = 42467328 * k + 36129773 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 36129773) = 63700992 * k + 54194660 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 54194660) = 31850496 * k + 27097330 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 27097330) = 15925248 * k + 13548665 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13548665) = 23887872 * k + 20322998 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 20322998) = 11943936 * k + 10161499 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 10161499) = 17915904 * k + 15242249 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 15242249) = 26873856 * k + 22863374 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 22863374) = 13436928 * k + 11431687 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 11431687) = 20155392 * k + 17147531 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17147531) = 30233088 * k + 25721297 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 25721297) = 45349632 * k + 38581946 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 38581946) = 22674816 * k + 19290973 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19290973) = 34012224 * k + 28936460 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 28936460) = 17006112 * k + 14468230 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14468230) = 8503056 * k + 7234115 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7234115) = 12754584 * k + 10851173 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10851173) = 19131876 * k + 16276760 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 16276760) = 9565938 * k + 8138380 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8138380) = 4782969 * k + 4069190 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (27877 + 32768 * k)) - 1 = 679477248 * k + 578076353 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 578076353) = 1019215872 * k + 867114530 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 867114530) = 509607936 * k + 433557265 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 433557265) = 764411904 * k + 650335898 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 650335898) = 382205952 * k + 325167949 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 325167949) = 573308928 * k + 487751924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 487751924) = 286654464 * k + 243875962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 243875962) = 143327232 * k + 121937981 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 121937981) = 214990848 * k + 182906972 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 182906972) = 107495424 * k + 91453486 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 91453486) = 53747712 * k + 45726743 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 45726743) = 80621568 * k + 68590115 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 68590115) = 120932352 * k + 102885173 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 102885173) = 181398528 * k + 154327760 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 154327760) = 90699264 * k + 77163880 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 77163880) = 45349632 * k + 38581940 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 38581940) = 22674816 * k + 19290970 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19290970) = 11337408 * k + 9645485 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9645485) = 17006112 * k + 14468228 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14468228) = 8503056 * k + 7234114 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7234114) = 4251528 * k + 3617057 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3617057) = 6377292 * k + 5425586 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5425586) = 3188646 * k + 2712793 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2712793) = 4782969 * k + 4069190 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_28275 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (28275 + 32768 * k)) = 531441 * k + 458588 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (28275 + 32768 * k)) - 1) = 531441 * k + 458588 := by
  constructor
  · have arg_eq : 2098 + 2304 * (28275 + 32768 * k) = 75497472 * k + 65147698 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 65147698) = 37748736 * k + 32573849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 32573849) = 56623104 * k + 48860774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 48860774) = 28311552 * k + 24430387 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 24430387) = 42467328 * k + 36645581 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 36645581) = 63700992 * k + 54968372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 54968372) = 31850496 * k + 27484186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 27484186) = 15925248 * k + 13742093 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 13742093) = 23887872 * k + 20613140 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 20613140) = 11943936 * k + 10306570 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 10306570) = 5971968 * k + 5153285 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 5153285) = 8957952 * k + 7729928 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7729928) = 4478976 * k + 3864964 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3864964) = 2239488 * k + 1932482 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1932482) = 1119744 * k + 966241 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 966241) = 1679616 * k + 1449362 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1449362) = 839808 * k + 724681 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 724681) = 1259712 * k + 1087022 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1087022) = 629856 * k + 543511 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 543511) = 944784 * k + 815267 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 815267) = 1417176 * k + 1222901 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1222901) = 2125764 * k + 1834352 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1834352) = 1062882 * k + 917176 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 917176) = 531441 * k + 458588 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (28275 + 32768 * k)) - 1 = 679477248 * k + 586329281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 586329281) = 1019215872 * k + 879493922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 879493922) = 509607936 * k + 439746961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 439746961) = 764411904 * k + 659620442 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 659620442) = 382205952 * k + 329810221 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 329810221) = 573308928 * k + 494715332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 494715332) = 286654464 * k + 247357666 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 247357666) = 143327232 * k + 123678833 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 123678833) = 214990848 * k + 185518250 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 185518250) = 107495424 * k + 92759125 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 92759125) = 161243136 * k + 139138688 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 139138688) = 80621568 * k + 69569344 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 69569344) = 40310784 * k + 34784672 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 34784672) = 20155392 * k + 17392336 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17392336) = 10077696 * k + 8696168 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8696168) = 5038848 * k + 4348084 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4348084) = 2519424 * k + 2174042 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2174042) = 1259712 * k + 1087021 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1087021) = 1889568 * k + 1630532 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1630532) = 944784 * k + 815266 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 815266) = 472392 * k + 407633 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 407633) = 708588 * k + 611450 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 611450) = 354294 * k + 305725 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 305725) = 531441 * k + 458588 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_28894 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (28894 + 32768 * k)) = 4782969 * k + 4217636 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (28894 + 32768 * k)) - 1) = 4782969 * k + 4217636 := by
  constructor
  · have arg_eq : 2098 + 2304 * (28894 + 32768 * k) = 75497472 * k + 66573874 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 66573874) = 37748736 * k + 33286937 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 33286937) = 56623104 * k + 49930406 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 49930406) = 28311552 * k + 24965203 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 24965203) = 42467328 * k + 37447805 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 37447805) = 63700992 * k + 56171708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 56171708) = 31850496 * k + 28085854 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 28085854) = 15925248 * k + 14042927 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14042927) = 23887872 * k + 21064391 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 21064391) = 35831808 * k + 31596587 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 31596587) = 53747712 * k + 47394881 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 47394881) = 80621568 * k + 71092322 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 71092322) = 40310784 * k + 35546161 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 35546161) = 60466176 * k + 53319242 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 53319242) = 30233088 * k + 26659621 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 26659621) = 45349632 * k + 39989432 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 39989432) = 22674816 * k + 19994716 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 19994716) = 11337408 * k + 9997358 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9997358) = 5668704 * k + 4998679 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4998679) = 8503056 * k + 7498019 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7498019) = 12754584 * k + 11247029 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11247029) = 19131876 * k + 16870544 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 16870544) = 9565938 * k + 8435272 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8435272) = 4782969 * k + 4217636 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (28894 + 32768 * k)) - 1 = 679477248 * k + 599164865 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 599164865) = 1019215872 * k + 898747298 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 898747298) = 509607936 * k + 449373649 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 449373649) = 764411904 * k + 674060474 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 674060474) = 382205952 * k + 337030237 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 337030237) = 573308928 * k + 505545356 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 505545356) = 286654464 * k + 252772678 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 252772678) = 143327232 * k + 126386339 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 126386339) = 214990848 * k + 189579509 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 189579509) = 322486272 * k + 284369264 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 284369264) = 161243136 * k + 142184632 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 142184632) = 80621568 * k + 71092316 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 71092316) = 40310784 * k + 35546158 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 35546158) = 20155392 * k + 17773079 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17773079) = 30233088 * k + 26659619 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 26659619) = 45349632 * k + 39989429 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 39989429) = 68024448 * k + 59984144 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 59984144) = 34012224 * k + 29992072 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 29992072) = 17006112 * k + 14996036 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 14996036) = 8503056 * k + 7498018 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7498018) = 4251528 * k + 3749009 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3749009) = 6377292 * k + 5623514 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5623514) = 3188646 * k + 2811757 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2811757) = 4782969 * k + 4217636 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_28992 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (28992 + 32768 * k)) = 531441 * k + 470216 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (28992 + 32768 * k)) - 1) = 531441 * k + 470216 := by
  constructor
  · have arg_eq : 2098 + 2304 * (28992 + 32768 * k) = 75497472 * k + 66799666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 66799666) = 37748736 * k + 33399833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 33399833) = 56623104 * k + 50099750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 50099750) = 28311552 * k + 25049875 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 25049875) = 42467328 * k + 37574813 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 37574813) = 63700992 * k + 56362220 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 56362220) = 31850496 * k + 28181110 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 28181110) = 15925248 * k + 14090555 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14090555) = 23887872 * k + 21135833 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 21135833) = 35831808 * k + 31703750 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 31703750) = 17915904 * k + 15851875 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 15851875) = 26873856 * k + 23777813 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 23777813) = 40310784 * k + 35666720 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 35666720) = 20155392 * k + 17833360 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17833360) = 10077696 * k + 8916680 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8916680) = 5038848 * k + 4458340 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4458340) = 2519424 * k + 2229170 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2229170) = 1259712 * k + 1114585 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1114585) = 1889568 * k + 1671878 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1671878) = 944784 * k + 835939 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 835939) = 1417176 * k + 1253909 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1253909) = 2125764 * k + 1880864 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1880864) = 1062882 * k + 940432 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 940432) = 531441 * k + 470216 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (28992 + 32768 * k)) - 1 = 679477248 * k + 601196993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 601196993) = 1019215872 * k + 901795490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 901795490) = 509607936 * k + 450897745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 450897745) = 764411904 * k + 676346618 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 676346618) = 382205952 * k + 338173309 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 338173309) = 573308928 * k + 507259964 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 507259964) = 286654464 * k + 253629982 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 253629982) = 143327232 * k + 126814991 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 126814991) = 214990848 * k + 190222487 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 190222487) = 322486272 * k + 285333731 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 285333731) = 483729408 * k + 428000597 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 428000597) = 725594112 * k + 642000896 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (725594112 * k + 642000896) = 362797056 * k + 321000448 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 321000448) = 181398528 * k + 160500224 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 160500224) = 90699264 * k + 80250112 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 80250112) = 45349632 * k + 40125056 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 40125056) = 22674816 * k + 20062528 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 20062528) = 11337408 * k + 10031264 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10031264) = 5668704 * k + 5015632 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5015632) = 2834352 * k + 2507816 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2507816) = 1417176 * k + 1253908 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1253908) = 708588 * k + 626954 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 626954) = 354294 * k + 313477 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 313477) = 531441 * k + 470216 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_29166 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (29166 + 32768 * k)) = 1594323 * k + 1419113 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (29166 + 32768 * k)) - 1) = 1594323 * k + 1419113 := by
  constructor
  · have arg_eq : 2098 + 2304 * (29166 + 32768 * k) = 75497472 * k + 67200562 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 67200562) = 37748736 * k + 33600281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 33600281) = 56623104 * k + 50400422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 50400422) = 28311552 * k + 25200211 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 25200211) = 42467328 * k + 37800317 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 37800317) = 63700992 * k + 56700476 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 56700476) = 31850496 * k + 28350238 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 28350238) = 15925248 * k + 14175119 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14175119) = 23887872 * k + 21262679 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 21262679) = 35831808 * k + 31894019 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 31894019) = 53747712 * k + 47841029 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 47841029) = 80621568 * k + 71761544 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 71761544) = 40310784 * k + 35880772 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 35880772) = 20155392 * k + 17940386 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 17940386) = 10077696 * k + 8970193 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8970193) = 15116544 * k + 13455290 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 13455290) = 7558272 * k + 6727645 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6727645) = 11337408 * k + 10091468 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10091468) = 5668704 * k + 5045734 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5045734) = 2834352 * k + 2522867 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2522867) = 4251528 * k + 3784301 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3784301) = 6377292 * k + 5676452 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5676452) = 3188646 * k + 2838226 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2838226) = 1594323 * k + 1419113 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (29166 + 32768 * k)) - 1 = 679477248 * k + 604805057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 604805057) = 1019215872 * k + 907207586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 907207586) = 509607936 * k + 453603793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 453603793) = 764411904 * k + 680405690 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 680405690) = 382205952 * k + 340202845 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 340202845) = 573308928 * k + 510304268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 510304268) = 286654464 * k + 255152134 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 255152134) = 143327232 * k + 127576067 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 127576067) = 214990848 * k + 191364101 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 191364101) = 322486272 * k + 287046152 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 287046152) = 161243136 * k + 143523076 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 143523076) = 80621568 * k + 71761538 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 71761538) = 40310784 * k + 35880769 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 35880769) = 60466176 * k + 53821154 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 53821154) = 30233088 * k + 26910577 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 26910577) = 45349632 * k + 40365866 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 40365866) = 22674816 * k + 20182933 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 20182933) = 34012224 * k + 30274400 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 30274400) = 17006112 * k + 15137200 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15137200) = 8503056 * k + 7568600 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7568600) = 4251528 * k + 3784300 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3784300) = 2125764 * k + 1892150 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1892150) = 1062882 * k + 946075 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 946075) = 1594323 * k + 1419113 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_29366 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (29366 + 32768 * k)) = 4782969 * k + 4286531 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (29366 + 32768 * k)) - 1) = 4782969 * k + 4286531 := by
  constructor
  · have arg_eq : 2098 + 2304 * (29366 + 32768 * k) = 75497472 * k + 67661362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 67661362) = 37748736 * k + 33830681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 33830681) = 56623104 * k + 50746022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 50746022) = 28311552 * k + 25373011 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 25373011) = 42467328 * k + 38059517 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 38059517) = 63700992 * k + 57089276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 57089276) = 31850496 * k + 28544638 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 28544638) = 15925248 * k + 14272319 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14272319) = 23887872 * k + 21408479 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 21408479) = 35831808 * k + 32112719 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 32112719) = 53747712 * k + 48169079 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 48169079) = 80621568 * k + 72253619 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 72253619) = 120932352 * k + 108380429 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 108380429) = 181398528 * k + 162570644 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 162570644) = 90699264 * k + 81285322 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 81285322) = 45349632 * k + 40642661 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 40642661) = 68024448 * k + 60963992 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 60963992) = 34012224 * k + 30481996 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 30481996) = 17006112 * k + 15240998 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15240998) = 8503056 * k + 7620499 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7620499) = 12754584 * k + 11430749 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11430749) = 19131876 * k + 17146124 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 17146124) = 9565938 * k + 8573062 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8573062) = 4782969 * k + 4286531 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (29366 + 32768 * k)) - 1 = 679477248 * k + 608952257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 608952257) = 1019215872 * k + 913428386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 913428386) = 509607936 * k + 456714193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 456714193) = 764411904 * k + 685071290 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 685071290) = 382205952 * k + 342535645 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 342535645) = 573308928 * k + 513803468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 513803468) = 286654464 * k + 256901734 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 256901734) = 143327232 * k + 128450867 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 128450867) = 214990848 * k + 192676301 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 192676301) = 322486272 * k + 289014452 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 289014452) = 161243136 * k + 144507226 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 144507226) = 80621568 * k + 72253613 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 72253613) = 120932352 * k + 108380420 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 108380420) = 60466176 * k + 54190210 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 54190210) = 30233088 * k + 27095105 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 27095105) = 45349632 * k + 40642658 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 40642658) = 22674816 * k + 20321329 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 20321329) = 34012224 * k + 30481994 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 30481994) = 17006112 * k + 15240997 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15240997) = 25509168 * k + 22861496 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 22861496) = 12754584 * k + 11430748 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11430748) = 6377292 * k + 5715374 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5715374) = 3188646 * k + 2857687 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2857687) = 4782969 * k + 4286531 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard19
