import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting17

/-!
# Direct Q(B) meeting at t = 18: twenty-eight classes mod 4096

Extension of QBDirectMeeting17 (t = 17, nine classes mod 2048) to
t = 18: the eighteen lifts of the t = 17 classes plus ten new classes
u = 265, 419, 1468, 1881, 2521, 3297, 3502, 3534, 3875, 4073 mod 4096
give twenty-eight classes mod 4096 (density 28/4096, up from 18/4096).
For B = 82 + 576u in any of these classes, P B <-> P (9B - 1) for
shortcut-invariant P, with no Below/neighbour hypothesis; the new
classes meet at t = 18 with explicit affine common values, the lifts
are discharged by q17_of_invariant. Completeness of the class list at
t = 18 is paper/script (audit/verify_lean_e_qb_t18.py), not asserted
in Lean. General Q(B) and S cover remain open.
-/

namespace CollatzConjecture.QBDirectMeeting18

open CollatzConjecture.QBDirectMeeting
open CollatzConjecture.QBDirectMeeting17


theorem meet18_265 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (265 + 4096 * k)) = 177147 * k + 11468 ∧
    shortcutStep^[18] (9 * (82 + 576 * (265 + 4096 * k)) - 1) = 177147 * k + 11468 := by
  constructor
  · have arg_eq : 82 + 576 * (265 + 4096 * k) = 2359296 * k + 152722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 152722) = 1179648 * k + 76361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 76361) = 1769472 * k + 114542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 114542) = 884736 * k + 57271 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 57271) = 1327104 * k + 85907 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 85907) = 1990656 * k + 128861 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 128861) = 2985984 * k + 193292 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 193292) = 1492992 * k + 96646 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 96646) = 746496 * k + 48323 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 48323) = 1119744 * k + 72485 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 72485) = 1679616 * k + 108728 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 108728) = 839808 * k + 54364 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 54364) = 419904 * k + 27182 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (419904 * k + 27182) = 209952 * k + 13591 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 13591) = 314928 * k + 20387 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 20387) = 472392 * k + 30581 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 30581) = 708588 * k + 45872 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 45872) = 354294 * k + 22936 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 22936) = 177147 * k + 11468 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (265 + 4096 * k)) - 1 = 21233664 * k + 1374497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 1374497) = 31850496 * k + 2061746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 2061746) = 15925248 * k + 1030873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 1030873) = 23887872 * k + 1546310 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 1546310) = 11943936 * k + 773155 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 773155) = 17915904 * k + 1159733 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 1159733) = 26873856 * k + 1739600 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 1739600) = 13436928 * k + 869800 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 869800) = 6718464 * k + 434900 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 434900) = 3359232 * k + 217450 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 217450) = 1679616 * k + 108725 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 108725) = 2519424 * k + 163088 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 163088) = 1259712 * k + 81544 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 81544) = 629856 * k + 40772 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 40772) = 314928 * k + 20386 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 20386) = 157464 * k + 10193 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 10193) = 236196 * k + 15290 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 15290) = 118098 * k + 7645 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 7645) = 177147 * k + 11468 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_419 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (419 + 4096 * k)) = 177147 * k + 18128 ∧
    shortcutStep^[18] (9 * (82 + 576 * (419 + 4096 * k)) - 1) = 177147 * k + 18128 := by
  constructor
  · have arg_eq : 82 + 576 * (419 + 4096 * k) = 2359296 * k + 241426 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 241426) = 1179648 * k + 120713 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 120713) = 1769472 * k + 181070 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 181070) = 884736 * k + 90535 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 90535) = 1327104 * k + 135803 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 135803) = 1990656 * k + 203705 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 203705) = 2985984 * k + 305558 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 305558) = 1492992 * k + 152779 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 152779) = 2239488 * k + 229169 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2239488 * k + 229169) = 3359232 * k + 343754 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 343754) = 1679616 * k + 171877 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 171877) = 2519424 * k + 257816 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 257816) = 1259712 * k + 128908 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 128908) = 629856 * k + 64454 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 64454) = 314928 * k + 32227 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 32227) = 472392 * k + 48341 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 48341) = 708588 * k + 72512 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 72512) = 354294 * k + 36256 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 36256) = 177147 * k + 18128 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (419 + 4096 * k)) - 1 = 21233664 * k + 2172833 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 2172833) = 31850496 * k + 3259250 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 3259250) = 15925248 * k + 1629625 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 1629625) = 23887872 * k + 2444438 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 2444438) = 11943936 * k + 1222219 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 1222219) = 17915904 * k + 1833329 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 1833329) = 26873856 * k + 2749994 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 2749994) = 13436928 * k + 1374997 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 1374997) = 20155392 * k + 2062496 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (20155392 * k + 2062496) = 10077696 * k + 1031248 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 1031248) = 5038848 * k + 515624 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 515624) = 2519424 * k + 257812 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 257812) = 1259712 * k + 128906 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 128906) = 629856 * k + 64453 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 64453) = 944784 * k + 96680 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 96680) = 472392 * k + 48340 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 48340) = 236196 * k + 24170 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 24170) = 118098 * k + 12085 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 12085) = 177147 * k + 18128 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_1468 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (1468 + 4096 * k)) = 531441 * k + 190487 ∧
    shortcutStep^[18] (9 * (82 + 576 * (1468 + 4096 * k)) - 1) = 531441 * k + 190487 := by
  constructor
  · have arg_eq : 82 + 576 * (1468 + 4096 * k) = 2359296 * k + 845650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 845650) = 1179648 * k + 422825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 422825) = 1769472 * k + 634238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 634238) = 884736 * k + 317119 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 317119) = 1327104 * k + 475679 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 475679) = 1990656 * k + 713519 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 713519) = 2985984 * k + 1070279 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 1070279) = 4478976 * k + 1605419 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 1605419) = 6718464 * k + 2408129 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 2408129) = 10077696 * k + 3612194 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 3612194) = 5038848 * k + 1806097 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 1806097) = 7558272 * k + 2709146 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (7558272 * k + 2709146) = 3779136 * k + 1354573 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3779136 * k + 1354573) = 5668704 * k + 2031860 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5668704 * k + 2031860) = 2834352 * k + 1015930 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2834352 * k + 1015930) = 1417176 * k + 507965 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1417176 * k + 507965) = 2125764 * k + 761948 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2125764 * k + 761948) = 1062882 * k + 380974 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1062882 * k + 380974) = 531441 * k + 190487 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (1468 + 4096 * k)) - 1 = 21233664 * k + 7610849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 7610849) = 31850496 * k + 11416274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 11416274) = 15925248 * k + 5708137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 5708137) = 23887872 * k + 8562206 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 8562206) = 11943936 * k + 4281103 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 4281103) = 17915904 * k + 6421655 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 6421655) = 26873856 * k + 9632483 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 9632483) = 40310784 * k + 14448725 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (40310784 * k + 14448725) = 60466176 * k + 21673088 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (60466176 * k + 21673088) = 30233088 * k + 10836544 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (30233088 * k + 10836544) = 15116544 * k + 5418272 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (15116544 * k + 5418272) = 7558272 * k + 2709136 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (7558272 * k + 2709136) = 3779136 * k + 1354568 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3779136 * k + 1354568) = 1889568 * k + 677284 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 677284) = 944784 * k + 338642 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 338642) = 472392 * k + 169321 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 169321) = 708588 * k + 253982 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 253982) = 354294 * k + 126991 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 126991) = 531441 * k + 190487 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_1881 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (1881 + 4096 * k)) = 531441 * k + 244073 ∧
    shortcutStep^[18] (9 * (82 + 576 * (1881 + 4096 * k)) - 1) = 531441 * k + 244073 := by
  constructor
  · have arg_eq : 82 + 576 * (1881 + 4096 * k) = 2359296 * k + 1083538 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 1083538) = 1179648 * k + 541769 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 541769) = 1769472 * k + 812654 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 812654) = 884736 * k + 406327 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 406327) = 1327104 * k + 609491 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 609491) = 1990656 * k + 914237 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 914237) = 2985984 * k + 1371356 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 1371356) = 1492992 * k + 685678 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 685678) = 746496 * k + 342839 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 342839) = 1119744 * k + 514259 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 514259) = 1679616 * k + 771389 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 771389) = 2519424 * k + 1157084 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 1157084) = 1259712 * k + 578542 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 578542) = 629856 * k + 289271 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 289271) = 944784 * k + 433907 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 433907) = 1417176 * k + 650861 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1417176 * k + 650861) = 2125764 * k + 976292 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2125764 * k + 976292) = 1062882 * k + 488146 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1062882 * k + 488146) = 531441 * k + 244073 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (1881 + 4096 * k)) - 1 = 21233664 * k + 9751841 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 9751841) = 31850496 * k + 14627762 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 14627762) = 15925248 * k + 7313881 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 7313881) = 23887872 * k + 10970822 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 10970822) = 11943936 * k + 5485411 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 5485411) = 17915904 * k + 8228117 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 8228117) = 26873856 * k + 12342176 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 12342176) = 13436928 * k + 6171088 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 6171088) = 6718464 * k + 3085544 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 3085544) = 3359232 * k + 1542772 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 1542772) = 1679616 * k + 771386 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 771386) = 839808 * k + 385693 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 385693) = 1259712 * k + 578540 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 578540) = 629856 * k + 289270 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 289270) = 314928 * k + 144635 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 144635) = 472392 * k + 216953 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 216953) = 708588 * k + 325430 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 325430) = 354294 * k + 162715 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 162715) = 531441 * k + 244073 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_2521 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (2521 + 4096 * k)) = 177147 * k + 109037 ∧
    shortcutStep^[18] (9 * (82 + 576 * (2521 + 4096 * k)) - 1) = 177147 * k + 109037 := by
  constructor
  · have arg_eq : 82 + 576 * (2521 + 4096 * k) = 2359296 * k + 1452178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 1452178) = 1179648 * k + 726089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 726089) = 1769472 * k + 1089134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1089134) = 884736 * k + 544567 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 544567) = 1327104 * k + 816851 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 816851) = 1990656 * k + 1225277 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1225277) = 2985984 * k + 1837916 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 1837916) = 1492992 * k + 918958 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 918958) = 746496 * k + 459479 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 459479) = 1119744 * k + 689219 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 689219) = 1679616 * k + 1033829 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1033829) = 2519424 * k + 1550744 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 1550744) = 1259712 * k + 775372 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 775372) = 629856 * k + 387686 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 387686) = 314928 * k + 193843 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 193843) = 472392 * k + 290765 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 290765) = 708588 * k + 436148 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 436148) = 354294 * k + 218074 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 218074) = 177147 * k + 109037 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (2521 + 4096 * k)) - 1 = 21233664 * k + 13069601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 13069601) = 31850496 * k + 19604402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 19604402) = 15925248 * k + 9802201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 9802201) = 23887872 * k + 14703302 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 14703302) = 11943936 * k + 7351651 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 7351651) = 17915904 * k + 11027477 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 11027477) = 26873856 * k + 16541216 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 16541216) = 13436928 * k + 8270608 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 8270608) = 6718464 * k + 4135304 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 4135304) = 3359232 * k + 2067652 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 2067652) = 1679616 * k + 1033826 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1033826) = 839808 * k + 516913 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 516913) = 1259712 * k + 775370 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 775370) = 629856 * k + 387685 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 387685) = 944784 * k + 581528 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 581528) = 472392 * k + 290764 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 290764) = 236196 * k + 145382 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 145382) = 118098 * k + 72691 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 72691) = 177147 * k + 109037 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_3297 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (3297 + 4096 * k)) = 177147 * k + 142598 ∧
    shortcutStep^[18] (9 * (82 + 576 * (3297 + 4096 * k)) - 1) = 177147 * k + 142598 := by
  constructor
  · have arg_eq : 82 + 576 * (3297 + 4096 * k) = 2359296 * k + 1899154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 1899154) = 1179648 * k + 949577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 949577) = 1769472 * k + 1424366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1424366) = 884736 * k + 712183 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 712183) = 1327104 * k + 1068275 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 1068275) = 1990656 * k + 1602413 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1602413) = 2985984 * k + 2403620 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 2403620) = 1492992 * k + 1201810 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 1201810) = 746496 * k + 600905 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 600905) = 1119744 * k + 901358 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 901358) = 559872 * k + 450679 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (559872 * k + 450679) = 839808 * k + 676019 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 676019) = 1259712 * k + 1014029 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1014029) = 1889568 * k + 1521044 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 1521044) = 944784 * k + 760522 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 760522) = 472392 * k + 380261 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 380261) = 708588 * k + 570392 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 570392) = 354294 * k + 285196 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 285196) = 177147 * k + 142598 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (3297 + 4096 * k)) - 1 = 21233664 * k + 17092385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 17092385) = 31850496 * k + 25638578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 25638578) = 15925248 * k + 12819289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 12819289) = 23887872 * k + 19228934 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 19228934) = 11943936 * k + 9614467 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 9614467) = 17915904 * k + 14421701 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 14421701) = 26873856 * k + 21632552 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 21632552) = 13436928 * k + 10816276 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 10816276) = 6718464 * k + 5408138 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 5408138) = 3359232 * k + 2704069 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 2704069) = 5038848 * k + 4056104 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4056104) = 2519424 * k + 2028052 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2028052) = 1259712 * k + 1014026 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1014026) = 629856 * k + 507013 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 507013) = 944784 * k + 760520 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 760520) = 472392 * k + 380260 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 380260) = 236196 * k + 190130 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 190130) = 118098 * k + 95065 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 95065) = 177147 * k + 142598 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_3502 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (3502 + 4096 * k)) = 531441 * k + 454391 ∧
    shortcutStep^[18] (9 * (82 + 576 * (3502 + 4096 * k)) - 1) = 531441 * k + 454391 := by
  constructor
  · have arg_eq : 82 + 576 * (3502 + 4096 * k) = 2359296 * k + 2017234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 2017234) = 1179648 * k + 1008617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 1008617) = 1769472 * k + 1512926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1512926) = 884736 * k + 756463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 756463) = 1327104 * k + 1134695 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 1134695) = 1990656 * k + 1702043 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1702043) = 2985984 * k + 2553065 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 2553065) = 4478976 * k + 3829598 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 3829598) = 2239488 * k + 1914799 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2239488 * k + 1914799) = 3359232 * k + 2872199 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 2872199) = 5038848 * k + 4308299 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4308299) = 7558272 * k + 6462449 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (7558272 * k + 6462449) = 11337408 * k + 9693674 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (11337408 * k + 9693674) = 5668704 * k + 4846837 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5668704 * k + 4846837) = 8503056 * k + 7270256 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (8503056 * k + 7270256) = 4251528 * k + 3635128 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (4251528 * k + 3635128) = 2125764 * k + 1817564 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2125764 * k + 1817564) = 1062882 * k + 908782 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1062882 * k + 908782) = 531441 * k + 454391 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (3502 + 4096 * k)) - 1 = 21233664 * k + 18155105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 18155105) = 31850496 * k + 27232658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 27232658) = 15925248 * k + 13616329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 13616329) = 23887872 * k + 20424494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 20424494) = 11943936 * k + 10212247 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 10212247) = 17915904 * k + 15318371 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 15318371) = 26873856 * k + 22977557 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 22977557) = 40310784 * k + 34466336 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (40310784 * k + 34466336) = 20155392 * k + 17233168 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (20155392 * k + 17233168) = 10077696 * k + 8616584 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 8616584) = 5038848 * k + 4308292 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4308292) = 2519424 * k + 2154146 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2154146) = 1259712 * k + 1077073 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1077073) = 1889568 * k + 1615610 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 1615610) = 944784 * k + 807805 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 807805) = 1417176 * k + 1211708 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1417176 * k + 1211708) = 708588 * k + 605854 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 605854) = 354294 * k + 302927 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 302927) = 531441 * k + 454391 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_3534 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (3534 + 4096 * k)) = 531441 * k + 458543 ∧
    shortcutStep^[18] (9 * (82 + 576 * (3534 + 4096 * k)) - 1) = 531441 * k + 458543 := by
  constructor
  · have arg_eq : 82 + 576 * (3534 + 4096 * k) = 2359296 * k + 2035666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 2035666) = 1179648 * k + 1017833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 1017833) = 1769472 * k + 1526750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1526750) = 884736 * k + 763375 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 763375) = 1327104 * k + 1145063 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 1145063) = 1990656 * k + 1717595 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1717595) = 2985984 * k + 2576393 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 2576393) = 4478976 * k + 3864590 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 3864590) = 2239488 * k + 1932295 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2239488 * k + 1932295) = 3359232 * k + 2898443 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 2898443) = 5038848 * k + 4347665 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4347665) = 7558272 * k + 6521498 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (7558272 * k + 6521498) = 3779136 * k + 3260749 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3779136 * k + 3260749) = 5668704 * k + 4891124 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5668704 * k + 4891124) = 2834352 * k + 2445562 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2834352 * k + 2445562) = 1417176 * k + 1222781 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1417176 * k + 1222781) = 2125764 * k + 1834172 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2125764 * k + 1834172) = 1062882 * k + 917086 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1062882 * k + 917086) = 531441 * k + 458543 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (3534 + 4096 * k)) - 1 = 21233664 * k + 18320993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 18320993) = 31850496 * k + 27481490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 27481490) = 15925248 * k + 13740745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 13740745) = 23887872 * k + 20611118 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 20611118) = 11943936 * k + 10305559 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 10305559) = 17915904 * k + 15458339 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 15458339) = 26873856 * k + 23187509 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 23187509) = 40310784 * k + 34781264 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (40310784 * k + 34781264) = 20155392 * k + 17390632 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (20155392 * k + 17390632) = 10077696 * k + 8695316 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 8695316) = 5038848 * k + 4347658 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4347658) = 2519424 * k + 2173829 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2173829) = 3779136 * k + 3260744 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3779136 * k + 3260744) = 1889568 * k + 1630372 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 1630372) = 944784 * k + 815186 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 815186) = 472392 * k + 407593 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 407593) = 708588 * k + 611390 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 611390) = 354294 * k + 305695 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 305695) = 531441 * k + 458543 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_3875 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (3875 + 4096 * k)) = 531441 * k + 502787 ∧
    shortcutStep^[18] (9 * (82 + 576 * (3875 + 4096 * k)) - 1) = 531441 * k + 502787 := by
  constructor
  · have arg_eq : 82 + 576 * (3875 + 4096 * k) = 2359296 * k + 2232082 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 2232082) = 1179648 * k + 1116041 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 1116041) = 1769472 * k + 1674062 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1674062) = 884736 * k + 837031 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 837031) = 1327104 * k + 1255547 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 1255547) = 1990656 * k + 1883321 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1883321) = 2985984 * k + 2824982 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 2824982) = 1492992 * k + 1412491 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 1412491) = 2239488 * k + 2118737 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2239488 * k + 2118737) = 3359232 * k + 3178106 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 3178106) = 1679616 * k + 1589053 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1589053) = 2519424 * k + 2383580 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2383580) = 1259712 * k + 1191790 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1191790) = 629856 * k + 595895 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 595895) = 944784 * k + 893843 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 893843) = 1417176 * k + 1340765 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1417176 * k + 1340765) = 2125764 * k + 2011148 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2125764 * k + 2011148) = 1062882 * k + 1005574 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1062882 * k + 1005574) = 531441 * k + 502787 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (3875 + 4096 * k)) - 1 = 21233664 * k + 20088737 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 20088737) = 31850496 * k + 30133106 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 30133106) = 15925248 * k + 15066553 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 15066553) = 23887872 * k + 22599830 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 22599830) = 11943936 * k + 11299915 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 11299915) = 17915904 * k + 16949873 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 16949873) = 26873856 * k + 25424810 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 25424810) = 13436928 * k + 12712405 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 12712405) = 20155392 * k + 19068608 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (20155392 * k + 19068608) = 10077696 * k + 9534304 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 9534304) = 5038848 * k + 4767152 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 4767152) = 2519424 * k + 2383576 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2383576) = 1259712 * k + 1191788 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1191788) = 629856 * k + 595894 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 595894) = 314928 * k + 297947 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 297947) = 472392 * k + 446921 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 446921) = 708588 * k + 670382 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 670382) = 354294 * k + 335191 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 335191) = 531441 * k + 502787 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_4073 (k : ℕ) :
    shortcutStep^[18] (82 + 576 * (4073 + 4096 * k)) = 177147 * k + 176159 ∧
    shortcutStep^[18] (9 * (82 + 576 * (4073 + 4096 * k)) - 1) = 177147 * k + 176159 := by
  constructor
  · have arg_eq : 82 + 576 * (4073 + 4096 * k) = 2359296 * k + 2346130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 2346130) = 1179648 * k + 1173065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 1173065) = 1769472 * k + 1759598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1759598) = 884736 * k + 879799 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 879799) = 1327104 * k + 1319699 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 1319699) = 1990656 * k + 1979549 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1979549) = 2985984 * k + 2969324 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (2985984 * k + 2969324) = 1492992 * k + 1484662 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1492992 * k + 1484662) = 746496 * k + 742331 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 742331) = 1119744 * k + 1113497 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 1113497) = 1679616 * k + 1670246 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1670246) = 839808 * k + 835123 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 835123) = 1259712 * k + 1252685 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 1252685) = 1889568 * k + 1879028 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 1879028) = 944784 * k + 939514 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 939514) = 472392 * k + 469757 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 469757) = 708588 * k + 704636 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 704636) = 354294 * k + 352318 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 352318) = 177147 * k + 176159 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (82 + 576 * (4073 + 4096 * k)) - 1 = 21233664 * k + 21115169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 21115169) = 31850496 * k + 31672754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 31672754) = 15925248 * k + 15836377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 15836377) = 23887872 * k + 23754566 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 23754566) = 11943936 * k + 11877283 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 11877283) = 17915904 * k + 17815925 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 17815925) = 26873856 * k + 26723888 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (26873856 * k + 26723888) = 13436928 * k + 13361944 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (13436928 * k + 13361944) = 6718464 * k + 6680972 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 6680972) = 3359232 * k + 3340486 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 3340486) = 1679616 * k + 1670243 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1670243) = 2519424 * k + 2505365 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 2505365) = 3779136 * k + 3758048 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3779136 * k + 3758048) = 1889568 * k + 1879024 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 1879024) = 944784 * k + 939512 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 939512) = 472392 * k + 469756 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 469756) = 236196 * k + 234878 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 234878) = 118098 * k + 117439 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 117439) = 177147 * k + 176159 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem q18_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : u % 4096 = 35 ∨ u % 4096 = 89 ∨ u % 4096 = 265 ∨ u % 4096 = 291 ∨ u % 4096 = 345 ∨ u % 4096 = 419 ∨ u % 4096 = 1059 ∨ u % 4096 = 1113 ∨ u % 4096 = 1468 ∨ u % 4096 = 1801 ∨ u % 4096 = 1881 ∨ u % 4096 = 1980 ∨ u % 4096 = 1998 ∨ u % 4096 = 2083 ∨ u % 4096 = 2137 ∨ u % 4096 = 2339 ∨ u % 4096 = 2393 ∨ u % 4096 = 2521 ∨ u % 4096 = 3107 ∨ u % 4096 = 3161 ∨ u % 4096 = 3297 ∨ u % 4096 = 3502 ∨ u % 4096 = 3534 ∨ u % 4096 = 3849 ∨ u % 4096 = 3875 ∨ u % 4096 = 4028 ∨ u % 4096 = 4046 ∨ u % 4096 = 4073) :
    P (82 + 576 * u) ↔ P (9 * (82 + 576 * u) - 1) := by
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inl (by omega : u % 2048 = 35))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inl (by omega : u % 2048 = 89)))
  rcases hu with h | hu
  ·
    have hu' : u = 265 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_265 (u / 4096)).1.trans (meet18_265 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 291))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 345)))))
  rcases hu with h | hu
  ·
    have hu' : u = 419 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_419 (u / 4096)).1.trans (meet18_419 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1059))))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1113)))))))
  rcases hu with h | hu
  ·
    have hu' : u = 1468 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_1468 (u / 4096)).1.trans (meet18_1468 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1801))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 1881 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_1881 (u / 4096)).1.trans (meet18_1881 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1980)))))))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega : u % 2048 = 1998))))))))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inl (by omega : u % 2048 = 35))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inl (by omega : u % 2048 = 89)))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 291))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 345)))))
  rcases hu with h | hu
  ·
    have hu' : u = 2521 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_2521 (u / 4096)).1.trans (meet18_2521 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1059))))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1113)))))))
  rcases hu with h | hu
  ·
    have hu' : u = 3297 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_3297 (u / 4096)).1.trans (meet18_3297 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 3502 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_3502 (u / 4096)).1.trans (meet18_3502 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 3534 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_3534 (u / 4096)).1.trans (meet18_3534 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1801))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 3875 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_3875 (u / 4096)).1.trans (meet18_3875 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 2048 = 1980)))))))))
  rcases hu with h | hu
  ·
    exact q17_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega : u % 2048 = 1998))))))))))
  ·
    have h : u % 4096 = 4073 := hu
    have hu' : u = 4073 + 4096 * (u / 4096) := by omega
    have meet : shortcutStep^[18] (82 + 576 * u) =
        shortcutStep^[18] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet18_4073 (u / 4096)).1.trans (meet18_4073 (u / 4096)).2.symm
    rw [invariant_iterate inv 18 (82 + 576 * u),
      invariant_iterate inv 18 (9 * (82 + 576 * u) - 1), meet]

#print axioms q18_of_invariant

end CollatzConjecture.QBDirectMeeting18
