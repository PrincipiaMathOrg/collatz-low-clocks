import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting

/-!
# Direct Q(B) meeting at t = 17: nine classes mod 2048

Extension of QBDirectMeeting (t = 16, u = 35, 89 mod 1024) to the
t = 17 meeting classes u = 35, 89, 291, 345, 1059, 1113, 1801, 1980,
1998 mod 2048 (n-1b07747e4c sec. 1: each finite-t class is a
Below-free Q(B) subclass for invariant P). For B = 82 + 576u in any
of these classes, shortcutStep^[17] B = shortcutStep^[17] (9B - 1)
with explicit affine common value; hence P B <-> P (9B - 1) for
shortcut-invariant P. Completeness of the class list at t = 17 is
paper/script (audit/verify_lean_e_qb_t17.py), not asserted in Lean.
General Q(B) and S cover remain open.
-/

namespace CollatzConjecture.QBDirectMeeting17

open CollatzConjecture.QBDirectMeeting

theorem meet17_35 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (35 + 2048 * k)) = 177147 * k + 3041 ∧
    shortcutStep^[17] (9 * (82 + 576 * (35 + 2048 * k)) - 1) = 177147 * k + 3041 := by
  constructor
  · have arg_eq : 82 + 576 * (35 + 2048 * k) = 1179648 * k + 20242 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 20242) = 589824 * k + 10121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 10121) = 884736 * k + 15182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 15182) = 442368 * k + 7591 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 7591) = 663552 * k + 11387 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 11387) = 995328 * k + 17081 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 17081) = 1492992 * k + 25622 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 25622) = 746496 * k + 12811 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 12811) = 1119744 * k + 19217 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1119744 * k + 19217) = 1679616 * k + 28826 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 28826) = 839808 * k + 14413 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 14413) = 1259712 * k + 21620 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 21620) = 629856 * k + 10810 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 10810) = 314928 * k + 5405 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 5405) = 472392 * k + 8108 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 8108) = 236196 * k + 4054 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 4054) = 118098 * k + 2027 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 2027) = 177147 * k + 3041 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (35 + 2048 * k)) - 1 = 10616832 * k + 182177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 182177) = 15925248 * k + 273266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 273266) = 7962624 * k + 136633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 136633) = 11943936 * k + 204950 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 204950) = 5971968 * k + 102475 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 102475) = 8957952 * k + 153713 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 153713) = 13436928 * k + 230570 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 230570) = 6718464 * k + 115285 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 115285) = 10077696 * k + 172928 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (10077696 * k + 172928) = 5038848 * k + 86464 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5038848 * k + 86464) = 2519424 * k + 43232 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 43232) = 1259712 * k + 21616 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 21616) = 629856 * k + 10808 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 10808) = 314928 * k + 5404 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 5404) = 157464 * k + 2702 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 2702) = 78732 * k + 1351 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 1351) = 118098 * k + 2027 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 2027) = 177147 * k + 3041 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_89 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (89 + 2048 * k)) = 177147 * k + 7712 ∧
    shortcutStep^[17] (9 * (82 + 576 * (89 + 2048 * k)) - 1) = 177147 * k + 7712 := by
  constructor
  · have arg_eq : 82 + 576 * (89 + 2048 * k) = 1179648 * k + 51346 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 51346) = 589824 * k + 25673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 25673) = 884736 * k + 38510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 38510) = 442368 * k + 19255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 19255) = 663552 * k + 28883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 28883) = 995328 * k + 43325 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 43325) = 1492992 * k + 64988 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 64988) = 746496 * k + 32494 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 32494) = 373248 * k + 16247 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 16247) = 559872 * k + 24371 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (559872 * k + 24371) = 839808 * k + 36557 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 36557) = 1259712 * k + 54836 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 54836) = 629856 * k + 27418 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 27418) = 314928 * k + 13709 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 13709) = 472392 * k + 20564 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 20564) = 236196 * k + 10282 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 10282) = 118098 * k + 5141 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 5141) = 177147 * k + 7712 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (89 + 2048 * k)) - 1 = 10616832 * k + 462113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 462113) = 15925248 * k + 693170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 693170) = 7962624 * k + 346585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 346585) = 11943936 * k + 519878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 519878) = 5971968 * k + 259939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 259939) = 8957952 * k + 389909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 389909) = 13436928 * k + 584864 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 584864) = 6718464 * k + 292432 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 292432) = 3359232 * k + 146216 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 146216) = 1679616 * k + 73108 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 73108) = 839808 * k + 36554 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 36554) = 419904 * k + 18277 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 18277) = 629856 * k + 27416 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 27416) = 314928 * k + 13708 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 13708) = 157464 * k + 6854 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 6854) = 78732 * k + 3427 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 3427) = 118098 * k + 5141 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 5141) = 177147 * k + 7712 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_291 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (291 + 2048 * k)) = 177147 * k + 25184 ∧
    shortcutStep^[17] (9 * (82 + 576 * (291 + 2048 * k)) - 1) = 177147 * k + 25184 := by
  constructor
  · have arg_eq : 82 + 576 * (291 + 2048 * k) = 1179648 * k + 167698 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 167698) = 589824 * k + 83849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 83849) = 884736 * k + 125774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 125774) = 442368 * k + 62887 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 62887) = 663552 * k + 94331 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 94331) = 995328 * k + 141497 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 141497) = 1492992 * k + 212246 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 212246) = 746496 * k + 106123 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 106123) = 1119744 * k + 159185 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1119744 * k + 159185) = 1679616 * k + 238778 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 238778) = 839808 * k + 119389 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 119389) = 1259712 * k + 179084 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 179084) = 629856 * k + 89542 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 89542) = 314928 * k + 44771 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 44771) = 472392 * k + 67157 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 67157) = 708588 * k + 100736 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (708588 * k + 100736) = 354294 * k + 50368 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (354294 * k + 50368) = 177147 * k + 25184 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (291 + 2048 * k)) - 1 = 10616832 * k + 1509281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 1509281) = 15925248 * k + 2263922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 2263922) = 7962624 * k + 1131961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 1131961) = 11943936 * k + 1697942 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 1697942) = 5971968 * k + 848971 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 848971) = 8957952 * k + 1273457 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 1273457) = 13436928 * k + 1910186 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 1910186) = 6718464 * k + 955093 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 955093) = 10077696 * k + 1432640 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (10077696 * k + 1432640) = 5038848 * k + 716320 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5038848 * k + 716320) = 2519424 * k + 358160 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 358160) = 1259712 * k + 179080 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 179080) = 629856 * k + 89540 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 89540) = 314928 * k + 44770 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 44770) = 157464 * k + 22385 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 22385) = 236196 * k + 33578 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 33578) = 118098 * k + 16789 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 16789) = 177147 * k + 25184 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_345 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (345 + 2048 * k)) = 177147 * k + 29855 ∧
    shortcutStep^[17] (9 * (82 + 576 * (345 + 2048 * k)) - 1) = 177147 * k + 29855 := by
  constructor
  · have arg_eq : 82 + 576 * (345 + 2048 * k) = 1179648 * k + 198802 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 198802) = 589824 * k + 99401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 99401) = 884736 * k + 149102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 149102) = 442368 * k + 74551 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 74551) = 663552 * k + 111827 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 111827) = 995328 * k + 167741 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 167741) = 1492992 * k + 251612 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 251612) = 746496 * k + 125806 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 125806) = 373248 * k + 62903 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 62903) = 559872 * k + 94355 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (559872 * k + 94355) = 839808 * k + 141533 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 141533) = 1259712 * k + 212300 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 212300) = 629856 * k + 106150 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 106150) = 314928 * k + 53075 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 53075) = 472392 * k + 79613 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 79613) = 708588 * k + 119420 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (708588 * k + 119420) = 354294 * k + 59710 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (354294 * k + 59710) = 177147 * k + 29855 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (345 + 2048 * k)) - 1 = 10616832 * k + 1789217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 1789217) = 15925248 * k + 2683826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 2683826) = 7962624 * k + 1341913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 1341913) = 11943936 * k + 2012870 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 2012870) = 5971968 * k + 1006435 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 1006435) = 8957952 * k + 1509653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 1509653) = 13436928 * k + 2264480 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 2264480) = 6718464 * k + 1132240 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 1132240) = 3359232 * k + 566120 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 566120) = 1679616 * k + 283060 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 283060) = 839808 * k + 141530 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 141530) = 419904 * k + 70765 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 70765) = 629856 * k + 106148 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 106148) = 314928 * k + 53074 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 53074) = 157464 * k + 26537 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 26537) = 236196 * k + 39806 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 39806) = 118098 * k + 19903 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 19903) = 177147 * k + 29855 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_1059 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (1059 + 2048 * k)) = 59049 * k + 30538 ∧
    shortcutStep^[17] (9 * (82 + 576 * (1059 + 2048 * k)) - 1) = 59049 * k + 30538 := by
  constructor
  · have arg_eq : 82 + 576 * (1059 + 2048 * k) = 1179648 * k + 610066 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 610066) = 589824 * k + 305033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 305033) = 884736 * k + 457550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 457550) = 442368 * k + 228775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 228775) = 663552 * k + 343163 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 343163) = 995328 * k + 514745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 514745) = 1492992 * k + 772118 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 772118) = 746496 * k + 386059 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 386059) = 1119744 * k + 579089 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1119744 * k + 579089) = 1679616 * k + 868634 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 868634) = 839808 * k + 434317 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 434317) = 1259712 * k + 651476 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 651476) = 629856 * k + 325738 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 325738) = 314928 * k + 162869 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 162869) = 472392 * k + 244304 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 244304) = 236196 * k + 122152 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 122152) = 118098 * k + 61076 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 61076) = 59049 * k + 30538 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (1059 + 2048 * k)) - 1 = 10616832 * k + 5490593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 5490593) = 15925248 * k + 8235890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 8235890) = 7962624 * k + 4117945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 4117945) = 11943936 * k + 6176918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 6176918) = 5971968 * k + 3088459 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 3088459) = 8957952 * k + 4632689 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 4632689) = 13436928 * k + 6949034 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 6949034) = 6718464 * k + 3474517 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 3474517) = 10077696 * k + 5211776 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (10077696 * k + 5211776) = 5038848 * k + 2605888 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5038848 * k + 2605888) = 2519424 * k + 1302944 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 1302944) = 1259712 * k + 651472 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 651472) = 629856 * k + 325736 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 325736) = 314928 * k + 162868 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 162868) = 157464 * k + 81434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 81434) = 78732 * k + 40717 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 40717) = 118098 * k + 61076 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 61076) = 59049 * k + 30538 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_1113 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (1113 + 2048 * k)) = 59049 * k + 32095 ∧
    shortcutStep^[17] (9 * (82 + 576 * (1113 + 2048 * k)) - 1) = 59049 * k + 32095 := by
  constructor
  · have arg_eq : 82 + 576 * (1113 + 2048 * k) = 1179648 * k + 641170 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 641170) = 589824 * k + 320585 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 320585) = 884736 * k + 480878 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 480878) = 442368 * k + 240439 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 240439) = 663552 * k + 360659 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 360659) = 995328 * k + 540989 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 540989) = 1492992 * k + 811484 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 811484) = 746496 * k + 405742 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 405742) = 373248 * k + 202871 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 202871) = 559872 * k + 304307 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (559872 * k + 304307) = 839808 * k + 456461 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 456461) = 1259712 * k + 684692 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 684692) = 629856 * k + 342346 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 342346) = 314928 * k + 171173 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 171173) = 472392 * k + 256760 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 256760) = 236196 * k + 128380 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 128380) = 118098 * k + 64190 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 64190) = 59049 * k + 32095 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (1113 + 2048 * k)) - 1 = 10616832 * k + 5770529 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 5770529) = 15925248 * k + 8655794 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 8655794) = 7962624 * k + 4327897 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 4327897) = 11943936 * k + 6491846 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 6491846) = 5971968 * k + 3245923 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 3245923) = 8957952 * k + 4868885 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 4868885) = 13436928 * k + 7303328 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 7303328) = 6718464 * k + 3651664 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 3651664) = 3359232 * k + 1825832 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 1825832) = 1679616 * k + 912916 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 912916) = 839808 * k + 456458 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 456458) = 419904 * k + 228229 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 228229) = 629856 * k + 342344 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 342344) = 314928 * k + 171172 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 171172) = 157464 * k + 85586 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 85586) = 78732 * k + 42793 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 42793) = 118098 * k + 64190 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 64190) = 59049 * k + 32095 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_1801 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (1801 + 2048 * k)) = 59049 * k + 51932 ∧
    shortcutStep^[17] (9 * (82 + 576 * (1801 + 2048 * k)) - 1) = 59049 * k + 51932 := by
  constructor
  · have arg_eq : 82 + 576 * (1801 + 2048 * k) = 1179648 * k + 1037458 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 1037458) = 589824 * k + 518729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 518729) = 884736 * k + 778094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 778094) = 442368 * k + 389047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 389047) = 663552 * k + 583571 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 583571) = 995328 * k + 875357 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 875357) = 1492992 * k + 1313036 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 1313036) = 746496 * k + 656518 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (746496 * k + 656518) = 373248 * k + 328259 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 328259) = 559872 * k + 492389 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (559872 * k + 492389) = 839808 * k + 738584 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 738584) = 419904 * k + 369292 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 369292) = 209952 * k + 184646 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (209952 * k + 184646) = 104976 * k + 92323 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (104976 * k + 92323) = 157464 * k + 138485 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 138485) = 236196 * k + 207728 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 207728) = 118098 * k + 103864 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 103864) = 59049 * k + 51932 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (1801 + 2048 * k)) - 1 = 10616832 * k + 9337121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 9337121) = 15925248 * k + 14005682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 14005682) = 7962624 * k + 7002841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 7002841) = 11943936 * k + 10504262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 10504262) = 5971968 * k + 5252131 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 5252131) = 8957952 * k + 7878197 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 7878197) = 13436928 * k + 11817296 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 11817296) = 6718464 * k + 5908648 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (6718464 * k + 5908648) = 3359232 * k + 2954324 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 2954324) = 1679616 * k + 1477162 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 1477162) = 839808 * k + 738581 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 738581) = 1259712 * k + 1107872 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 1107872) = 629856 * k + 553936 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 553936) = 314928 * k + 276968 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 276968) = 157464 * k + 138484 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 138484) = 78732 * k + 69242 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 69242) = 39366 * k + 34621 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (39366 * k + 34621) = 59049 * k + 51932 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_1980 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (1980 + 2048 * k)) = 177147 * k + 171278 ∧
    shortcutStep^[17] (9 * (82 + 576 * (1980 + 2048 * k)) - 1) = 177147 * k + 171278 := by
  constructor
  · have arg_eq : 82 + 576 * (1980 + 2048 * k) = 1179648 * k + 1140562 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 1140562) = 589824 * k + 570281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 570281) = 884736 * k + 855422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 855422) = 442368 * k + 427711 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 427711) = 663552 * k + 641567 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 641567) = 995328 * k + 962351 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 962351) = 1492992 * k + 1443527 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 1443527) = 2239488 * k + 2165291 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (2239488 * k + 2165291) = 3359232 * k + 3247937 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 3247937) = 5038848 * k + 4871906 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (5038848 * k + 4871906) = 2519424 * k + 2435953 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 2435953) = 3779136 * k + 3653930 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3779136 * k + 3653930) = 1889568 * k + 1826965 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1889568 * k + 1826965) = 2834352 * k + 2740448 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2834352 * k + 2740448) = 1417176 * k + 1370224 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1417176 * k + 1370224) = 708588 * k + 685112 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (708588 * k + 685112) = 354294 * k + 342556 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (354294 * k + 342556) = 177147 * k + 171278 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (1980 + 2048 * k)) - 1 = 10616832 * k + 10265057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 10265057) = 15925248 * k + 15397586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 15397586) = 7962624 * k + 7698793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 7698793) = 11943936 * k + 11548190 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 11548190) = 5971968 * k + 5774095 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 5774095) = 8957952 * k + 8661143 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 8661143) = 13436928 * k + 12991715 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 12991715) = 20155392 * k + 19487573 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (20155392 * k + 19487573) = 30233088 * k + 29231360 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (30233088 * k + 29231360) = 15116544 * k + 14615680 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (15116544 * k + 14615680) = 7558272 * k + 7307840 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (7558272 * k + 7307840) = 3779136 * k + 3653920 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3779136 * k + 3653920) = 1889568 * k + 1826960 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1889568 * k + 1826960) = 944784 * k + 913480 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (944784 * k + 913480) = 472392 * k + 456740 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 456740) = 236196 * k + 228370 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 228370) = 118098 * k + 114185 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 114185) = 177147 * k + 171278 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_1998 (k : ℕ) :
    shortcutStep^[17] (82 + 576 * (1998 + 2048 * k)) = 177147 * k + 172835 ∧
    shortcutStep^[17] (9 * (82 + 576 * (1998 + 2048 * k)) - 1) = 177147 * k + 172835 := by
  constructor
  · have arg_eq : 82 + 576 * (1998 + 2048 * k) = 1179648 * k + 1150930 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 1150930) = 589824 * k + 575465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 575465) = 884736 * k + 863198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 863198) = 442368 * k + 431599 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 431599) = 663552 * k + 647399 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 647399) = 995328 * k + 971099 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 971099) = 1492992 * k + 1456649 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (1492992 * k + 1456649) = 2239488 * k + 2184974 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (2239488 * k + 2184974) = 1119744 * k + 1092487 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1119744 * k + 1092487) = 1679616 * k + 1638731 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 1638731) = 2519424 * k + 2458097 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 2458097) = 3779136 * k + 3687146 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3779136 * k + 3687146) = 1889568 * k + 1843573 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1889568 * k + 1843573) = 2834352 * k + 2765360 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2834352 * k + 2765360) = 1417176 * k + 1382680 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1417176 * k + 1382680) = 708588 * k + 691340 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (708588 * k + 691340) = 354294 * k + 345670 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (354294 * k + 345670) = 177147 * k + 172835 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (82 + 576 * (1998 + 2048 * k)) - 1 = 10616832 * k + 10358369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 10358369) = 15925248 * k + 15537554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 15537554) = 7962624 * k + 7768777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 7768777) = 11943936 * k + 11653166 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 11653166) = 5971968 * k + 5826583 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 5826583) = 8957952 * k + 8739875 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 8739875) = 13436928 * k + 13109813 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (13436928 * k + 13109813) = 20155392 * k + 19664720 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (20155392 * k + 19664720) = 10077696 * k + 9832360 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (10077696 * k + 9832360) = 5038848 * k + 4916180 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5038848 * k + 4916180) = 2519424 * k + 2458090 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2519424 * k + 2458090) = 1259712 * k + 1229045 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 1229045) = 1889568 * k + 1843568 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1889568 * k + 1843568) = 944784 * k + 921784 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (944784 * k + 921784) = 472392 * k + 460892 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (472392 * k + 460892) = 236196 * k + 230446 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 230446) = 118098 * k + 115223 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 115223) = 177147 * k + 172835 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem q17_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : u % 2048 = 35 ∨ u % 2048 = 89 ∨ u % 2048 = 291 ∨ u % 2048 = 345 ∨ u % 2048 = 1059 ∨ u % 2048 = 1113 ∨ u % 2048 = 1801 ∨ u % 2048 = 1980 ∨ u % 2048 = 1998) :
    P (82 + 576 * u) ↔ P (9 * (82 + 576 * u) - 1) := by
  have meet : shortcutStep^[17] (82 + 576 * u) =
      shortcutStep^[17] (9 * (82 + 576 * u) - 1) := by
    rcases hu with h | hu
    · have hu' : u = 35 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_35 (u / 2048)).1.trans (meet17_35 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 89 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_89 (u / 2048)).1.trans (meet17_89 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 291 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_291 (u / 2048)).1.trans (meet17_291 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 345 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_345 (u / 2048)).1.trans (meet17_345 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 1059 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_1059 (u / 2048)).1.trans (meet17_1059 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 1113 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_1113 (u / 2048)).1.trans (meet17_1113 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 1801 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_1801 (u / 2048)).1.trans (meet17_1801 (u / 2048)).2.symm
    rcases hu with h | hu
    · have hu' : u = 1980 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_1980 (u / 2048)).1.trans (meet17_1980 (u / 2048)).2.symm
    · have h : u % 2048 = 1998 := hu
      have hu' : u = 1998 + 2048 * (u / 2048) := by omega
      rw [hu']
      exact (meet17_1998 (u / 2048)).1.trans (meet17_1998 (u / 2048)).2.symm
  rw [invariant_iterate inv 17 (82 + 576 * u),
    invariant_iterate inv 17 (9 * (82 + 576 * u) - 1), meet]

#print axioms q17_of_invariant

end CollatzConjecture.QBDirectMeeting17
