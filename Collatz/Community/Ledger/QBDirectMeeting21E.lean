import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, E: new classes mod 32768

lean-e, 2026-12-16. Shard E of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21E

open CollatzConjecture.QBDirectMeeting

theorem meet21_15498 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15498 + 32768 * k)) = 531441 * k + 251354 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15498 + 32768 * k)) - 1) = 531441 * k + 251354 := by
  constructor
  · have arg_eq : 82 + 576 * (15498 + 32768 * k) = 18874368 * k + 8926930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8926930) = 9437184 * k + 4463465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4463465) = 14155776 * k + 6695198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6695198) = 7077888 * k + 3347599 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3347599) = 10616832 * k + 5021399 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5021399) = 15925248 * k + 7532099 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7532099) = 23887872 * k + 11298149 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11298149) = 35831808 * k + 16947224 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16947224) = 17915904 * k + 8473612 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8473612) = 8957952 * k + 4236806 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4236806) = 4478976 * k + 2118403 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2118403) = 6718464 * k + 3177605 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3177605) = 10077696 * k + 4766408 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4766408) = 5038848 * k + 2383204 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2383204) = 2519424 * k + 1191602 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1191602) = 1259712 * k + 595801 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 595801) = 1889568 * k + 893702 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 893702) = 944784 * k + 446851 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 446851) = 1417176 * k + 670277 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 670277) = 2125764 * k + 1005416 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1005416) = 1062882 * k + 502708 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 502708) = 531441 * k + 251354 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15498 + 32768 * k)) - 1 = 169869312 * k + 80342369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 80342369) = 254803968 * k + 120513554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 120513554) = 127401984 * k + 60256777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 60256777) = 191102976 * k + 90385166 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 90385166) = 95551488 * k + 45192583 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 45192583) = 143327232 * k + 67788875 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 67788875) = 214990848 * k + 101683313 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 101683313) = 322486272 * k + 152524970 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 152524970) = 161243136 * k + 76262485 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 76262485) = 241864704 * k + 114393728 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 114393728) = 120932352 * k + 57196864 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 57196864) = 60466176 * k + 28598432 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 28598432) = 30233088 * k + 14299216 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14299216) = 15116544 * k + 7149608 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7149608) = 7558272 * k + 3574804 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3574804) = 3779136 * k + 1787402 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1787402) = 1889568 * k + 893701 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 893701) = 2834352 * k + 1340552 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1340552) = 1417176 * k + 670276 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 670276) = 708588 * k + 335138 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 335138) = 354294 * k + 167569 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 167569) = 531441 * k + 251354 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_15503 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15503 + 32768 * k)) = 531441 * k + 251435 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15503 + 32768 * k)) - 1) = 531441 * k + 251435 := by
  constructor
  · have arg_eq : 82 + 576 * (15503 + 32768 * k) = 18874368 * k + 8929810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8929810) = 9437184 * k + 4464905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4464905) = 14155776 * k + 6697358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6697358) = 7077888 * k + 3348679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3348679) = 10616832 * k + 5023019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5023019) = 15925248 * k + 7534529 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7534529) = 23887872 * k + 11301794 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11301794) = 11943936 * k + 5650897 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 5650897) = 17915904 * k + 8476346 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8476346) = 8957952 * k + 4238173 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4238173) = 13436928 * k + 6357260 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6357260) = 6718464 * k + 3178630 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3178630) = 3359232 * k + 1589315 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1589315) = 5038848 * k + 2383973 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2383973) = 7558272 * k + 3575960 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3575960) = 3779136 * k + 1787980 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1787980) = 1889568 * k + 893990 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 893990) = 944784 * k + 446995 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 446995) = 1417176 * k + 670493 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 670493) = 2125764 * k + 1005740 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1005740) = 1062882 * k + 502870 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 502870) = 531441 * k + 251435 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15503 + 32768 * k)) - 1 = 169869312 * k + 80368289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 80368289) = 254803968 * k + 120552434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 120552434) = 127401984 * k + 60276217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 60276217) = 191102976 * k + 90414326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 90414326) = 95551488 * k + 45207163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 45207163) = 143327232 * k + 67810745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 67810745) = 214990848 * k + 101716118 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 101716118) = 107495424 * k + 50858059 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 50858059) = 161243136 * k + 76287089 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 76287089) = 241864704 * k + 114430634 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 114430634) = 120932352 * k + 57215317 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 57215317) = 181398528 * k + 85822976 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 85822976) = 90699264 * k + 42911488 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 42911488) = 45349632 * k + 21455744 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 21455744) = 22674816 * k + 10727872 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10727872) = 11337408 * k + 5363936 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5363936) = 5668704 * k + 2681968 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2681968) = 2834352 * k + 1340984 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1340984) = 1417176 * k + 670492 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 670492) = 708588 * k + 335246 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 335246) = 354294 * k + 167623 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 167623) = 531441 * k + 251435 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_15561 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15561 + 32768 * k)) = 1594323 * k + 757127 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15561 + 32768 * k)) - 1) = 1594323 * k + 757127 := by
  constructor
  · have arg_eq : 82 + 576 * (15561 + 32768 * k) = 18874368 * k + 8963218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8963218) = 9437184 * k + 4481609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4481609) = 14155776 * k + 6722414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6722414) = 7077888 * k + 3361207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3361207) = 10616832 * k + 5041811 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5041811) = 15925248 * k + 7562717 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7562717) = 23887872 * k + 11344076 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11344076) = 11943936 * k + 5672038 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 5672038) = 5971968 * k + 2836019 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2836019) = 8957952 * k + 4254029 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4254029) = 13436928 * k + 6381044 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6381044) = 6718464 * k + 3190522 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3190522) = 3359232 * k + 1595261 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1595261) = 5038848 * k + 2392892 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2392892) = 2519424 * k + 1196446 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1196446) = 1259712 * k + 598223 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 598223) = 1889568 * k + 897335 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 897335) = 2834352 * k + 1346003 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1346003) = 4251528 * k + 2019005 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2019005) = 6377292 * k + 3028508 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3028508) = 3188646 * k + 1514254 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1514254) = 1594323 * k + 757127 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15561 + 32768 * k)) - 1 = 169869312 * k + 80668961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 80668961) = 254803968 * k + 121003442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 121003442) = 127401984 * k + 60501721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 60501721) = 191102976 * k + 90752582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 90752582) = 95551488 * k + 45376291 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 45376291) = 143327232 * k + 68064437 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 68064437) = 214990848 * k + 102096656 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 102096656) = 107495424 * k + 51048328 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 51048328) = 53747712 * k + 25524164 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 25524164) = 26873856 * k + 12762082 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12762082) = 13436928 * k + 6381041 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6381041) = 20155392 * k + 9571562 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9571562) = 10077696 * k + 4785781 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4785781) = 15116544 * k + 7178672 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7178672) = 7558272 * k + 3589336 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3589336) = 3779136 * k + 1794668 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1794668) = 1889568 * k + 897334 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 897334) = 944784 * k + 448667 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 448667) = 1417176 * k + 673001 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 673001) = 2125764 * k + 1009502 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1009502) = 1062882 * k + 504751 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 504751) = 1594323 * k + 757127 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_15842 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15842 + 32768 * k)) = 1594323 * k + 770798 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15842 + 32768 * k)) - 1) = 1594323 * k + 770798 := by
  constructor
  · have arg_eq : 82 + 576 * (15842 + 32768 * k) = 18874368 * k + 9125074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9125074) = 9437184 * k + 4562537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4562537) = 14155776 * k + 6843806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6843806) = 7077888 * k + 3421903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3421903) = 10616832 * k + 5132855 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5132855) = 15925248 * k + 7699283 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7699283) = 23887872 * k + 11548925 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11548925) = 35831808 * k + 17323388 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 17323388) = 17915904 * k + 8661694 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8661694) = 8957952 * k + 4330847 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4330847) = 13436928 * k + 6496271 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6496271) = 20155392 * k + 9744407 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9744407) = 30233088 * k + 14616611 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14616611) = 45349632 * k + 21924917 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 21924917) = 68024448 * k + 32887376 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 32887376) = 34012224 * k + 16443688 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 16443688) = 17006112 * k + 8221844 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8221844) = 8503056 * k + 4110922 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4110922) = 4251528 * k + 2055461 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2055461) = 6377292 * k + 3083192 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3083192) = 3188646 * k + 1541596 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1541596) = 1594323 * k + 770798 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15842 + 32768 * k)) - 1 = 169869312 * k + 82125665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 82125665) = 254803968 * k + 123188498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 123188498) = 127401984 * k + 61594249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 61594249) = 191102976 * k + 92391374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 92391374) = 95551488 * k + 46195687 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 46195687) = 143327232 * k + 69293531 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 69293531) = 214990848 * k + 103940297 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 103940297) = 322486272 * k + 155910446 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 155910446) = 161243136 * k + 77955223 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 77955223) = 241864704 * k + 116932835 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 116932835) = 362797056 * k + 175399253 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 175399253) = 544195584 * k + 263098880 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (544195584 * k + 263098880) = 272097792 * k + 131549440 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (272097792 * k + 131549440) = 136048896 * k + 65774720 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 65774720) = 68024448 * k + 32887360 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 32887360) = 34012224 * k + 16443680 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 16443680) = 17006112 * k + 8221840 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8221840) = 8503056 * k + 4110920 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4110920) = 4251528 * k + 2055460 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2055460) = 2125764 * k + 1027730 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1027730) = 1062882 * k + 513865 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 513865) = 1594323 * k + 770798 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16060 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16060 + 32768 * k)) = 4782969 * k + 2344214 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16060 + 32768 * k)) - 1) = 4782969 * k + 2344214 := by
  constructor
  · have arg_eq : 82 + 576 * (16060 + 32768 * k) = 18874368 * k + 9250642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9250642) = 9437184 * k + 4625321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4625321) = 14155776 * k + 6937982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6937982) = 7077888 * k + 3468991 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3468991) = 10616832 * k + 5203487 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5203487) = 15925248 * k + 7805231 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7805231) = 23887872 * k + 11707847 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11707847) = 35831808 * k + 17561771 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 17561771) = 53747712 * k + 26342657 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 26342657) = 80621568 * k + 39513986 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 39513986) = 40310784 * k + 19756993 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 19756993) = 60466176 * k + 29635490 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 29635490) = 30233088 * k + 14817745 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14817745) = 45349632 * k + 22226618 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 22226618) = 22674816 * k + 11113309 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11113309) = 34012224 * k + 16669964 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 16669964) = 17006112 * k + 8334982 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8334982) = 8503056 * k + 4167491 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4167491) = 12754584 * k + 6251237 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 6251237) = 19131876 * k + 9376856 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 9376856) = 9565938 * k + 4688428 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4688428) = 4782969 * k + 2344214 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16060 + 32768 * k)) - 1 = 169869312 * k + 83255777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 83255777) = 254803968 * k + 124883666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 124883666) = 127401984 * k + 62441833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 62441833) = 191102976 * k + 93662750 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 93662750) = 95551488 * k + 46831375 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 46831375) = 143327232 * k + 70247063 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 70247063) = 214990848 * k + 105370595 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 105370595) = 322486272 * k + 158055893 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 158055893) = 483729408 * k + 237083840 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 237083840) = 241864704 * k + 118541920 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 118541920) = 120932352 * k + 59270960 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 59270960) = 60466176 * k + 29635480 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 29635480) = 30233088 * k + 14817740 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14817740) = 15116544 * k + 7408870 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7408870) = 7558272 * k + 3704435 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3704435) = 11337408 * k + 5556653 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5556653) = 17006112 * k + 8334980 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 8334980) = 8503056 * k + 4167490 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4167490) = 4251528 * k + 2083745 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2083745) = 6377292 * k + 3125618 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3125618) = 3188646 * k + 1562809 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1562809) = 4782969 * k + 2344214 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16089 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16089 + 32768 * k)) = 531441 * k + 260939 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16089 + 32768 * k)) - 1) = 531441 * k + 260939 := by
  constructor
  · have arg_eq : 82 + 576 * (16089 + 32768 * k) = 18874368 * k + 9267346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9267346) = 9437184 * k + 4633673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4633673) = 14155776 * k + 6950510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6950510) = 7077888 * k + 3475255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3475255) = 10616832 * k + 5212883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5212883) = 15925248 * k + 7819325 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7819325) = 23887872 * k + 11728988 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11728988) = 11943936 * k + 5864494 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 5864494) = 5971968 * k + 2932247 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2932247) = 8957952 * k + 4398371 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4398371) = 13436928 * k + 6597557 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6597557) = 20155392 * k + 9896336 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9896336) = 10077696 * k + 4948168 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4948168) = 5038848 * k + 2474084 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2474084) = 2519424 * k + 1237042 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1237042) = 1259712 * k + 618521 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 618521) = 1889568 * k + 927782 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 927782) = 944784 * k + 463891 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 463891) = 1417176 * k + 695837 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 695837) = 2125764 * k + 1043756 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1043756) = 1062882 * k + 521878 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 521878) = 531441 * k + 260939 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16089 + 32768 * k)) - 1 = 169869312 * k + 83406113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 83406113) = 254803968 * k + 125109170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 125109170) = 127401984 * k + 62554585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 62554585) = 191102976 * k + 93831878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 93831878) = 95551488 * k + 46915939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 46915939) = 143327232 * k + 70373909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 70373909) = 214990848 * k + 105560864 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 105560864) = 107495424 * k + 52780432 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 52780432) = 53747712 * k + 26390216 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 26390216) = 26873856 * k + 13195108 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 13195108) = 13436928 * k + 6597554 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6597554) = 6718464 * k + 3298777 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3298777) = 10077696 * k + 4948166 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4948166) = 5038848 * k + 2474083 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2474083) = 7558272 * k + 3711125 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3711125) = 11337408 * k + 5566688 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5566688) = 5668704 * k + 2783344 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2783344) = 2834352 * k + 1391672 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1391672) = 1417176 * k + 695836 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 695836) = 708588 * k + 347918 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 347918) = 354294 * k + 173959 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 173959) = 531441 * k + 260939 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16124 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16124 + 32768 * k)) = 4782969 * k + 2353556 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16124 + 32768 * k)) - 1) = 4782969 * k + 2353556 := by
  constructor
  · have arg_eq : 82 + 576 * (16124 + 32768 * k) = 18874368 * k + 9287506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9287506) = 9437184 * k + 4643753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4643753) = 14155776 * k + 6965630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6965630) = 7077888 * k + 3482815 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3482815) = 10616832 * k + 5224223 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5224223) = 15925248 * k + 7836335 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7836335) = 23887872 * k + 11754503 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11754503) = 35831808 * k + 17631755 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 17631755) = 53747712 * k + 26447633 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 26447633) = 80621568 * k + 39671450 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 39671450) = 40310784 * k + 19835725 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 19835725) = 60466176 * k + 29753588 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 29753588) = 30233088 * k + 14876794 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14876794) = 15116544 * k + 7438397 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7438397) = 22674816 * k + 11157596 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11157596) = 11337408 * k + 5578798 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5578798) = 5668704 * k + 2789399 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2789399) = 8503056 * k + 4184099 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4184099) = 12754584 * k + 6276149 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 6276149) = 19131876 * k + 9414224 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 9414224) = 9565938 * k + 4707112 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4707112) = 4782969 * k + 2353556 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16124 + 32768 * k)) - 1 = 169869312 * k + 83587553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 83587553) = 254803968 * k + 125381330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 125381330) = 127401984 * k + 62690665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 62690665) = 191102976 * k + 94035998 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 94035998) = 95551488 * k + 47017999 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 47017999) = 143327232 * k + 70526999 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 70526999) = 214990848 * k + 105790499 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 105790499) = 322486272 * k + 158685749 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 158685749) = 483729408 * k + 238028624 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 238028624) = 241864704 * k + 119014312 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 119014312) = 120932352 * k + 59507156 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 59507156) = 60466176 * k + 29753578 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 29753578) = 30233088 * k + 14876789 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 14876789) = 45349632 * k + 22315184 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 22315184) = 22674816 * k + 11157592 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11157592) = 11337408 * k + 5578796 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5578796) = 5668704 * k + 2789398 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2789398) = 2834352 * k + 1394699 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1394699) = 4251528 * k + 2092049 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2092049) = 6377292 * k + 3138074 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3138074) = 3188646 * k + 1569037 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1569037) = 4782969 * k + 2353556 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16609 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16609 + 32768 * k)) = 4782969 * k + 2424350 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16609 + 32768 * k)) - 1) = 4782969 * k + 2424350 := by
  constructor
  · have arg_eq : 82 + 576 * (16609 + 32768 * k) = 18874368 * k + 9566866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9566866) = 9437184 * k + 4783433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4783433) = 14155776 * k + 7175150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7175150) = 7077888 * k + 3587575 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3587575) = 10616832 * k + 5381363 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5381363) = 15925248 * k + 8072045 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8072045) = 23887872 * k + 12108068 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 12108068) = 11943936 * k + 6054034 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6054034) = 5971968 * k + 3027017 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3027017) = 8957952 * k + 4540526 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4540526) = 4478976 * k + 2270263 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2270263) = 6718464 * k + 3405395 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3405395) = 10077696 * k + 5108093 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5108093) = 15116544 * k + 7662140 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7662140) = 7558272 * k + 3831070 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3831070) = 3779136 * k + 1915535 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1915535) = 5668704 * k + 2873303 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2873303) = 8503056 * k + 4309955 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4309955) = 12754584 * k + 6464933 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 6464933) = 19131876 * k + 9697400 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 9697400) = 9565938 * k + 4848700 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4848700) = 4782969 * k + 2424350 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16609 + 32768 * k)) - 1 = 169869312 * k + 86101793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 86101793) = 254803968 * k + 129152690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 129152690) = 127401984 * k + 64576345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 64576345) = 191102976 * k + 96864518 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 96864518) = 95551488 * k + 48432259 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 48432259) = 143327232 * k + 72648389 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 72648389) = 214990848 * k + 108972584 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 108972584) = 107495424 * k + 54486292 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 54486292) = 53747712 * k + 27243146 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 27243146) = 26873856 * k + 13621573 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 13621573) = 40310784 * k + 20432360 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 20432360) = 20155392 * k + 10216180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 10216180) = 10077696 * k + 5108090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5108090) = 5038848 * k + 2554045 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2554045) = 7558272 * k + 3831068 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3831068) = 3779136 * k + 1915534 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1915534) = 1889568 * k + 957767 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 957767) = 2834352 * k + 1436651 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1436651) = 4251528 * k + 2154977 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2154977) = 6377292 * k + 3232466 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3232466) = 3188646 * k + 1616233 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1616233) = 4782969 * k + 2424350 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16973 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16973 + 32768 * k)) = 531441 * k + 275276 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16973 + 32768 * k)) - 1) = 531441 * k + 275276 := by
  constructor
  · have arg_eq : 82 + 576 * (16973 + 32768 * k) = 18874368 * k + 9776530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9776530) = 9437184 * k + 4888265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4888265) = 14155776 * k + 7332398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7332398) = 7077888 * k + 3666199 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3666199) = 10616832 * k + 5499299 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5499299) = 15925248 * k + 8248949 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8248949) = 23887872 * k + 12373424 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 12373424) = 11943936 * k + 6186712 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6186712) = 5971968 * k + 3093356 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3093356) = 2985984 * k + 1546678 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1546678) = 1492992 * k + 773339 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 773339) = 2239488 * k + 1160009 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1160009) = 3359232 * k + 1740014 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1740014) = 1679616 * k + 870007 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 870007) = 2519424 * k + 1305011 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1305011) = 3779136 * k + 1957517 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1957517) = 5668704 * k + 2936276 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2936276) = 2834352 * k + 1468138 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1468138) = 1417176 * k + 734069 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 734069) = 2125764 * k + 1101104 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1101104) = 1062882 * k + 550552 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 550552) = 531441 * k + 275276 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16973 + 32768 * k)) - 1 = 169869312 * k + 87988769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 87988769) = 254803968 * k + 131983154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 131983154) = 127401984 * k + 65991577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 65991577) = 191102976 * k + 98987366 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 98987366) = 95551488 * k + 49493683 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 49493683) = 143327232 * k + 74240525 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 74240525) = 214990848 * k + 111360788 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 111360788) = 107495424 * k + 55680394 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 55680394) = 53747712 * k + 27840197 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 27840197) = 80621568 * k + 41760296 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 41760296) = 40310784 * k + 20880148 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 20880148) = 20155392 * k + 10440074 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 10440074) = 10077696 * k + 5220037 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5220037) = 15116544 * k + 7830056 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7830056) = 7558272 * k + 3915028 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3915028) = 3779136 * k + 1957514 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1957514) = 1889568 * k + 978757 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 978757) = 2834352 * k + 1468136 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1468136) = 1417176 * k + 734068 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 734068) = 708588 * k + 367034 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 367034) = 354294 * k + 183517 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 183517) = 531441 * k + 275276 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_16987 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (16987 + 32768 * k)) = 1594323 * k + 826508 ∧
    shortcutStep^[21] (9 * (82 + 576 * (16987 + 32768 * k)) - 1) = 1594323 * k + 826508 := by
  constructor
  · have arg_eq : 82 + 576 * (16987 + 32768 * k) = 18874368 * k + 9784594 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 9784594) = 9437184 * k + 4892297 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4892297) = 14155776 * k + 7338446 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7338446) = 7077888 * k + 3669223 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3669223) = 10616832 * k + 5503835 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5503835) = 15925248 * k + 8255753 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8255753) = 23887872 * k + 12383630 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 12383630) = 11943936 * k + 6191815 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6191815) = 17915904 * k + 9287723 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 9287723) = 26873856 * k + 13931585 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 13931585) = 40310784 * k + 20897378 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 20897378) = 20155392 * k + 10448689 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 10448689) = 30233088 * k + 15673034 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 15673034) = 15116544 * k + 7836517 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7836517) = 22674816 * k + 11754776 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 11754776) = 11337408 * k + 5877388 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5877388) = 5668704 * k + 2938694 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2938694) = 2834352 * k + 1469347 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1469347) = 4251528 * k + 2204021 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2204021) = 6377292 * k + 3306032 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3306032) = 3188646 * k + 1653016 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1653016) = 1594323 * k + 826508 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (16987 + 32768 * k)) - 1 = 169869312 * k + 88061345 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 88061345) = 254803968 * k + 132092018 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 132092018) = 127401984 * k + 66046009 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 66046009) = 191102976 * k + 99069014 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 99069014) = 95551488 * k + 49534507 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 49534507) = 143327232 * k + 74301761 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 74301761) = 214990848 * k + 111452642 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 111452642) = 107495424 * k + 55726321 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 55726321) = 161243136 * k + 83589482 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 83589482) = 80621568 * k + 41794741 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 41794741) = 120932352 * k + 62692112 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 62692112) = 60466176 * k + 31346056 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 31346056) = 30233088 * k + 15673028 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 15673028) = 15116544 * k + 7836514 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7836514) = 7558272 * k + 3918257 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3918257) = 11337408 * k + 5877386 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5877386) = 5668704 * k + 2938693 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2938693) = 8503056 * k + 4408040 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4408040) = 4251528 * k + 2204020 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2204020) = 2125764 * k + 1102010 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1102010) = 1062882 * k + 551005 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 551005) = 1594323 * k + 826508 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_18126 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18126 + 32768 * k)) = 4782969 * k + 2645777 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18126 + 32768 * k)) - 1) = 4782969 * k + 2645777 := by
  constructor
  · have arg_eq : 82 + 576 * (18126 + 32768 * k) = 18874368 * k + 10440658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10440658) = 9437184 * k + 5220329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5220329) = 14155776 * k + 7830494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7830494) = 7077888 * k + 3915247 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3915247) = 10616832 * k + 5872871 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5872871) = 15925248 * k + 8809307 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8809307) = 23887872 * k + 13213961 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13213961) = 35831808 * k + 19820942 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 19820942) = 17915904 * k + 9910471 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 9910471) = 26873856 * k + 14865707 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 14865707) = 40310784 * k + 22298561 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22298561) = 60466176 * k + 33447842 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 33447842) = 30233088 * k + 16723921 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 16723921) = 45349632 * k + 25085882 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 25085882) = 22674816 * k + 12542941 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12542941) = 34012224 * k + 18814412 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 18814412) = 17006112 * k + 9407206 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 9407206) = 8503056 * k + 4703603 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4703603) = 12754584 * k + 7055405 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 7055405) = 19131876 * k + 10583108 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 10583108) = 9565938 * k + 5291554 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 5291554) = 4782969 * k + 2645777 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18126 + 32768 * k)) - 1 = 169869312 * k + 93965921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 93965921) = 254803968 * k + 140948882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 140948882) = 127401984 * k + 70474441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 70474441) = 191102976 * k + 105711662 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 105711662) = 95551488 * k + 52855831 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 52855831) = 143327232 * k + 79283747 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 79283747) = 214990848 * k + 118925621 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 118925621) = 322486272 * k + 178388432 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 178388432) = 161243136 * k + 89194216 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 89194216) = 80621568 * k + 44597108 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 44597108) = 40310784 * k + 22298554 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22298554) = 20155392 * k + 11149277 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11149277) = 30233088 * k + 16723916 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 16723916) = 15116544 * k + 8361958 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8361958) = 7558272 * k + 4180979 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4180979) = 11337408 * k + 6271469 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6271469) = 17006112 * k + 9407204 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 9407204) = 8503056 * k + 4703602 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4703602) = 4251528 * k + 2351801 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2351801) = 6377292 * k + 3527702 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3527702) = 3188646 * k + 1763851 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1763851) = 4782969 * k + 2645777 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_18190 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18190 + 32768 * k)) = 4782969 * k + 2655119 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18190 + 32768 * k)) - 1) = 4782969 * k + 2655119 := by
  constructor
  · have arg_eq : 82 + 576 * (18190 + 32768 * k) = 18874368 * k + 10477522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10477522) = 9437184 * k + 5238761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5238761) = 14155776 * k + 7858142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7858142) = 7077888 * k + 3929071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3929071) = 10616832 * k + 5893607 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5893607) = 15925248 * k + 8840411 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8840411) = 23887872 * k + 13260617 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13260617) = 35831808 * k + 19890926 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 19890926) = 17915904 * k + 9945463 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 9945463) = 26873856 * k + 14918195 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 14918195) = 40310784 * k + 22377293 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22377293) = 60466176 * k + 33565940 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 33565940) = 30233088 * k + 16782970 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 16782970) = 15116544 * k + 8391485 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8391485) = 22674816 * k + 12587228 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12587228) = 11337408 * k + 6293614 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6293614) = 5668704 * k + 3146807 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3146807) = 8503056 * k + 4720211 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4720211) = 12754584 * k + 7080317 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 7080317) = 19131876 * k + 10620476 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 10620476) = 9565938 * k + 5310238 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 5310238) = 4782969 * k + 2655119 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18190 + 32768 * k)) - 1 = 169869312 * k + 94297697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 94297697) = 254803968 * k + 141446546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 141446546) = 127401984 * k + 70723273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 70723273) = 191102976 * k + 106084910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 106084910) = 95551488 * k + 53042455 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 53042455) = 143327232 * k + 79563683 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 79563683) = 214990848 * k + 119345525 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 119345525) = 322486272 * k + 179018288 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 179018288) = 161243136 * k + 89509144 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 89509144) = 80621568 * k + 44754572 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 44754572) = 40310784 * k + 22377286 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22377286) = 20155392 * k + 11188643 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11188643) = 30233088 * k + 16782965 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 16782965) = 45349632 * k + 25174448 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 25174448) = 22674816 * k + 12587224 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12587224) = 11337408 * k + 6293612 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6293612) = 5668704 * k + 3146806 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3146806) = 2834352 * k + 1573403 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1573403) = 4251528 * k + 2360105 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2360105) = 6377292 * k + 3540158 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3540158) = 3188646 * k + 1770079 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1770079) = 4782969 * k + 2655119 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_18425 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18425 + 32768 * k)) = 1594323 * k + 896474 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18425 + 32768 * k)) - 1) = 1594323 * k + 896474 := by
  constructor
  · have arg_eq : 82 + 576 * (18425 + 32768 * k) = 18874368 * k + 10612882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10612882) = 9437184 * k + 5306441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5306441) = 14155776 * k + 7959662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 7959662) = 7077888 * k + 3979831 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3979831) = 10616832 * k + 5969747 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 5969747) = 15925248 * k + 8954621 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 8954621) = 23887872 * k + 13431932 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13431932) = 11943936 * k + 6715966 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6715966) = 5971968 * k + 3357983 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3357983) = 8957952 * k + 5036975 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5036975) = 13436928 * k + 7555463 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7555463) = 20155392 * k + 11333195 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11333195) = 30233088 * k + 16999793 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 16999793) = 45349632 * k + 25499690 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 25499690) = 22674816 * k + 12749845 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12749845) = 34012224 * k + 19124768 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 19124768) = 17006112 * k + 9562384 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 9562384) = 8503056 * k + 4781192 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4781192) = 4251528 * k + 2390596 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2390596) = 2125764 * k + 1195298 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1195298) = 1062882 * k + 597649 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 597649) = 1594323 * k + 896474 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18425 + 32768 * k)) - 1 = 169869312 * k + 95515937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 95515937) = 254803968 * k + 143273906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 143273906) = 127401984 * k + 71636953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 71636953) = 191102976 * k + 107455430 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 107455430) = 95551488 * k + 53727715 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 53727715) = 143327232 * k + 80591573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 80591573) = 214990848 * k + 120887360 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 120887360) = 107495424 * k + 60443680 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 60443680) = 53747712 * k + 30221840 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 30221840) = 26873856 * k + 15110920 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15110920) = 13436928 * k + 7555460 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7555460) = 6718464 * k + 3777730 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3777730) = 3359232 * k + 1888865 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1888865) = 5038848 * k + 2833298 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2833298) = 2519424 * k + 1416649 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1416649) = 3779136 * k + 2124974 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2124974) = 1889568 * k + 1062487 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1062487) = 2834352 * k + 1593731 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1593731) = 4251528 * k + 2390597 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2390597) = 6377292 * k + 3585896 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3585896) = 3188646 * k + 1792948 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1792948) = 1594323 * k + 896474 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_18563 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18563 + 32768 * k)) = 1594323 * k + 903188 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18563 + 32768 * k)) - 1) = 1594323 * k + 903188 := by
  constructor
  · have arg_eq : 82 + 576 * (18563 + 32768 * k) = 18874368 * k + 10692370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10692370) = 9437184 * k + 5346185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5346185) = 14155776 * k + 8019278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8019278) = 7077888 * k + 4009639 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4009639) = 10616832 * k + 6014459 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6014459) = 15925248 * k + 9021689 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9021689) = 23887872 * k + 13532534 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13532534) = 11943936 * k + 6766267 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6766267) = 17915904 * k + 10149401 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 10149401) = 26873856 * k + 15224102 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15224102) = 13436928 * k + 7612051 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7612051) = 20155392 * k + 11418077 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11418077) = 30233088 * k + 17127116 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 17127116) = 15116544 * k + 8563558 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8563558) = 7558272 * k + 4281779 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4281779) = 11337408 * k + 6422669 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6422669) = 17006112 * k + 9634004 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 9634004) = 8503056 * k + 4817002 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4817002) = 4251528 * k + 2408501 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2408501) = 6377292 * k + 3612752 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3612752) = 3188646 * k + 1806376 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1806376) = 1594323 * k + 903188 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18563 + 32768 * k)) - 1 = 169869312 * k + 96231329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 96231329) = 254803968 * k + 144346994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 144346994) = 127401984 * k + 72173497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 72173497) = 191102976 * k + 108260246 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 108260246) = 95551488 * k + 54130123 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 54130123) = 143327232 * k + 81195185 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 81195185) = 214990848 * k + 121792778 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 121792778) = 107495424 * k + 60896389 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 60896389) = 161243136 * k + 91344584 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 91344584) = 80621568 * k + 45672292 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 45672292) = 40310784 * k + 22836146 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22836146) = 20155392 * k + 11418073 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11418073) = 30233088 * k + 17127110 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 17127110) = 15116544 * k + 8563555 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8563555) = 22674816 * k + 12845333 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12845333) = 34012224 * k + 19268000 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 19268000) = 17006112 * k + 9634000 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 9634000) = 8503056 * k + 4817000 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4817000) = 4251528 * k + 2408500 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2408500) = 2125764 * k + 1204250 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1204250) = 1062882 * k + 602125 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 602125) = 1594323 * k + 903188 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_18659 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18659 + 32768 * k)) = 1594323 * k + 907859 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18659 + 32768 * k)) - 1) = 1594323 * k + 907859 := by
  constructor
  · have arg_eq : 82 + 576 * (18659 + 32768 * k) = 18874368 * k + 10747666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10747666) = 9437184 * k + 5373833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5373833) = 14155776 * k + 8060750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8060750) = 7077888 * k + 4030375 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4030375) = 10616832 * k + 6045563 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6045563) = 15925248 * k + 9068345 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9068345) = 23887872 * k + 13602518 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13602518) = 11943936 * k + 6801259 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6801259) = 17915904 * k + 10201889 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 10201889) = 26873856 * k + 15302834 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15302834) = 13436928 * k + 7651417 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7651417) = 20155392 * k + 11477126 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11477126) = 10077696 * k + 5738563 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5738563) = 15116544 * k + 8607845 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8607845) = 22674816 * k + 12911768 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 12911768) = 11337408 * k + 6455884 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6455884) = 5668704 * k + 3227942 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3227942) = 2834352 * k + 1613971 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1613971) = 4251528 * k + 2420957 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2420957) = 6377292 * k + 3631436 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3631436) = 3188646 * k + 1815718 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1815718) = 1594323 * k + 907859 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18659 + 32768 * k)) - 1 = 169869312 * k + 96728993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 96728993) = 254803968 * k + 145093490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 145093490) = 127401984 * k + 72546745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 72546745) = 191102976 * k + 108820118 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 108820118) = 95551488 * k + 54410059 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 54410059) = 143327232 * k + 81615089 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 81615089) = 214990848 * k + 122422634 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 122422634) = 107495424 * k + 61211317 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 61211317) = 161243136 * k + 91816976 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 91816976) = 80621568 * k + 45908488 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 45908488) = 40310784 * k + 22954244 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 22954244) = 20155392 * k + 11477122 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11477122) = 10077696 * k + 5738561 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5738561) = 15116544 * k + 8607842 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8607842) = 7558272 * k + 4303921 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4303921) = 11337408 * k + 6455882 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6455882) = 5668704 * k + 3227941 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3227941) = 8503056 * k + 4841912 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 4841912) = 4251528 * k + 2420956 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2420956) = 2125764 * k + 1210478 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1210478) = 1062882 * k + 605239 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 605239) = 1594323 * k + 907859 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21E
