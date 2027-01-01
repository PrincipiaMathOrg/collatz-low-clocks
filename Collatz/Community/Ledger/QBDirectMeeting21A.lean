import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, A: new classes mod 32768

lean-e, 2026-12-16. Shard A of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21A

open CollatzConjecture.QBDirectMeeting

theorem meet21_147 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (147 + 32768 * k)) = 531441 * k + 2387 ∧
    shortcutStep^[21] (9 * (82 + 576 * (147 + 32768 * k)) - 1) = 531441 * k + 2387 := by
  constructor
  · have arg_eq : 82 + 576 * (147 + 32768 * k) = 18874368 * k + 84754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 84754) = 9437184 * k + 42377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 42377) = 14155776 * k + 63566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 63566) = 7077888 * k + 31783 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 31783) = 10616832 * k + 47675 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 47675) = 15925248 * k + 71513 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 71513) = 23887872 * k + 107270 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 107270) = 11943936 * k + 53635 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 53635) = 17915904 * k + 80453 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 80453) = 26873856 * k + 120680 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 120680) = 13436928 * k + 60340 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 60340) = 6718464 * k + 30170 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 30170) = 3359232 * k + 15085 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 15085) = 5038848 * k + 22628 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 22628) = 2519424 * k + 11314 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 11314) = 1259712 * k + 5657 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 5657) = 1889568 * k + 8486 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 8486) = 944784 * k + 4243 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 4243) = 1417176 * k + 6365 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 6365) = 2125764 * k + 9548 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 9548) = 1062882 * k + 4774 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 4774) = 531441 * k + 2387 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (147 + 32768 * k)) - 1 = 169869312 * k + 762785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 762785) = 254803968 * k + 1144178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 1144178) = 127401984 * k + 572089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 572089) = 191102976 * k + 858134 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 858134) = 95551488 * k + 429067 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 429067) = 143327232 * k + 643601 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 643601) = 214990848 * k + 965402 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 965402) = 107495424 * k + 482701 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 482701) = 161243136 * k + 724052 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 724052) = 80621568 * k + 362026 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 362026) = 40310784 * k + 181013 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 181013) = 60466176 * k + 271520 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 271520) = 30233088 * k + 135760 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 135760) = 15116544 * k + 67880 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 67880) = 7558272 * k + 33940 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 33940) = 3779136 * k + 16970 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 16970) = 1889568 * k + 8485 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 8485) = 2834352 * k + 12728 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 12728) = 1417176 * k + 6364 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 6364) = 708588 * k + 3182 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 3182) = 354294 * k + 1591 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 1591) = 531441 * k + 2387 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_417 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (417 + 32768 * k)) = 1594323 * k + 20297 ∧
    shortcutStep^[21] (9 * (82 + 576 * (417 + 32768 * k)) - 1) = 1594323 * k + 20297 := by
  constructor
  · have arg_eq : 82 + 576 * (417 + 32768 * k) = 18874368 * k + 240274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 240274) = 9437184 * k + 120137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 120137) = 14155776 * k + 180206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 180206) = 7077888 * k + 90103 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 90103) = 10616832 * k + 135155 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 135155) = 15925248 * k + 202733 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 202733) = 23887872 * k + 304100 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 304100) = 11943936 * k + 152050 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 152050) = 5971968 * k + 76025 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 76025) = 8957952 * k + 114038 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 114038) = 4478976 * k + 57019 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 57019) = 6718464 * k + 85529 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 85529) = 10077696 * k + 128294 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 128294) = 5038848 * k + 64147 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 64147) = 7558272 * k + 96221 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 96221) = 11337408 * k + 144332 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 144332) = 5668704 * k + 72166 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 72166) = 2834352 * k + 36083 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 36083) = 4251528 * k + 54125 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 54125) = 6377292 * k + 81188 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 81188) = 3188646 * k + 40594 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 40594) = 1594323 * k + 20297 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (417 + 32768 * k)) - 1 = 169869312 * k + 2162465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 2162465) = 254803968 * k + 3243698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 3243698) = 127401984 * k + 1621849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 1621849) = 191102976 * k + 2432774 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 2432774) = 95551488 * k + 1216387 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 1216387) = 143327232 * k + 1824581 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 1824581) = 214990848 * k + 2736872 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 2736872) = 107495424 * k + 1368436 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 1368436) = 53747712 * k + 684218 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 684218) = 26873856 * k + 342109 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 342109) = 40310784 * k + 513164 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 513164) = 20155392 * k + 256582 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 256582) = 10077696 * k + 128291 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 128291) = 15116544 * k + 192437 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 192437) = 22674816 * k + 288656 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 288656) = 11337408 * k + 144328 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 144328) = 5668704 * k + 72164 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 72164) = 2834352 * k + 36082 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 36082) = 1417176 * k + 18041 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 18041) = 2125764 * k + 27062 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 27062) = 1062882 * k + 13531 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 13531) = 1594323 * k + 20297 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_491 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (491 + 32768 * k)) = 1594323 * k + 23897 ∧
    shortcutStep^[21] (9 * (82 + 576 * (491 + 32768 * k)) - 1) = 1594323 * k + 23897 := by
  constructor
  · have arg_eq : 82 + 576 * (491 + 32768 * k) = 18874368 * k + 282898 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 282898) = 9437184 * k + 141449 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 141449) = 14155776 * k + 212174 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 212174) = 7077888 * k + 106087 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 106087) = 10616832 * k + 159131 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 159131) = 15925248 * k + 238697 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 238697) = 23887872 * k + 358046 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 358046) = 11943936 * k + 179023 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 179023) = 17915904 * k + 268535 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 268535) = 26873856 * k + 402803 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 402803) = 40310784 * k + 604205 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 604205) = 60466176 * k + 906308 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 906308) = 30233088 * k + 453154 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 453154) = 15116544 * k + 226577 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 226577) = 22674816 * k + 339866 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 339866) = 11337408 * k + 169933 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 169933) = 17006112 * k + 254900 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 254900) = 8503056 * k + 127450 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 127450) = 4251528 * k + 63725 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 63725) = 6377292 * k + 95588 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 95588) = 3188646 * k + 47794 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 47794) = 1594323 * k + 23897 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (491 + 32768 * k)) - 1 = 169869312 * k + 2546081 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 2546081) = 254803968 * k + 3819122 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 3819122) = 127401984 * k + 1909561 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 1909561) = 191102976 * k + 2864342 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 2864342) = 95551488 * k + 1432171 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 1432171) = 143327232 * k + 2148257 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 2148257) = 214990848 * k + 3222386 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 3222386) = 107495424 * k + 1611193 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 1611193) = 161243136 * k + 2416790 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 2416790) = 80621568 * k + 1208395 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 1208395) = 120932352 * k + 1812593 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 1812593) = 181398528 * k + 2718890 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 2718890) = 90699264 * k + 1359445 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 1359445) = 136048896 * k + 2039168 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 2039168) = 68024448 * k + 1019584 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 1019584) = 34012224 * k + 509792 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 509792) = 17006112 * k + 254896 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 254896) = 8503056 * k + 127448 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 127448) = 4251528 * k + 63724 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 63724) = 2125764 * k + 31862 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 31862) = 1062882 * k + 15931 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 15931) = 1594323 * k + 23897 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_752 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (752 + 32768 * k)) = 1594323 * k + 36596 ∧
    shortcutStep^[21] (9 * (82 + 576 * (752 + 32768 * k)) - 1) = 1594323 * k + 36596 := by
  constructor
  · have arg_eq : 82 + 576 * (752 + 32768 * k) = 18874368 * k + 433234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 433234) = 9437184 * k + 216617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 216617) = 14155776 * k + 324926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 324926) = 7077888 * k + 162463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 162463) = 10616832 * k + 243695 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 243695) = 15925248 * k + 365543 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 365543) = 23887872 * k + 548315 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 548315) = 35831808 * k + 822473 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 822473) = 53747712 * k + 1233710 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 1233710) = 26873856 * k + 616855 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 616855) = 40310784 * k + 925283 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 925283) = 60466176 * k + 1387925 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 1387925) = 90699264 * k + 2081888 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 2081888) = 45349632 * k + 1040944 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 1040944) = 22674816 * k + 520472 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 520472) = 11337408 * k + 260236 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 260236) = 5668704 * k + 130118 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 130118) = 2834352 * k + 65059 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 65059) = 4251528 * k + 97589 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 97589) = 6377292 * k + 146384 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 146384) = 3188646 * k + 73192 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 73192) = 1594323 * k + 36596 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (752 + 32768 * k)) - 1 = 169869312 * k + 3899105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 3899105) = 254803968 * k + 5848658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 5848658) = 127401984 * k + 2924329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 2924329) = 191102976 * k + 4386494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 4386494) = 95551488 * k + 2193247 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 2193247) = 143327232 * k + 3289871 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 3289871) = 214990848 * k + 4934807 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 4934807) = 322486272 * k + 7402211 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 7402211) = 483729408 * k + 11103317 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 11103317) = 725594112 * k + 16654976 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (725594112 * k + 16654976) = 362797056 * k + 8327488 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 8327488) = 181398528 * k + 4163744 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 4163744) = 90699264 * k + 2081872 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 2081872) = 45349632 * k + 1040936 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 1040936) = 22674816 * k + 520468 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 520468) = 11337408 * k + 260234 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 260234) = 5668704 * k + 130117 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 130117) = 8503056 * k + 195176 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 195176) = 4251528 * k + 97588 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 97588) = 2125764 * k + 48794 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 48794) = 1062882 * k + 24397 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 24397) = 1594323 * k + 36596 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_801 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (801 + 32768 * k)) = 1594323 * k + 38981 ∧
    shortcutStep^[21] (9 * (82 + 576 * (801 + 32768 * k)) - 1) = 1594323 * k + 38981 := by
  constructor
  · have arg_eq : 82 + 576 * (801 + 32768 * k) = 18874368 * k + 461458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 461458) = 9437184 * k + 230729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 230729) = 14155776 * k + 346094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 346094) = 7077888 * k + 173047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 173047) = 10616832 * k + 259571 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 259571) = 15925248 * k + 389357 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 389357) = 23887872 * k + 584036 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 584036) = 11943936 * k + 292018 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 292018) = 5971968 * k + 146009 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 146009) = 8957952 * k + 219014 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 219014) = 4478976 * k + 109507 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 109507) = 6718464 * k + 164261 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 164261) = 10077696 * k + 246392 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 246392) = 5038848 * k + 123196 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 123196) = 2519424 * k + 61598 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 61598) = 1259712 * k + 30799 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 30799) = 1889568 * k + 46199 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 46199) = 2834352 * k + 69299 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 69299) = 4251528 * k + 103949 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 103949) = 6377292 * k + 155924 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 155924) = 3188646 * k + 77962 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 77962) = 1594323 * k + 38981 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (801 + 32768 * k)) - 1 = 169869312 * k + 4153121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 4153121) = 254803968 * k + 6229682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 6229682) = 127401984 * k + 3114841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 3114841) = 191102976 * k + 4672262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 4672262) = 95551488 * k + 2336131 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 2336131) = 143327232 * k + 3504197 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 3504197) = 214990848 * k + 5256296 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 5256296) = 107495424 * k + 2628148 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 2628148) = 53747712 * k + 1314074 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 1314074) = 26873856 * k + 657037 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 657037) = 40310784 * k + 985556 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 985556) = 20155392 * k + 492778 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 492778) = 10077696 * k + 246389 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 246389) = 15116544 * k + 369584 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 369584) = 7558272 * k + 184792 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 184792) = 3779136 * k + 92396 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 92396) = 1889568 * k + 46198 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 46198) = 944784 * k + 23099 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 23099) = 1417176 * k + 34649 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 34649) = 2125764 * k + 51974 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 51974) = 1062882 * k + 25987 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 25987) = 1594323 * k + 38981 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1343 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (1343 + 32768 * k)) = 1594323 * k + 65351 ∧
    shortcutStep^[21] (9 * (82 + 576 * (1343 + 32768 * k)) - 1) = 1594323 * k + 65351 := by
  constructor
  · have arg_eq : 82 + 576 * (1343 + 32768 * k) = 18874368 * k + 773650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 773650) = 9437184 * k + 386825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 386825) = 14155776 * k + 580238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 580238) = 7077888 * k + 290119 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 290119) = 10616832 * k + 435179 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 435179) = 15925248 * k + 652769 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 652769) = 23887872 * k + 979154 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 979154) = 11943936 * k + 489577 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 489577) = 17915904 * k + 734366 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 734366) = 8957952 * k + 367183 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 367183) = 13436928 * k + 550775 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 550775) = 20155392 * k + 826163 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 826163) = 30233088 * k + 1239245 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 1239245) = 45349632 * k + 1858868 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 1858868) = 22674816 * k + 929434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 929434) = 11337408 * k + 464717 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 464717) = 17006112 * k + 697076 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 697076) = 8503056 * k + 348538 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 348538) = 4251528 * k + 174269 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 174269) = 6377292 * k + 261404 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 261404) = 3188646 * k + 130702 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 130702) = 1594323 * k + 65351 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (1343 + 32768 * k)) - 1 = 169869312 * k + 6962849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 6962849) = 254803968 * k + 10444274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 10444274) = 127401984 * k + 5222137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 5222137) = 191102976 * k + 7833206 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 7833206) = 95551488 * k + 3916603 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 3916603) = 143327232 * k + 5874905 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 5874905) = 214990848 * k + 8812358 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 8812358) = 107495424 * k + 4406179 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 4406179) = 161243136 * k + 6609269 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 6609269) = 241864704 * k + 9913904 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 9913904) = 120932352 * k + 4956952 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 4956952) = 60466176 * k + 2478476 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 2478476) = 30233088 * k + 1239238 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 1239238) = 15116544 * k + 619619 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 619619) = 22674816 * k + 929429 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 929429) = 34012224 * k + 1394144 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 1394144) = 17006112 * k + 697072 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 697072) = 8503056 * k + 348536 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 348536) = 4251528 * k + 174268 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 174268) = 2125764 * k + 87134 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 87134) = 1062882 * k + 43567 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 43567) = 1594323 * k + 65351 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1375 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (1375 + 32768 * k)) = 1594323 * k + 66908 ∧
    shortcutStep^[21] (9 * (82 + 576 * (1375 + 32768 * k)) - 1) = 1594323 * k + 66908 := by
  constructor
  · have arg_eq : 82 + 576 * (1375 + 32768 * k) = 18874368 * k + 792082 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 792082) = 9437184 * k + 396041 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 396041) = 14155776 * k + 594062 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 594062) = 7077888 * k + 297031 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 297031) = 10616832 * k + 445547 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 445547) = 15925248 * k + 668321 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 668321) = 23887872 * k + 1002482 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 1002482) = 11943936 * k + 501241 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 501241) = 17915904 * k + 751862 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 751862) = 8957952 * k + 375931 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 375931) = 13436928 * k + 563897 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 563897) = 20155392 * k + 845846 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 845846) = 10077696 * k + 422923 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 422923) = 15116544 * k + 634385 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 634385) = 22674816 * k + 951578 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 951578) = 11337408 * k + 475789 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 475789) = 17006112 * k + 713684 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 713684) = 8503056 * k + 356842 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 356842) = 4251528 * k + 178421 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 178421) = 6377292 * k + 267632 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 267632) = 3188646 * k + 133816 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 133816) = 1594323 * k + 66908 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (1375 + 32768 * k)) - 1 = 169869312 * k + 7128737 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 7128737) = 254803968 * k + 10693106 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 10693106) = 127401984 * k + 5346553 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 5346553) = 191102976 * k + 8019830 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 8019830) = 95551488 * k + 4009915 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 4009915) = 143327232 * k + 6014873 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 6014873) = 214990848 * k + 9022310 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 9022310) = 107495424 * k + 4511155 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 4511155) = 161243136 * k + 6766733 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 6766733) = 241864704 * k + 10150100 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 10150100) = 120932352 * k + 5075050 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 5075050) = 60466176 * k + 2537525 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 2537525) = 90699264 * k + 3806288 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 3806288) = 45349632 * k + 1903144 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 1903144) = 22674816 * k + 951572 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 951572) = 11337408 * k + 475786 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 475786) = 5668704 * k + 237893 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 237893) = 8503056 * k + 356840 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 356840) = 4251528 * k + 178420 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 178420) = 2125764 * k + 89210 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 89210) = 1062882 * k + 44605 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 44605) = 1594323 * k + 66908 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2051 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (2051 + 32768 * k)) = 4782969 * k + 299396 ∧
    shortcutStep^[21] (9 * (82 + 576 * (2051 + 32768 * k)) - 1) = 4782969 * k + 299396 := by
  constructor
  · have arg_eq : 82 + 576 * (2051 + 32768 * k) = 18874368 * k + 1181458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1181458) = 9437184 * k + 590729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 590729) = 14155776 * k + 886094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 886094) = 7077888 * k + 443047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 443047) = 10616832 * k + 664571 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 664571) = 15925248 * k + 996857 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 996857) = 23887872 * k + 1495286 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 1495286) = 11943936 * k + 747643 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 747643) = 17915904 * k + 1121465 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 1121465) = 26873856 * k + 1682198 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 1682198) = 13436928 * k + 841099 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 841099) = 20155392 * k + 1261649 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1261649) = 30233088 * k + 1892474 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 1892474) = 15116544 * k + 946237 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 946237) = 22674816 * k + 1419356 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 1419356) = 11337408 * k + 709678 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 709678) = 5668704 * k + 354839 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 354839) = 8503056 * k + 532259 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 532259) = 12754584 * k + 798389 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 798389) = 19131876 * k + 1197584 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 1197584) = 9565938 * k + 598792 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 598792) = 4782969 * k + 299396 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (2051 + 32768 * k)) - 1 = 169869312 * k + 10633121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 10633121) = 254803968 * k + 15949682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 15949682) = 127401984 * k + 7974841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 7974841) = 191102976 * k + 11962262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 11962262) = 95551488 * k + 5981131 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 5981131) = 143327232 * k + 8971697 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 8971697) = 214990848 * k + 13457546 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 13457546) = 107495424 * k + 6728773 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 6728773) = 161243136 * k + 10093160 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 10093160) = 80621568 * k + 5046580 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 5046580) = 40310784 * k + 2523290 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 2523290) = 20155392 * k + 1261645 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1261645) = 30233088 * k + 1892468 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 1892468) = 15116544 * k + 946234 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 946234) = 7558272 * k + 473117 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 473117) = 11337408 * k + 709676 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 709676) = 5668704 * k + 354838 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 354838) = 2834352 * k + 177419 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 177419) = 4251528 * k + 266129 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 266129) = 6377292 * k + 399194 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 399194) = 3188646 * k + 199597 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 199597) = 4782969 * k + 299396 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2239 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (2239 + 32768 * k)) = 4782969 * k + 326837 ∧
    shortcutStep^[21] (9 * (82 + 576 * (2239 + 32768 * k)) - 1) = 4782969 * k + 326837 := by
  constructor
  · have arg_eq : 82 + 576 * (2239 + 32768 * k) = 18874368 * k + 1289746 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1289746) = 9437184 * k + 644873 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 644873) = 14155776 * k + 967310 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 967310) = 7077888 * k + 483655 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 483655) = 10616832 * k + 725483 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 725483) = 15925248 * k + 1088225 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1088225) = 23887872 * k + 1632338 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 1632338) = 11943936 * k + 816169 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 816169) = 17915904 * k + 1224254 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 1224254) = 8957952 * k + 612127 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 612127) = 13436928 * k + 918191 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 918191) = 20155392 * k + 1377287 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1377287) = 30233088 * k + 2065931 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 2065931) = 45349632 * k + 3098897 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 3098897) = 68024448 * k + 4648346 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 4648346) = 34012224 * k + 2324173 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 2324173) = 51018336 * k + 3486260 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 3486260) = 25509168 * k + 1743130 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 1743130) = 12754584 * k + 871565 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 871565) = 19131876 * k + 1307348 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 1307348) = 9565938 * k + 653674 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 653674) = 4782969 * k + 326837 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (2239 + 32768 * k)) - 1 = 169869312 * k + 11607713 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 11607713) = 254803968 * k + 17411570 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 17411570) = 127401984 * k + 8705785 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 8705785) = 191102976 * k + 13058678 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 13058678) = 95551488 * k + 6529339 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 6529339) = 143327232 * k + 9794009 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 9794009) = 214990848 * k + 14691014 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 14691014) = 107495424 * k + 7345507 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 7345507) = 161243136 * k + 11018261 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 11018261) = 241864704 * k + 16527392 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 16527392) = 120932352 * k + 8263696 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 8263696) = 60466176 * k + 4131848 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 4131848) = 30233088 * k + 2065924 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 2065924) = 15116544 * k + 1032962 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1032962) = 7558272 * k + 516481 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 516481) = 11337408 * k + 774722 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 774722) = 5668704 * k + 387361 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 387361) = 8503056 * k + 581042 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 581042) = 4251528 * k + 290521 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 290521) = 6377292 * k + 435782 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 435782) = 3188646 * k + 217891 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 217891) = 4782969 * k + 326837 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2340 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (2340 + 32768 * k)) = 4782969 * k + 341579 ∧
    shortcutStep^[21] (9 * (82 + 576 * (2340 + 32768 * k)) - 1) = 4782969 * k + 341579 := by
  constructor
  · have arg_eq : 82 + 576 * (2340 + 32768 * k) = 18874368 * k + 1347922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1347922) = 9437184 * k + 673961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 673961) = 14155776 * k + 1010942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1010942) = 7077888 * k + 505471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 505471) = 10616832 * k + 758207 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 758207) = 15925248 * k + 1137311 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1137311) = 23887872 * k + 1705967 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 1705967) = 35831808 * k + 2558951 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 2558951) = 53747712 * k + 3838427 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 3838427) = 80621568 * k + 5757641 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 5757641) = 120932352 * k + 8636462 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 8636462) = 60466176 * k + 4318231 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 4318231) = 90699264 * k + 6477347 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 6477347) = 136048896 * k + 9716021 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 9716021) = 204073344 * k + 14574032 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (204073344 * k + 14574032) = 102036672 * k + 7287016 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (102036672 * k + 7287016) = 51018336 * k + 3643508 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 3643508) = 25509168 * k + 1821754 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 1821754) = 12754584 * k + 910877 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 910877) = 19131876 * k + 1366316 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 1366316) = 9565938 * k + 683158 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 683158) = 4782969 * k + 341579 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (2340 + 32768 * k)) - 1 = 169869312 * k + 12131297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 12131297) = 254803968 * k + 18196946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 18196946) = 127401984 * k + 9098473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 9098473) = 191102976 * k + 13647710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 13647710) = 95551488 * k + 6823855 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 6823855) = 143327232 * k + 10235783 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 10235783) = 214990848 * k + 15353675 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 15353675) = 322486272 * k + 23030513 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 23030513) = 483729408 * k + 34545770 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 34545770) = 241864704 * k + 17272885 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 17272885) = 362797056 * k + 25909328 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 25909328) = 181398528 * k + 12954664 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 12954664) = 90699264 * k + 6477332 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 6477332) = 45349632 * k + 3238666 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 3238666) = 22674816 * k + 1619333 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 1619333) = 34012224 * k + 2429000 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 2429000) = 17006112 * k + 1214500 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1214500) = 8503056 * k + 607250 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 607250) = 4251528 * k + 303625 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 303625) = 6377292 * k + 455438 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 455438) = 3188646 * k + 227719 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 227719) = 4782969 * k + 341579 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2569 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (2569 + 32768 * k)) = 1594323 * k + 125003 ∧
    shortcutStep^[21] (9 * (82 + 576 * (2569 + 32768 * k)) - 1) = 1594323 * k + 125003 := by
  constructor
  · have arg_eq : 82 + 576 * (2569 + 32768 * k) = 18874368 * k + 1479826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1479826) = 9437184 * k + 739913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 739913) = 14155776 * k + 1109870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1109870) = 7077888 * k + 554935 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 554935) = 10616832 * k + 832403 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 832403) = 15925248 * k + 1248605 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1248605) = 23887872 * k + 1872908 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 1872908) = 11943936 * k + 936454 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 936454) = 5971968 * k + 468227 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 468227) = 8957952 * k + 702341 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 702341) = 13436928 * k + 1053512 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 1053512) = 6718464 * k + 526756 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 526756) = 3359232 * k + 263378 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 263378) = 1679616 * k + 131689 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 131689) = 2519424 * k + 197534 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 197534) = 1259712 * k + 98767 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 98767) = 1889568 * k + 148151 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 148151) = 2834352 * k + 222227 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 222227) = 4251528 * k + 333341 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 333341) = 6377292 * k + 500012 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 500012) = 3188646 * k + 250006 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 250006) = 1594323 * k + 125003 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (2569 + 32768 * k)) - 1 = 169869312 * k + 13318433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 13318433) = 254803968 * k + 19977650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 19977650) = 127401984 * k + 9988825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 9988825) = 191102976 * k + 14983238 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 14983238) = 95551488 * k + 7491619 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 7491619) = 143327232 * k + 11237429 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 11237429) = 214990848 * k + 16856144 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 16856144) = 107495424 * k + 8428072 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 8428072) = 53747712 * k + 4214036 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 4214036) = 26873856 * k + 2107018 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 2107018) = 13436928 * k + 1053509 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 1053509) = 20155392 * k + 1580264 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1580264) = 10077696 * k + 790132 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 790132) = 5038848 * k + 395066 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 395066) = 2519424 * k + 197533 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 197533) = 3779136 * k + 296300 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 296300) = 1889568 * k + 148150 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 148150) = 944784 * k + 74075 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 74075) = 1417176 * k + 111113 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 111113) = 2125764 * k + 166670 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 166670) = 1062882 * k + 83335 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 83335) = 1594323 * k + 125003 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3148 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (3148 + 32768 * k)) = 1594323 * k + 153173 ∧
    shortcutStep^[21] (9 * (82 + 576 * (3148 + 32768 * k)) - 1) = 1594323 * k + 153173 := by
  constructor
  · have arg_eq : 82 + 576 * (3148 + 32768 * k) = 18874368 * k + 1813330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1813330) = 9437184 * k + 906665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 906665) = 14155776 * k + 1359998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1359998) = 7077888 * k + 679999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 679999) = 10616832 * k + 1019999 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1019999) = 15925248 * k + 1529999 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1529999) = 23887872 * k + 2294999 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2294999) = 35831808 * k + 3442499 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 3442499) = 53747712 * k + 5163749 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 5163749) = 80621568 * k + 7745624 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 7745624) = 40310784 * k + 3872812 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 3872812) = 20155392 * k + 1936406 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1936406) = 10077696 * k + 968203 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 968203) = 15116544 * k + 1452305 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1452305) = 22674816 * k + 2178458 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2178458) = 11337408 * k + 1089229 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1089229) = 17006112 * k + 1633844 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1633844) = 8503056 * k + 816922 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 816922) = 4251528 * k + 408461 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 408461) = 6377292 * k + 612692 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 612692) = 3188646 * k + 306346 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 306346) = 1594323 * k + 153173 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (3148 + 32768 * k)) - 1 = 169869312 * k + 16319969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 16319969) = 254803968 * k + 24479954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 24479954) = 127401984 * k + 12239977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 12239977) = 191102976 * k + 18359966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 18359966) = 95551488 * k + 9179983 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 9179983) = 143327232 * k + 13769975 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 13769975) = 214990848 * k + 20654963 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 20654963) = 322486272 * k + 30982445 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 30982445) = 483729408 * k + 46473668 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 46473668) = 241864704 * k + 23236834 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 23236834) = 120932352 * k + 11618417 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 11618417) = 181398528 * k + 17427626 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 17427626) = 90699264 * k + 8713813 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 8713813) = 136048896 * k + 13070720 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 13070720) = 68024448 * k + 6535360 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 6535360) = 34012224 * k + 3267680 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 3267680) = 17006112 * k + 1633840 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1633840) = 8503056 * k + 816920 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 816920) = 4251528 * k + 408460 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 408460) = 2125764 * k + 204230 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 204230) = 1062882 * k + 102115 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 102115) = 1594323 * k + 153173 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3212 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (3212 + 32768 * k)) = 1594323 * k + 156287 ∧
    shortcutStep^[21] (9 * (82 + 576 * (3212 + 32768 * k)) - 1) = 1594323 * k + 156287 := by
  constructor
  · have arg_eq : 82 + 576 * (3212 + 32768 * k) = 18874368 * k + 1850194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1850194) = 9437184 * k + 925097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 925097) = 14155776 * k + 1387646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1387646) = 7077888 * k + 693823 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 693823) = 10616832 * k + 1040735 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1040735) = 15925248 * k + 1561103 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1561103) = 23887872 * k + 2341655 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2341655) = 35831808 * k + 3512483 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 3512483) = 53747712 * k + 5268725 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 5268725) = 80621568 * k + 7903088 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 7903088) = 40310784 * k + 3951544 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 3951544) = 20155392 * k + 1975772 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 1975772) = 10077696 * k + 987886 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 987886) = 5038848 * k + 493943 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 493943) = 7558272 * k + 740915 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 740915) = 11337408 * k + 1111373 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1111373) = 17006112 * k + 1667060 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1667060) = 8503056 * k + 833530 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 833530) = 4251528 * k + 416765 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 416765) = 6377292 * k + 625148 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 625148) = 3188646 * k + 312574 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 312574) = 1594323 * k + 156287 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (3212 + 32768 * k)) - 1 = 169869312 * k + 16651745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 16651745) = 254803968 * k + 24977618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 24977618) = 127401984 * k + 12488809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 12488809) = 191102976 * k + 18733214 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 18733214) = 95551488 * k + 9366607 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 9366607) = 143327232 * k + 14049911 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 14049911) = 214990848 * k + 21074867 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 21074867) = 322486272 * k + 31612301 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 31612301) = 483729408 * k + 47418452 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 47418452) = 241864704 * k + 23709226 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 23709226) = 120932352 * k + 11854613 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 11854613) = 181398528 * k + 17781920 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 17781920) = 90699264 * k + 8890960 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 8890960) = 45349632 * k + 4445480 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 4445480) = 22674816 * k + 2222740 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2222740) = 11337408 * k + 1111370 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1111370) = 5668704 * k + 555685 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 555685) = 8503056 * k + 833528 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 833528) = 4251528 * k + 416764 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 416764) = 2125764 * k + 208382 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 208382) = 1062882 * k + 104191 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 104191) = 1594323 * k + 156287 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3803 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (3803 + 32768 * k)) = 1594323 * k + 185042 ∧
    shortcutStep^[21] (9 * (82 + 576 * (3803 + 32768 * k)) - 1) = 1594323 * k + 185042 := by
  constructor
  · have arg_eq : 82 + 576 * (3803 + 32768 * k) = 18874368 * k + 2190610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2190610) = 9437184 * k + 1095305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1095305) = 14155776 * k + 1642958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1642958) = 7077888 * k + 821479 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 821479) = 10616832 * k + 1232219 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1232219) = 15925248 * k + 1848329 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1848329) = 23887872 * k + 2772494 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2772494) = 11943936 * k + 1386247 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1386247) = 17915904 * k + 2079371 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 2079371) = 26873856 * k + 3119057 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 3119057) = 40310784 * k + 4678586 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 4678586) = 20155392 * k + 2339293 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 2339293) = 30233088 * k + 3508940 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 3508940) = 15116544 * k + 1754470 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1754470) = 7558272 * k + 877235 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 877235) = 11337408 * k + 1315853 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1315853) = 17006112 * k + 1973780 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1973780) = 8503056 * k + 986890 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 986890) = 4251528 * k + 493445 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 493445) = 6377292 * k + 740168 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 740168) = 3188646 * k + 370084 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 370084) = 1594323 * k + 185042 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (3803 + 32768 * k)) - 1 = 169869312 * k + 19715489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 19715489) = 254803968 * k + 29573234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 29573234) = 127401984 * k + 14786617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 14786617) = 191102976 * k + 22179926 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 22179926) = 95551488 * k + 11089963 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 11089963) = 143327232 * k + 16634945 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 16634945) = 214990848 * k + 24952418 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 24952418) = 107495424 * k + 12476209 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 12476209) = 161243136 * k + 18714314 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 18714314) = 80621568 * k + 9357157 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 9357157) = 120932352 * k + 14035736 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 14035736) = 60466176 * k + 7017868 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 7017868) = 30233088 * k + 3508934 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 3508934) = 15116544 * k + 1754467 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1754467) = 22674816 * k + 2631701 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2631701) = 34012224 * k + 3947552 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 3947552) = 17006112 * k + 1973776 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 1973776) = 8503056 * k + 986888 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 986888) = 4251528 * k + 493444 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 493444) = 2125764 * k + 246722 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 246722) = 1062882 * k + 123361 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 123361) = 1594323 * k + 185042 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_3824 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (3824 + 32768 * k)) = 4782969 * k + 558191 ∧
    shortcutStep^[21] (9 * (82 + 576 * (3824 + 32768 * k)) - 1) = 4782969 * k + 558191 := by
  constructor
  · have arg_eq : 82 + 576 * (3824 + 32768 * k) = 18874368 * k + 2202706 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2202706) = 9437184 * k + 1101353 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1101353) = 14155776 * k + 1652030 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1652030) = 7077888 * k + 826015 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 826015) = 10616832 * k + 1239023 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1239023) = 15925248 * k + 1858535 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1858535) = 23887872 * k + 2787803 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2787803) = 35831808 * k + 4181705 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 4181705) = 53747712 * k + 6272558 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 6272558) = 26873856 * k + 3136279 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 3136279) = 40310784 * k + 4704419 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 4704419) = 60466176 * k + 7056629 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 7056629) = 90699264 * k + 10584944 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 10584944) = 45349632 * k + 5292472 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 5292472) = 22674816 * k + 2646236 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2646236) = 11337408 * k + 1323118 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1323118) = 5668704 * k + 661559 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 661559) = 8503056 * k + 992339 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 992339) = 12754584 * k + 1488509 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 1488509) = 19131876 * k + 2232764 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 2232764) = 9565938 * k + 1116382 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1116382) = 4782969 * k + 558191 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (3824 + 32768 * k)) - 1 = 169869312 * k + 19824353 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 19824353) = 254803968 * k + 29736530 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 29736530) = 127401984 * k + 14868265 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 14868265) = 191102976 * k + 22302398 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 22302398) = 95551488 * k + 11151199 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 11151199) = 143327232 * k + 16726799 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 16726799) = 214990848 * k + 25090199 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 25090199) = 322486272 * k + 37635299 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 37635299) = 483729408 * k + 56452949 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 56452949) = 725594112 * k + 84679424 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (725594112 * k + 84679424) = 362797056 * k + 42339712 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 42339712) = 181398528 * k + 21169856 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 21169856) = 90699264 * k + 10584928 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 10584928) = 45349632 * k + 5292464 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 5292464) = 22674816 * k + 2646232 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2646232) = 11337408 * k + 1323116 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1323116) = 5668704 * k + 661558 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 661558) = 2834352 * k + 330779 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 330779) = 4251528 * k + 496169 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 496169) = 6377292 * k + 744254 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 744254) = 3188646 * k + 372127 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 372127) = 4782969 * k + 558191 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21A
