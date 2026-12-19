import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, D: new classes mod 32768

lean-e, 2026-12-16. Shard D of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21D

open CollatzConjecture.QBDirectMeeting

theorem meet21_11929 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11929 + 32768 * k)) = 1594323 * k + 580412 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11929 + 32768 * k)) - 1) = 1594323 * k + 580412 := by
  constructor
  · have arg_eq : 82 + 576 * (11929 + 32768 * k) = 18874368 * k + 6871186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6871186) = 9437184 * k + 3435593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3435593) = 14155776 * k + 5153390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5153390) = 7077888 * k + 2576695 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2576695) = 10616832 * k + 3865043 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3865043) = 15925248 * k + 5797565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5797565) = 23887872 * k + 8696348 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8696348) = 11943936 * k + 4348174 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4348174) = 5971968 * k + 2174087 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2174087) = 8957952 * k + 3261131 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 3261131) = 13436928 * k + 4891697 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4891697) = 20155392 * k + 7337546 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7337546) = 10077696 * k + 3668773 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3668773) = 15116544 * k + 5503160 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5503160) = 7558272 * k + 2751580 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2751580) = 3779136 * k + 1375790 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1375790) = 1889568 * k + 687895 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 687895) = 2834352 * k + 1031843 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1031843) = 4251528 * k + 1547765 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1547765) = 6377292 * k + 2321648 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2321648) = 3188646 * k + 1160824 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1160824) = 1594323 * k + 580412 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11929 + 32768 * k)) - 1 = 169869312 * k + 61840673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 61840673) = 254803968 * k + 92761010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 92761010) = 127401984 * k + 46380505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 46380505) = 191102976 * k + 69570758 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 69570758) = 95551488 * k + 34785379 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 34785379) = 143327232 * k + 52178069 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 52178069) = 214990848 * k + 78267104 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 78267104) = 107495424 * k + 39133552 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 39133552) = 53747712 * k + 19566776 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 19566776) = 26873856 * k + 9783388 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9783388) = 13436928 * k + 4891694 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4891694) = 6718464 * k + 2445847 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2445847) = 10077696 * k + 3668771 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3668771) = 15116544 * k + 5503157 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5503157) = 22674816 * k + 8254736 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8254736) = 11337408 * k + 4127368 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4127368) = 5668704 * k + 2063684 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2063684) = 2834352 * k + 1031842 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1031842) = 1417176 * k + 515921 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 515921) = 2125764 * k + 773882 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 773882) = 1062882 * k + 386941 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 386941) = 1594323 * k + 580412 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_12030 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (12030 + 32768 * k)) = 1594323 * k + 585326 ∧
    shortcutStep^[21] (9 * (82 + 576 * (12030 + 32768 * k)) - 1) = 1594323 * k + 585326 := by
  constructor
  · have arg_eq : 82 + 576 * (12030 + 32768 * k) = 18874368 * k + 6929362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6929362) = 9437184 * k + 3464681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3464681) = 14155776 * k + 5197022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5197022) = 7077888 * k + 2598511 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2598511) = 10616832 * k + 3897767 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3897767) = 15925248 * k + 5846651 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5846651) = 23887872 * k + 8769977 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8769977) = 35831808 * k + 13154966 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 13154966) = 17915904 * k + 6577483 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 6577483) = 26873856 * k + 9866225 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9866225) = 40310784 * k + 14799338 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14799338) = 20155392 * k + 7399669 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7399669) = 30233088 * k + 11099504 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11099504) = 15116544 * k + 5549752 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5549752) = 7558272 * k + 2774876 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2774876) = 3779136 * k + 1387438 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1387438) = 1889568 * k + 693719 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 693719) = 2834352 * k + 1040579 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1040579) = 4251528 * k + 1560869 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1560869) = 6377292 * k + 2341304 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2341304) = 3188646 * k + 1170652 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1170652) = 1594323 * k + 585326 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (12030 + 32768 * k)) - 1 = 169869312 * k + 62364257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 62364257) = 254803968 * k + 93546386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 93546386) = 127401984 * k + 46773193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 46773193) = 191102976 * k + 70159790 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 70159790) = 95551488 * k + 35079895 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 35079895) = 143327232 * k + 52619843 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 52619843) = 214990848 * k + 78929765 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 78929765) = 322486272 * k + 118394648 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 118394648) = 161243136 * k + 59197324 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 59197324) = 80621568 * k + 29598662 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 29598662) = 40310784 * k + 14799331 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14799331) = 60466176 * k + 22198997 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 22198997) = 90699264 * k + 33298496 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 33298496) = 45349632 * k + 16649248 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 16649248) = 22674816 * k + 8324624 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8324624) = 11337408 * k + 4162312 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4162312) = 5668704 * k + 2081156 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2081156) = 2834352 * k + 1040578 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1040578) = 1417176 * k + 520289 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 520289) = 2125764 * k + 780434 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 780434) = 1062882 * k + 390217 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 390217) = 1594323 * k + 585326 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_12348 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (12348 + 32768 * k)) = 4782969 * k + 1802393 ∧
    shortcutStep^[21] (9 * (82 + 576 * (12348 + 32768 * k)) - 1) = 4782969 * k + 1802393 := by
  constructor
  · have arg_eq : 82 + 576 * (12348 + 32768 * k) = 18874368 * k + 7112530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7112530) = 9437184 * k + 3556265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3556265) = 14155776 * k + 5334398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5334398) = 7077888 * k + 2667199 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2667199) = 10616832 * k + 4000799 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4000799) = 15925248 * k + 6001199 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6001199) = 23887872 * k + 9001799 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9001799) = 35831808 * k + 13502699 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 13502699) = 53747712 * k + 20254049 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 20254049) = 80621568 * k + 30381074 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 30381074) = 40310784 * k + 15190537 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 15190537) = 60466176 * k + 22785806 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 22785806) = 30233088 * k + 11392903 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11392903) = 45349632 * k + 17089355 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 17089355) = 68024448 * k + 25634033 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 25634033) = 102036672 * k + 38451050 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (102036672 * k + 38451050) = 51018336 * k + 19225525 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 19225525) = 76527504 * k + 28838288 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (76527504 * k + 28838288) = 38263752 * k + 14419144 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 14419144) = 19131876 * k + 7209572 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 7209572) = 9565938 * k + 3604786 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 3604786) = 4782969 * k + 1802393 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (12348 + 32768 * k)) - 1 = 169869312 * k + 64012769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 64012769) = 254803968 * k + 96019154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 96019154) = 127401984 * k + 48009577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 48009577) = 191102976 * k + 72014366 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 72014366) = 95551488 * k + 36007183 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 36007183) = 143327232 * k + 54010775 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 54010775) = 214990848 * k + 81016163 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 81016163) = 322486272 * k + 121524245 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 121524245) = 483729408 * k + 182286368 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 182286368) = 241864704 * k + 91143184 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 91143184) = 120932352 * k + 45571592 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 45571592) = 60466176 * k + 22785796 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 22785796) = 30233088 * k + 11392898 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11392898) = 15116544 * k + 5696449 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5696449) = 22674816 * k + 8544674 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8544674) = 11337408 * k + 4272337 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4272337) = 17006112 * k + 6408506 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6408506) = 8503056 * k + 3204253 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3204253) = 12754584 * k + 4806380 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 4806380) = 6377292 * k + 2403190 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2403190) = 3188646 * k + 1201595 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1201595) = 4782969 * k + 1802393 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_12732 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (12732 + 32768 * k)) = 14348907 * k + 5575331 ∧
    shortcutStep^[21] (9 * (82 + 576 * (12732 + 32768 * k)) - 1) = 14348907 * k + 5575331 := by
  constructor
  · have arg_eq : 82 + 576 * (12732 + 32768 * k) = 18874368 * k + 7333714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7333714) = 9437184 * k + 3666857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3666857) = 14155776 * k + 5500286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5500286) = 7077888 * k + 2750143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2750143) = 10616832 * k + 4125215 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4125215) = 15925248 * k + 6187823 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6187823) = 23887872 * k + 9281735 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9281735) = 35831808 * k + 13922603 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 13922603) = 53747712 * k + 20883905 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 20883905) = 80621568 * k + 31325858 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 31325858) = 40310784 * k + 15662929 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 15662929) = 60466176 * k + 23494394 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 23494394) = 30233088 * k + 11747197 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11747197) = 45349632 * k + 17620796 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 17620796) = 22674816 * k + 8810398 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8810398) = 11337408 * k + 4405199 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4405199) = 17006112 * k + 6607799 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6607799) = 25509168 * k + 9911699 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 9911699) = 38263752 * k + 14867549 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 14867549) = 57395628 * k + 22301324 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (57395628 * k + 22301324) = 28697814 * k + 11150662 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (28697814 * k + 11150662) = 14348907 * k + 5575331 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (12732 + 32768 * k)) - 1 = 169869312 * k + 66003425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 66003425) = 254803968 * k + 99005138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 99005138) = 127401984 * k + 49502569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 49502569) = 191102976 * k + 74253854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 74253854) = 95551488 * k + 37126927 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 37126927) = 143327232 * k + 55690391 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 55690391) = 214990848 * k + 83535587 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 83535587) = 322486272 * k + 125303381 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 125303381) = 483729408 * k + 187955072 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 187955072) = 241864704 * k + 93977536 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 93977536) = 120932352 * k + 46988768 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 46988768) = 60466176 * k + 23494384 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 23494384) = 30233088 * k + 11747192 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11747192) = 15116544 * k + 5873596 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5873596) = 7558272 * k + 2936798 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2936798) = 3779136 * k + 1468399 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1468399) = 5668704 * k + 2202599 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2202599) = 8503056 * k + 3303899 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3303899) = 12754584 * k + 4955849 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 4955849) = 19131876 * k + 7433774 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 7433774) = 9565938 * k + 3716887 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 3716887) = 14348907 * k + 5575331 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_12745 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (12745 + 32768 * k)) = 531441 * k + 206705 ∧
    shortcutStep^[21] (9 * (82 + 576 * (12745 + 32768 * k)) - 1) = 531441 * k + 206705 := by
  constructor
  · have arg_eq : 82 + 576 * (12745 + 32768 * k) = 18874368 * k + 7341202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7341202) = 9437184 * k + 3670601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3670601) = 14155776 * k + 5505902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5505902) = 7077888 * k + 2752951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2752951) = 10616832 * k + 4129427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4129427) = 15925248 * k + 6194141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6194141) = 23887872 * k + 9291212 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9291212) = 11943936 * k + 4645606 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4645606) = 5971968 * k + 2322803 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2322803) = 8957952 * k + 3484205 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 3484205) = 13436928 * k + 5226308 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5226308) = 6718464 * k + 2613154 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2613154) = 3359232 * k + 1306577 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1306577) = 5038848 * k + 1959866 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1959866) = 2519424 * k + 979933 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 979933) = 3779136 * k + 1469900 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1469900) = 1889568 * k + 734950 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 734950) = 944784 * k + 367475 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 367475) = 1417176 * k + 551213 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 551213) = 2125764 * k + 826820 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 826820) = 1062882 * k + 413410 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 413410) = 531441 * k + 206705 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (12745 + 32768 * k)) - 1 = 169869312 * k + 66070817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 66070817) = 254803968 * k + 99106226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 99106226) = 127401984 * k + 49553113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 49553113) = 191102976 * k + 74329670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 74329670) = 95551488 * k + 37164835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 37164835) = 143327232 * k + 55747253 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 55747253) = 214990848 * k + 83620880 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 83620880) = 107495424 * k + 41810440 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 41810440) = 53747712 * k + 20905220 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 20905220) = 26873856 * k + 10452610 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 10452610) = 13436928 * k + 5226305 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5226305) = 20155392 * k + 7839458 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7839458) = 10077696 * k + 3919729 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3919729) = 15116544 * k + 5879594 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5879594) = 7558272 * k + 2939797 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2939797) = 11337408 * k + 4409696 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4409696) = 5668704 * k + 2204848 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2204848) = 2834352 * k + 1102424 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1102424) = 1417176 * k + 551212 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 551212) = 708588 * k + 275606 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 275606) = 354294 * k + 137803 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 137803) = 531441 * k + 206705 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_12867 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (12867 + 32768 * k)) = 4782969 * k + 1878149 ∧
    shortcutStep^[21] (9 * (82 + 576 * (12867 + 32768 * k)) - 1) = 4782969 * k + 1878149 := by
  constructor
  · have arg_eq : 82 + 576 * (12867 + 32768 * k) = 18874368 * k + 7411474 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7411474) = 9437184 * k + 3705737 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3705737) = 14155776 * k + 5558606 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5558606) = 7077888 * k + 2779303 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2779303) = 10616832 * k + 4168955 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4168955) = 15925248 * k + 6253433 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6253433) = 23887872 * k + 9380150 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9380150) = 11943936 * k + 4690075 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4690075) = 17915904 * k + 7035113 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 7035113) = 26873856 * k + 10552670 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 10552670) = 13436928 * k + 5276335 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 5276335) = 20155392 * k + 7914503 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7914503) = 30233088 * k + 11871755 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11871755) = 45349632 * k + 17807633 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 17807633) = 68024448 * k + 26711450 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 26711450) = 34012224 * k + 13355725 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 13355725) = 51018336 * k + 20033588 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 20033588) = 25509168 * k + 10016794 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 10016794) = 12754584 * k + 5008397 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5008397) = 19131876 * k + 7512596 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 7512596) = 9565938 * k + 3756298 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 3756298) = 4782969 * k + 1878149 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (12867 + 32768 * k)) - 1 = 169869312 * k + 66703265 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 66703265) = 254803968 * k + 100054898 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 100054898) = 127401984 * k + 50027449 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 50027449) = 191102976 * k + 75041174 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 75041174) = 95551488 * k + 37520587 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 37520587) = 143327232 * k + 56280881 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 56280881) = 214990848 * k + 84421322 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 84421322) = 107495424 * k + 42210661 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 42210661) = 161243136 * k + 63315992 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 63315992) = 80621568 * k + 31657996 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 31657996) = 40310784 * k + 15828998 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 15828998) = 20155392 * k + 7914499 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7914499) = 30233088 * k + 11871749 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 11871749) = 45349632 * k + 17807624 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 17807624) = 22674816 * k + 8903812 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8903812) = 11337408 * k + 4451906 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4451906) = 5668704 * k + 2225953 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2225953) = 8503056 * k + 3338930 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3338930) = 4251528 * k + 1669465 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1669465) = 6377292 * k + 2504198 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2504198) = 3188646 * k + 1252099 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1252099) = 4782969 * k + 1878149 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_13052 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (13052 + 32768 * k)) = 1594323 * k + 635051 ∧
    shortcutStep^[21] (9 * (82 + 576 * (13052 + 32768 * k)) - 1) = 1594323 * k + 635051 := by
  constructor
  · have arg_eq : 82 + 576 * (13052 + 32768 * k) = 18874368 * k + 7518034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7518034) = 9437184 * k + 3759017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3759017) = 14155776 * k + 5638526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5638526) = 7077888 * k + 2819263 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2819263) = 10616832 * k + 4228895 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4228895) = 15925248 * k + 6343343 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6343343) = 23887872 * k + 9515015 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9515015) = 35831808 * k + 14272523 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 14272523) = 53747712 * k + 21408785 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 21408785) = 80621568 * k + 32113178 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 32113178) = 40310784 * k + 16056589 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 16056589) = 60466176 * k + 24084884 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 24084884) = 30233088 * k + 12042442 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 12042442) = 15116544 * k + 6021221 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6021221) = 22674816 * k + 9031832 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 9031832) = 11337408 * k + 4515916 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4515916) = 5668704 * k + 2257958 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2257958) = 2834352 * k + 1128979 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1128979) = 4251528 * k + 1693469 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1693469) = 6377292 * k + 2540204 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2540204) = 3188646 * k + 1270102 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1270102) = 1594323 * k + 635051 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (13052 + 32768 * k)) - 1 = 169869312 * k + 67662305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 67662305) = 254803968 * k + 101493458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 101493458) = 127401984 * k + 50746729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 50746729) = 191102976 * k + 76120094 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 76120094) = 95551488 * k + 38060047 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 38060047) = 143327232 * k + 57090071 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 57090071) = 214990848 * k + 85635107 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 85635107) = 322486272 * k + 128452661 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 128452661) = 483729408 * k + 192678992 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 192678992) = 241864704 * k + 96339496 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 96339496) = 120932352 * k + 48169748 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 48169748) = 60466176 * k + 24084874 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 24084874) = 30233088 * k + 12042437 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 12042437) = 45349632 * k + 18063656 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 18063656) = 22674816 * k + 9031828 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 9031828) = 11337408 * k + 4515914 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4515914) = 5668704 * k + 2257957 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2257957) = 8503056 * k + 3386936 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3386936) = 4251528 * k + 1693468 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1693468) = 2125764 * k + 846734 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 846734) = 1062882 * k + 423367 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 423367) = 1594323 * k + 635051 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_13197 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (13197 + 32768 * k)) = 1594323 * k + 642107 ∧
    shortcutStep^[21] (9 * (82 + 576 * (13197 + 32768 * k)) - 1) = 1594323 * k + 642107 := by
  constructor
  · have arg_eq : 82 + 576 * (13197 + 32768 * k) = 18874368 * k + 7601554 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 7601554) = 9437184 * k + 3800777 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3800777) = 14155776 * k + 5701166 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5701166) = 7077888 * k + 2850583 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2850583) = 10616832 * k + 4275875 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4275875) = 15925248 * k + 6413813 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 6413813) = 23887872 * k + 9620720 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 9620720) = 11943936 * k + 4810360 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4810360) = 5971968 * k + 2405180 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2405180) = 2985984 * k + 1202590 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1202590) = 1492992 * k + 601295 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 601295) = 2239488 * k + 901943 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 901943) = 3359232 * k + 1352915 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1352915) = 5038848 * k + 2029373 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2029373) = 7558272 * k + 3044060 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3044060) = 3779136 * k + 1522030 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1522030) = 1889568 * k + 761015 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 761015) = 2834352 * k + 1141523 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1141523) = 4251528 * k + 1712285 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1712285) = 6377292 * k + 2568428 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2568428) = 3188646 * k + 1284214 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1284214) = 1594323 * k + 642107 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (13197 + 32768 * k)) - 1 = 169869312 * k + 68413985 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 68413985) = 254803968 * k + 102620978 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 102620978) = 127401984 * k + 51310489 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 51310489) = 191102976 * k + 76965734 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 76965734) = 95551488 * k + 38482867 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 38482867) = 143327232 * k + 57724301 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 57724301) = 214990848 * k + 86586452 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 86586452) = 107495424 * k + 43293226 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 43293226) = 53747712 * k + 21646613 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 21646613) = 80621568 * k + 32469920 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 32469920) = 40310784 * k + 16234960 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 16234960) = 20155392 * k + 8117480 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 8117480) = 10077696 * k + 4058740 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4058740) = 5038848 * k + 2029370 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2029370) = 2519424 * k + 1014685 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1014685) = 3779136 * k + 1522028 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1522028) = 1889568 * k + 761014 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 761014) = 944784 * k + 380507 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 380507) = 1417176 * k + 570761 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 570761) = 2125764 * k + 856142 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 856142) = 1062882 * k + 428071 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 428071) = 1594323 * k + 642107 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_14414 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (14414 + 32768 * k)) = 4782969 * k + 2103956 ∧
    shortcutStep^[21] (9 * (82 + 576 * (14414 + 32768 * k)) - 1) = 4782969 * k + 2103956 := by
  constructor
  · have arg_eq : 82 + 576 * (14414 + 32768 * k) = 18874368 * k + 8302546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8302546) = 9437184 * k + 4151273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4151273) = 14155776 * k + 6226910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6226910) = 7077888 * k + 3113455 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3113455) = 10616832 * k + 4670183 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4670183) = 15925248 * k + 7005275 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7005275) = 23887872 * k + 10507913 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 10507913) = 35831808 * k + 15761870 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 15761870) = 17915904 * k + 7880935 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 7880935) = 26873856 * k + 11821403 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 11821403) = 40310784 * k + 17732105 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 17732105) = 60466176 * k + 26598158 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 26598158) = 30233088 * k + 13299079 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13299079) = 45349632 * k + 19948619 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 19948619) = 68024448 * k + 29922929 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 29922929) = 102036672 * k + 44884394 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (102036672 * k + 44884394) = 51018336 * k + 22442197 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 22442197) = 76527504 * k + 33663296 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (76527504 * k + 33663296) = 38263752 * k + 16831648 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 16831648) = 19131876 * k + 8415824 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 8415824) = 9565938 * k + 4207912 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4207912) = 4782969 * k + 2103956 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (14414 + 32768 * k)) - 1 = 169869312 * k + 74722913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 74722913) = 254803968 * k + 112084370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 112084370) = 127401984 * k + 56042185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 56042185) = 191102976 * k + 84063278 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 84063278) = 95551488 * k + 42031639 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 42031639) = 143327232 * k + 63047459 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 63047459) = 214990848 * k + 94571189 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 94571189) = 322486272 * k + 141856784 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 141856784) = 161243136 * k + 70928392 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 70928392) = 80621568 * k + 35464196 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 35464196) = 40310784 * k + 17732098 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 17732098) = 20155392 * k + 8866049 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 8866049) = 30233088 * k + 13299074 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13299074) = 15116544 * k + 6649537 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6649537) = 22674816 * k + 9974306 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 9974306) = 11337408 * k + 4987153 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4987153) = 17006112 * k + 7480730 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 7480730) = 8503056 * k + 3740365 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3740365) = 12754584 * k + 5610548 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5610548) = 6377292 * k + 2805274 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2805274) = 3188646 * k + 1402637 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1402637) = 4782969 * k + 2103956 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_14766 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (14766 + 32768 * k)) = 14348907 * k + 6466007 ∧
    shortcutStep^[21] (9 * (82 + 576 * (14766 + 32768 * k)) - 1) = 14348907 * k + 6466007 := by
  constructor
  · have arg_eq : 82 + 576 * (14766 + 32768 * k) = 18874368 * k + 8505298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8505298) = 9437184 * k + 4252649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4252649) = 14155776 * k + 6378974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6378974) = 7077888 * k + 3189487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3189487) = 10616832 * k + 4784231 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4784231) = 15925248 * k + 7176347 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7176347) = 23887872 * k + 10764521 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 10764521) = 35831808 * k + 16146782 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16146782) = 17915904 * k + 8073391 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8073391) = 26873856 * k + 12110087 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12110087) = 40310784 * k + 18165131 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18165131) = 60466176 * k + 27247697 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 27247697) = 90699264 * k + 40871546 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 40871546) = 45349632 * k + 20435773 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 20435773) = 68024448 * k + 30653660 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 30653660) = 34012224 * k + 15326830 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 15326830) = 17006112 * k + 7663415 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 7663415) = 25509168 * k + 11495123 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 11495123) = 38263752 * k + 17242685 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 17242685) = 57395628 * k + 25864028 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (57395628 * k + 25864028) = 28697814 * k + 12932014 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (28697814 * k + 12932014) = 14348907 * k + 6466007 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (14766 + 32768 * k)) - 1 = 169869312 * k + 76547681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 76547681) = 254803968 * k + 114821522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 114821522) = 127401984 * k + 57410761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 57410761) = 191102976 * k + 86116142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 86116142) = 95551488 * k + 43058071 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 43058071) = 143327232 * k + 64587107 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 64587107) = 214990848 * k + 96880661 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 96880661) = 322486272 * k + 145320992 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 145320992) = 161243136 * k + 72660496 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 72660496) = 80621568 * k + 36330248 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 36330248) = 40310784 * k + 18165124 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18165124) = 20155392 * k + 9082562 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9082562) = 10077696 * k + 4541281 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4541281) = 15116544 * k + 6811922 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6811922) = 7558272 * k + 3405961 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3405961) = 11337408 * k + 5108942 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5108942) = 5668704 * k + 2554471 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2554471) = 8503056 * k + 3831707 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3831707) = 12754584 * k + 5747561 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5747561) = 19131876 * k + 8621342 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 8621342) = 9565938 * k + 4310671 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4310671) = 14348907 * k + 6466007 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_14798 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (14798 + 32768 * k)) = 14348907 * k + 6480020 ∧
    shortcutStep^[21] (9 * (82 + 576 * (14798 + 32768 * k)) - 1) = 14348907 * k + 6480020 := by
  constructor
  · have arg_eq : 82 + 576 * (14798 + 32768 * k) = 18874368 * k + 8523730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8523730) = 9437184 * k + 4261865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4261865) = 14155776 * k + 6392798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6392798) = 7077888 * k + 3196399 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3196399) = 10616832 * k + 4794599 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4794599) = 15925248 * k + 7191899 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7191899) = 23887872 * k + 10787849 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 10787849) = 35831808 * k + 16181774 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16181774) = 17915904 * k + 8090887 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8090887) = 26873856 * k + 12136331 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12136331) = 40310784 * k + 18204497 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18204497) = 60466176 * k + 27306746 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 27306746) = 30233088 * k + 13653373 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13653373) = 45349632 * k + 20480060 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 20480060) = 22674816 * k + 10240030 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10240030) = 11337408 * k + 5120015 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5120015) = 17006112 * k + 7680023 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 7680023) = 25509168 * k + 11520035 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 11520035) = 38263752 * k + 17280053 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 17280053) = 57395628 * k + 25920080 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (57395628 * k + 25920080) = 28697814 * k + 12960040 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (28697814 * k + 12960040) = 14348907 * k + 6480020 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (14798 + 32768 * k)) - 1 = 169869312 * k + 76713569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 76713569) = 254803968 * k + 115070354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 115070354) = 127401984 * k + 57535177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 57535177) = 191102976 * k + 86302766 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 86302766) = 95551488 * k + 43151383 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 43151383) = 143327232 * k + 64727075 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 64727075) = 214990848 * k + 97090613 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 97090613) = 322486272 * k + 145635920 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 145635920) = 161243136 * k + 72817960 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 72817960) = 80621568 * k + 36408980 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 36408980) = 40310784 * k + 18204490 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18204490) = 20155392 * k + 9102245 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9102245) = 30233088 * k + 13653368 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13653368) = 15116544 * k + 6826684 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6826684) = 7558272 * k + 3413342 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3413342) = 3779136 * k + 1706671 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1706671) = 5668704 * k + 2560007 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2560007) = 8503056 * k + 3840011 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3840011) = 12754584 * k + 5760017 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5760017) = 19131876 * k + 8640026 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 8640026) = 9565938 * k + 4320013 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4320013) = 14348907 * k + 6480020 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_14942 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (14942 + 32768 * k)) = 4782969 * k + 2181026 ∧
    shortcutStep^[21] (9 * (82 + 576 * (14942 + 32768 * k)) - 1) = 4782969 * k + 2181026 := by
  constructor
  · have arg_eq : 82 + 576 * (14942 + 32768 * k) = 18874368 * k + 8606674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8606674) = 9437184 * k + 4303337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4303337) = 14155776 * k + 6455006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6455006) = 7077888 * k + 3227503 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3227503) = 10616832 * k + 4841255 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4841255) = 15925248 * k + 7261883 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7261883) = 23887872 * k + 10892825 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 10892825) = 35831808 * k + 16339238 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16339238) = 17915904 * k + 8169619 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8169619) = 26873856 * k + 12254429 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12254429) = 40310784 * k + 18381644 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18381644) = 20155392 * k + 9190822 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9190822) = 10077696 * k + 4595411 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4595411) = 15116544 * k + 6893117 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6893117) = 22674816 * k + 10339676 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10339676) = 11337408 * k + 5169838 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5169838) = 5668704 * k + 2584919 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2584919) = 8503056 * k + 3877379 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3877379) = 12754584 * k + 5816069 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 5816069) = 19131876 * k + 8724104 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 8724104) = 9565938 * k + 4362052 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 4362052) = 4782969 * k + 2181026 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (14942 + 32768 * k)) - 1 = 169869312 * k + 77460065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 77460065) = 254803968 * k + 116190098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 116190098) = 127401984 * k + 58095049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 58095049) = 191102976 * k + 87142574 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 87142574) = 95551488 * k + 43571287 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 43571287) = 143327232 * k + 65356931 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 65356931) = 214990848 * k + 98035397 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 98035397) = 322486272 * k + 147053096 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 147053096) = 161243136 * k + 73526548 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 73526548) = 80621568 * k + 36763274 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 36763274) = 40310784 * k + 18381637 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18381637) = 60466176 * k + 27572456 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 27572456) = 30233088 * k + 13786228 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13786228) = 15116544 * k + 6893114 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6893114) = 7558272 * k + 3446557 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3446557) = 11337408 * k + 5169836 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5169836) = 5668704 * k + 2584918 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2584918) = 2834352 * k + 1292459 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1292459) = 4251528 * k + 1938689 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1938689) = 6377292 * k + 2908034 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2908034) = 3188646 * k + 1454017 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1454017) = 4782969 * k + 2181026 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_14953 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (14953 + 32768 * k)) = 1594323 * k + 727544 ∧
    shortcutStep^[21] (9 * (82 + 576 * (14953 + 32768 * k)) - 1) = 1594323 * k + 727544 := by
  constructor
  · have arg_eq : 82 + 576 * (14953 + 32768 * k) = 18874368 * k + 8613010 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8613010) = 9437184 * k + 4306505 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4306505) = 14155776 * k + 6459758 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6459758) = 7077888 * k + 3229879 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3229879) = 10616832 * k + 4844819 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4844819) = 15925248 * k + 7267229 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7267229) = 23887872 * k + 10900844 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 10900844) = 11943936 * k + 5450422 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 5450422) = 5971968 * k + 2725211 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2725211) = 8957952 * k + 4087817 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4087817) = 13436928 * k + 6131726 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6131726) = 6718464 * k + 3065863 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3065863) = 10077696 * k + 4598795 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4598795) = 15116544 * k + 6898193 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6898193) = 22674816 * k + 10347290 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10347290) = 11337408 * k + 5173645 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5173645) = 17006112 * k + 7760468 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 7760468) = 8503056 * k + 3880234 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3880234) = 4251528 * k + 1940117 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1940117) = 6377292 * k + 2910176 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2910176) = 3188646 * k + 1455088 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1455088) = 1594323 * k + 727544 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (14953 + 32768 * k)) - 1 = 169869312 * k + 77517089 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 77517089) = 254803968 * k + 116275634 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 116275634) = 127401984 * k + 58137817 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 58137817) = 191102976 * k + 87206726 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 87206726) = 95551488 * k + 43603363 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 43603363) = 143327232 * k + 65405045 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 65405045) = 214990848 * k + 98107568 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 98107568) = 107495424 * k + 49053784 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 49053784) = 53747712 * k + 24526892 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 24526892) = 26873856 * k + 12263446 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12263446) = 13436928 * k + 6131723 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6131723) = 20155392 * k + 9197585 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9197585) = 30233088 * k + 13796378 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13796378) = 15116544 * k + 6898189 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6898189) = 22674816 * k + 10347284 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10347284) = 11337408 * k + 5173642 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5173642) = 5668704 * k + 2586821 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2586821) = 8503056 * k + 3880232 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3880232) = 4251528 * k + 1940116 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1940116) = 2125764 * k + 970058 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 970058) = 1062882 * k + 485029 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 485029) = 1594323 * k + 727544 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_15118 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15118 + 32768 * k)) = 1594323 * k + 735572 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15118 + 32768 * k)) - 1) = 1594323 * k + 735572 := by
  constructor
  · have arg_eq : 82 + 576 * (15118 + 32768 * k) = 18874368 * k + 8708050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8708050) = 9437184 * k + 4354025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4354025) = 14155776 * k + 6531038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6531038) = 7077888 * k + 3265519 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3265519) = 10616832 * k + 4898279 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4898279) = 15925248 * k + 7347419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7347419) = 23887872 * k + 11021129 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11021129) = 35831808 * k + 16531694 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 16531694) = 17915904 * k + 8265847 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 8265847) = 26873856 * k + 12398771 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12398771) = 40310784 * k + 18598157 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18598157) = 60466176 * k + 27897236 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 27897236) = 30233088 * k + 13948618 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13948618) = 15116544 * k + 6974309 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 6974309) = 22674816 * k + 10461464 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10461464) = 11337408 * k + 5230732 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5230732) = 5668704 * k + 2615366 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2615366) = 2834352 * k + 1307683 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1307683) = 4251528 * k + 1961525 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1961525) = 6377292 * k + 2942288 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2942288) = 3188646 * k + 1471144 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1471144) = 1594323 * k + 735572 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15118 + 32768 * k)) - 1 = 169869312 * k + 78372449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 78372449) = 254803968 * k + 117558674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 117558674) = 127401984 * k + 58779337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 58779337) = 191102976 * k + 88169006 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 88169006) = 95551488 * k + 44084503 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 44084503) = 143327232 * k + 66126755 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 66126755) = 214990848 * k + 99190133 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 99190133) = 322486272 * k + 148785200 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 148785200) = 161243136 * k + 74392600 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 74392600) = 80621568 * k + 37196300 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 37196300) = 40310784 * k + 18598150 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 18598150) = 20155392 * k + 9299075 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9299075) = 30233088 * k + 13948613 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 13948613) = 45349632 * k + 20922920 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 20922920) = 22674816 * k + 10461460 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10461460) = 11337408 * k + 5230730 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5230730) = 5668704 * k + 2615365 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2615365) = 8503056 * k + 3923048 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3923048) = 4251528 * k + 1961524 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1961524) = 2125764 * k + 980762 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 980762) = 1062882 * k + 490381 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 490381) = 1594323 * k + 735572 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_15177 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (15177 + 32768 * k)) = 1594323 * k + 738443 ∧
    shortcutStep^[21] (9 * (82 + 576 * (15177 + 32768 * k)) - 1) = 1594323 * k + 738443 := by
  constructor
  · have arg_eq : 82 + 576 * (15177 + 32768 * k) = 18874368 * k + 8742034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 8742034) = 9437184 * k + 4371017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 4371017) = 14155776 * k + 6556526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 6556526) = 7077888 * k + 3278263 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 3278263) = 10616832 * k + 4917395 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 4917395) = 15925248 * k + 7376093 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 7376093) = 23887872 * k + 11064140 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 11064140) = 11943936 * k + 5532070 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 5532070) = 5971968 * k + 2766035 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2766035) = 8957952 * k + 4149053 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 4149053) = 13436928 * k + 6223580 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6223580) = 6718464 * k + 3111790 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3111790) = 3359232 * k + 1555895 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1555895) = 5038848 * k + 2333843 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2333843) = 7558272 * k + 3500765 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 3500765) = 11337408 * k + 5251148 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5251148) = 5668704 * k + 2625574 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2625574) = 2834352 * k + 1312787 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1312787) = 4251528 * k + 1969181 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1969181) = 6377292 * k + 2953772 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2953772) = 3188646 * k + 1476886 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1476886) = 1594323 * k + 738443 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (15177 + 32768 * k)) - 1 = 169869312 * k + 78678305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 78678305) = 254803968 * k + 118017458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 118017458) = 127401984 * k + 59008729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 59008729) = 191102976 * k + 88513094 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 88513094) = 95551488 * k + 44256547 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 44256547) = 143327232 * k + 66384821 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 66384821) = 214990848 * k + 99577232 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 99577232) = 107495424 * k + 49788616 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 49788616) = 53747712 * k + 24894308 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 24894308) = 26873856 * k + 12447154 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 12447154) = 13436928 * k + 6223577 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 6223577) = 20155392 * k + 9335366 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 9335366) = 10077696 * k + 4667683 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 4667683) = 15116544 * k + 7001525 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 7001525) = 22674816 * k + 10502288 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 10502288) = 11337408 * k + 5251144 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 5251144) = 5668704 * k + 2625572 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2625572) = 2834352 * k + 1312786 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1312786) = 1417176 * k + 656393 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 656393) = 2125764 * k + 984590 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 984590) = 1062882 * k + 492295 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 492295) = 1594323 * k + 738443 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21D
