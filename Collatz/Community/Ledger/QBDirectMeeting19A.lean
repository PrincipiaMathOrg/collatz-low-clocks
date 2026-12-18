import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting18

/-!
# Direct Q(B) meeting at t = 19, A: new classes mod 8192

lean-e, 2026-12-16. First half of the 26 new t=19 classes mod 8192
(82 total with t=18 lifts, density 82/8192; completeness script-only
audit/verify_lean_e_qb_t19.py, not asserted in Lean).  Each class
meets at t=19 by explicit affine forms for B and 9B-1.  Assembly
q19_of_invariant in QBDirectMeeting19.lean.  General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting19A

open CollatzConjecture.QBDirectMeeting
open CollatzConjecture.QBDirectMeeting18

theorem meet19_521 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (521 + 8192 * k)) = 177147 * k + 11270 ∧
    shortcutStep^[19] (9 * (82 + 576 * (521 + 8192 * k)) - 1) = 177147 * k + 11270 := by
  constructor
  · have arg_eq : 82 + 576 * (521 + 8192 * k) = 4718592 * k + 300178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 300178) = 2359296 * k + 150089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 150089) = 3538944 * k + 225134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 225134) = 1769472 * k + 112567 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 112567) = 2654208 * k + 168851 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 168851) = 3981312 * k + 253277 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 253277) = 5971968 * k + 379916 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 379916) = 2985984 * k + 189958 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 189958) = 1492992 * k + 94979 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 94979) = 2239488 * k + 142469 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 142469) = 3359232 * k + 213704 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 213704) = 1679616 * k + 106852 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 106852) = 839808 * k + 53426 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 53426) = 419904 * k + 26713 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 26713) = 629856 * k + 40070 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 40070) = 314928 * k + 20035 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 20035) = 472392 * k + 30053 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 30053) = 708588 * k + 45080 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 45080) = 354294 * k + 22540 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 22540) = 177147 * k + 11270 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (521 + 8192 * k)) - 1 = 42467328 * k + 2701601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 2701601) = 63700992 * k + 4052402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 4052402) = 31850496 * k + 2026201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 2026201) = 47775744 * k + 3039302 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 3039302) = 23887872 * k + 1519651 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 1519651) = 35831808 * k + 2279477 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 2279477) = 53747712 * k + 3419216 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 3419216) = 26873856 * k + 1709608 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 1709608) = 13436928 * k + 854804 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 854804) = 6718464 * k + 427402 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 427402) = 3359232 * k + 213701 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 213701) = 5038848 * k + 320552 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 320552) = 2519424 * k + 160276 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 160276) = 1259712 * k + 80138 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 80138) = 629856 * k + 40069 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 40069) = 944784 * k + 60104 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 60104) = 472392 * k + 30052 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 30052) = 236196 * k + 15026 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 15026) = 118098 * k + 7513 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 7513) = 177147 * k + 11270 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_606 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (606 + 8192 * k)) = 531441 * k + 39323 ∧
    shortcutStep^[19] (9 * (82 + 576 * (606 + 8192 * k)) - 1) = 531441 * k + 39323 := by
  constructor
  · have arg_eq : 82 + 576 * (606 + 8192 * k) = 4718592 * k + 349138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 349138) = 2359296 * k + 174569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 174569) = 3538944 * k + 261854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 261854) = 1769472 * k + 130927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 130927) = 2654208 * k + 196391 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 196391) = 3981312 * k + 294587 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 294587) = 5971968 * k + 441881 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 441881) = 8957952 * k + 662822 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 662822) = 4478976 * k + 331411 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 331411) = 6718464 * k + 497117 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 497117) = 10077696 * k + 745676 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 745676) = 5038848 * k + 372838 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 372838) = 2519424 * k + 186419 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 186419) = 3779136 * k + 279629 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 279629) = 5668704 * k + 419444 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 419444) = 2834352 * k + 209722 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 209722) = 1417176 * k + 104861 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 104861) = 2125764 * k + 157292 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 157292) = 1062882 * k + 78646 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 78646) = 531441 * k + 39323 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (606 + 8192 * k)) - 1 = 42467328 * k + 3142241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 3142241) = 63700992 * k + 4713362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 4713362) = 31850496 * k + 2356681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 2356681) = 47775744 * k + 3535022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 3535022) = 23887872 * k + 1767511 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 1767511) = 35831808 * k + 2651267 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 2651267) = 53747712 * k + 3976901 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 3976901) = 80621568 * k + 5965352 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 5965352) = 40310784 * k + 2982676 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 2982676) = 20155392 * k + 1491338 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 1491338) = 10077696 * k + 745669 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 745669) = 15116544 * k + 1118504 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 1118504) = 7558272 * k + 559252 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 559252) = 3779136 * k + 279626 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 279626) = 1889568 * k + 139813 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 139813) = 2834352 * k + 209720 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 209720) = 1417176 * k + 104860 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 104860) = 708588 * k + 52430 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 52430) = 354294 * k + 26215 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 26215) = 531441 * k + 39323 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1599 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (1599 + 8192 * k)) = 531441 * k + 103742 ∧
    shortcutStep^[19] (9 * (82 + 576 * (1599 + 8192 * k)) - 1) = 531441 * k + 103742 := by
  constructor
  · have arg_eq : 82 + 576 * (1599 + 8192 * k) = 4718592 * k + 921106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 921106) = 2359296 * k + 460553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 460553) = 3538944 * k + 690830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 690830) = 1769472 * k + 345415 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 345415) = 2654208 * k + 518123 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 518123) = 3981312 * k + 777185 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 777185) = 5971968 * k + 1165778 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 1165778) = 2985984 * k + 582889 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 582889) = 4478976 * k + 874334 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 874334) = 2239488 * k + 437167 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 437167) = 3359232 * k + 655751 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 655751) = 5038848 * k + 983627 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 983627) = 7558272 * k + 1475441 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 1475441) = 11337408 * k + 2213162 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 2213162) = 5668704 * k + 1106581 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 1106581) = 8503056 * k + 1659872 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (8503056 * k + 1659872) = 4251528 * k + 829936 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 829936) = 2125764 * k + 414968 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 414968) = 1062882 * k + 207484 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 207484) = 531441 * k + 103742 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (1599 + 8192 * k)) - 1 = 42467328 * k + 8289953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 8289953) = 63700992 * k + 12434930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 12434930) = 31850496 * k + 6217465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 6217465) = 47775744 * k + 9326198 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 9326198) = 23887872 * k + 4663099 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 4663099) = 35831808 * k + 6994649 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 6994649) = 53747712 * k + 10491974 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 10491974) = 26873856 * k + 5245987 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 5245987) = 40310784 * k + 7868981 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 7868981) = 60466176 * k + 11803472 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (60466176 * k + 11803472) = 30233088 * k + 5901736 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 5901736) = 15116544 * k + 2950868 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 2950868) = 7558272 * k + 1475434 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 1475434) = 3779136 * k + 737717 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 737717) = 5668704 * k + 1106576 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 1106576) = 2834352 * k + 553288 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 553288) = 1417176 * k + 276644 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 276644) = 708588 * k + 138322 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 138322) = 354294 * k + 69161 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 69161) = 531441 * k + 103742 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1788 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (1788 + 8192 * k)) = 531441 * k + 116003 ∧
    shortcutStep^[19] (9 * (82 + 576 * (1788 + 8192 * k)) - 1) = 531441 * k + 116003 := by
  constructor
  · have arg_eq : 82 + 576 * (1788 + 8192 * k) = 4718592 * k + 1029970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1029970) = 2359296 * k + 514985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 514985) = 3538944 * k + 772478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 772478) = 1769472 * k + 386239 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 386239) = 2654208 * k + 579359 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 579359) = 3981312 * k + 869039 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 869039) = 5971968 * k + 1303559 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 1303559) = 8957952 * k + 1955339 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 1955339) = 13436928 * k + 2933009 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 2933009) = 20155392 * k + 4399514 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 4399514) = 10077696 * k + 2199757 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 2199757) = 15116544 * k + 3299636 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 3299636) = 7558272 * k + 1649818 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 1649818) = 3779136 * k + 824909 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 824909) = 5668704 * k + 1237364 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 1237364) = 2834352 * k + 618682 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 618682) = 1417176 * k + 309341 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 309341) = 2125764 * k + 464012 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 464012) = 1062882 * k + 232006 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 232006) = 531441 * k + 116003 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (1788 + 8192 * k)) - 1 = 42467328 * k + 9269729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 9269729) = 63700992 * k + 13904594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 13904594) = 31850496 * k + 6952297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 6952297) = 47775744 * k + 10428446 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 10428446) = 23887872 * k + 5214223 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 5214223) = 35831808 * k + 7821335 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 7821335) = 53747712 * k + 11732003 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 11732003) = 80621568 * k + 17598005 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 17598005) = 120932352 * k + 26397008 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (120932352 * k + 26397008) = 60466176 * k + 13198504 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (60466176 * k + 13198504) = 30233088 * k + 6599252 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 6599252) = 15116544 * k + 3299626 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 3299626) = 7558272 * k + 1649813 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 1649813) = 11337408 * k + 2474720 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 2474720) = 5668704 * k + 1237360 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 1237360) = 2834352 * k + 618680 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 618680) = 1417176 * k + 309340 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 309340) = 708588 * k + 154670 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 154670) = 354294 * k + 77335 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 77335) = 531441 * k + 116003 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_2273 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (2273 + 8192 * k)) = 531441 * k + 147467 ∧
    shortcutStep^[19] (9 * (82 + 576 * (2273 + 8192 * k)) - 1) = 531441 * k + 147467 := by
  constructor
  · have arg_eq : 82 + 576 * (2273 + 8192 * k) = 4718592 * k + 1309330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1309330) = 2359296 * k + 654665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 654665) = 3538944 * k + 981998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 981998) = 1769472 * k + 490999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 490999) = 2654208 * k + 736499 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 736499) = 3981312 * k + 1104749 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1104749) = 5971968 * k + 1657124 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 1657124) = 2985984 * k + 828562 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 828562) = 1492992 * k + 414281 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 414281) = 2239488 * k + 621422 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 621422) = 1119744 * k + 310711 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 310711) = 1679616 * k + 466067 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 466067) = 2519424 * k + 699101 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 699101) = 3779136 * k + 1048652 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1048652) = 1889568 * k + 524326 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 524326) = 944784 * k + 262163 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 262163) = 1417176 * k + 393245 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 393245) = 2125764 * k + 589868 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 589868) = 1062882 * k + 294934 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 294934) = 531441 * k + 147467 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (2273 + 8192 * k)) - 1 = 42467328 * k + 11783969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 11783969) = 63700992 * k + 17675954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 17675954) = 31850496 * k + 8837977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 8837977) = 47775744 * k + 13256966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 13256966) = 23887872 * k + 6628483 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 6628483) = 35831808 * k + 9942725 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 9942725) = 53747712 * k + 14914088 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 14914088) = 26873856 * k + 7457044 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 7457044) = 13436928 * k + 3728522 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 3728522) = 6718464 * k + 1864261 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 1864261) = 10077696 * k + 2796392 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 2796392) = 5038848 * k + 1398196 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 1398196) = 2519424 * k + 699098 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 699098) = 1259712 * k + 349549 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 349549) = 1889568 * k + 524324 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 524324) = 944784 * k + 262162 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 262162) = 472392 * k + 131081 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 131081) = 708588 * k + 196622 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 196622) = 354294 * k + 98311 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 98311) = 531441 * k + 147467 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_2492 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (2492 + 8192 * k)) = 1594323 * k + 485021 ∧
    shortcutStep^[19] (9 * (82 + 576 * (2492 + 8192 * k)) - 1) = 1594323 * k + 485021 := by
  constructor
  · have arg_eq : 82 + 576 * (2492 + 8192 * k) = 4718592 * k + 1435474 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1435474) = 2359296 * k + 717737 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 717737) = 3538944 * k + 1076606 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1076606) = 1769472 * k + 538303 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 538303) = 2654208 * k + 807455 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 807455) = 3981312 * k + 1211183 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1211183) = 5971968 * k + 1816775 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 1816775) = 8957952 * k + 2725163 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 2725163) = 13436928 * k + 4087745 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 4087745) = 20155392 * k + 6131618 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 6131618) = 10077696 * k + 3065809 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 3065809) = 15116544 * k + 4598714 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 4598714) = 7558272 * k + 2299357 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 2299357) = 11337408 * k + 3449036 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 3449036) = 5668704 * k + 1724518 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 1724518) = 2834352 * k + 862259 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 862259) = 4251528 * k + 1293389 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 1293389) = 6377292 * k + 1940084 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (6377292 * k + 1940084) = 3188646 * k + 970042 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (3188646 * k + 970042) = 1594323 * k + 485021 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (2492 + 8192 * k)) - 1 = 42467328 * k + 12919265 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 12919265) = 63700992 * k + 19378898 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 19378898) = 31850496 * k + 9689449 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 9689449) = 47775744 * k + 14534174 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 14534174) = 23887872 * k + 7267087 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 7267087) = 35831808 * k + 10900631 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 10900631) = 53747712 * k + 16350947 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 16350947) = 80621568 * k + 24526421 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 24526421) = 120932352 * k + 36789632 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (120932352 * k + 36789632) = 60466176 * k + 18394816 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (60466176 * k + 18394816) = 30233088 * k + 9197408 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 9197408) = 15116544 * k + 4598704 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 4598704) = 7558272 * k + 2299352 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 2299352) = 3779136 * k + 1149676 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1149676) = 1889568 * k + 574838 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 574838) = 944784 * k + 287419 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 287419) = 1417176 * k + 431129 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 431129) = 2125764 * k + 646694 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 646694) = 1062882 * k + 323347 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 323347) = 1594323 * k + 485021 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_2905 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (2905 + 8192 * k)) = 1594323 * k + 565400 ∧
    shortcutStep^[19] (9 * (82 + 576 * (2905 + 8192 * k)) - 1) = 1594323 * k + 565400 := by
  constructor
  · have arg_eq : 82 + 576 * (2905 + 8192 * k) = 4718592 * k + 1673362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1673362) = 2359296 * k + 836681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 836681) = 3538944 * k + 1255022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1255022) = 1769472 * k + 627511 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 627511) = 2654208 * k + 941267 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 941267) = 3981312 * k + 1411901 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1411901) = 5971968 * k + 2117852 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 2117852) = 2985984 * k + 1058926 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1058926) = 1492992 * k + 529463 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 529463) = 2239488 * k + 794195 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 794195) = 3359232 * k + 1191293 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1191293) = 5038848 * k + 1786940 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 1786940) = 2519424 * k + 893470 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 893470) = 1259712 * k + 446735 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 446735) = 1889568 * k + 670103 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 670103) = 2834352 * k + 1005155 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1005155) = 4251528 * k + 1507733 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 1507733) = 6377292 * k + 2261600 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (6377292 * k + 2261600) = 3188646 * k + 1130800 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (3188646 * k + 1130800) = 1594323 * k + 565400 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (2905 + 8192 * k)) - 1 = 42467328 * k + 15060257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 15060257) = 63700992 * k + 22590386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 22590386) = 31850496 * k + 11295193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 11295193) = 47775744 * k + 16942790 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 16942790) = 23887872 * k + 8471395 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 8471395) = 35831808 * k + 12707093 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 12707093) = 53747712 * k + 19060640 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 19060640) = 26873856 * k + 9530320 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 9530320) = 13436928 * k + 4765160 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 4765160) = 6718464 * k + 2382580 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 2382580) = 3359232 * k + 1191290 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1191290) = 1679616 * k + 595645 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 595645) = 2519424 * k + 893468 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 893468) = 1259712 * k + 446734 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 446734) = 629856 * k + 223367 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 223367) = 944784 * k + 335051 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 335051) = 1417176 * k + 502577 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 502577) = 2125764 * k + 753866 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 753866) = 1062882 * k + 376933 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 376933) = 1594323 * k + 565400 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_2957 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (2957 + 8192 * k)) = 177147 * k + 63947 ∧
    shortcutStep^[19] (9 * (82 + 576 * (2957 + 8192 * k)) - 1) = 177147 * k + 63947 := by
  constructor
  · have arg_eq : 82 + 576 * (2957 + 8192 * k) = 4718592 * k + 1703314 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1703314) = 2359296 * k + 851657 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 851657) = 3538944 * k + 1277486 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1277486) = 1769472 * k + 638743 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 638743) = 2654208 * k + 958115 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 958115) = 3981312 * k + 1437173 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1437173) = 5971968 * k + 2155760 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 2155760) = 2985984 * k + 1077880 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1077880) = 1492992 * k + 538940 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 538940) = 746496 * k + 269470 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 269470) = 373248 * k + 134735 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (373248 * k + 134735) = 559872 * k + 202103 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 202103) = 839808 * k + 303155 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 303155) = 1259712 * k + 454733 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 454733) = 1889568 * k + 682100 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 682100) = 944784 * k + 341050 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 341050) = 472392 * k + 170525 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 170525) = 708588 * k + 255788 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 255788) = 354294 * k + 127894 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 127894) = 177147 * k + 63947 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (2957 + 8192 * k)) - 1 = 42467328 * k + 15329825 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 15329825) = 63700992 * k + 22994738 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 22994738) = 31850496 * k + 11497369 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 11497369) = 47775744 * k + 17246054 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 17246054) = 23887872 * k + 8623027 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 8623027) = 35831808 * k + 12934541 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 12934541) = 53747712 * k + 19401812 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 19401812) = 26873856 * k + 9700906 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 9700906) = 13436928 * k + 4850453 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 4850453) = 20155392 * k + 7275680 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 7275680) = 10077696 * k + 3637840 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 3637840) = 5038848 * k + 1818920 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 1818920) = 2519424 * k + 909460 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 909460) = 1259712 * k + 454730 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 454730) = 629856 * k + 227365 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 227365) = 944784 * k + 341048 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 341048) = 472392 * k + 170524 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 170524) = 236196 * k + 85262 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 85262) = 118098 * k + 42631 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 42631) = 177147 * k + 63947 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_3854 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (3854 + 8192 * k)) = 531441 * k + 250031 ∧
    shortcutStep^[19] (9 * (82 + 576 * (3854 + 8192 * k)) - 1) = 531441 * k + 250031 := by
  constructor
  · have arg_eq : 82 + 576 * (3854 + 8192 * k) = 4718592 * k + 2219986 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2219986) = 2359296 * k + 1109993 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1109993) = 3538944 * k + 1664990 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1664990) = 1769472 * k + 832495 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 832495) = 2654208 * k + 1248743 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1248743) = 3981312 * k + 1873115 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1873115) = 5971968 * k + 2809673 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 2809673) = 8957952 * k + 4214510 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4214510) = 4478976 * k + 2107255 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2107255) = 6718464 * k + 3160883 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3160883) = 10077696 * k + 4741325 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 4741325) = 15116544 * k + 7111988 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 7111988) = 7558272 * k + 3555994 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3555994) = 3779136 * k + 1777997 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1777997) = 5668704 * k + 2666996 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 2666996) = 2834352 * k + 1333498 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1333498) = 1417176 * k + 666749 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 666749) = 2125764 * k + 1000124 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1000124) = 1062882 * k + 500062 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 500062) = 531441 * k + 250031 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (3854 + 8192 * k)) - 1 = 42467328 * k + 19979873 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 19979873) = 63700992 * k + 29969810 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 29969810) = 31850496 * k + 14984905 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 14984905) = 47775744 * k + 22477358 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 22477358) = 23887872 * k + 11238679 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 11238679) = 35831808 * k + 16858019 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 16858019) = 53747712 * k + 25287029 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 25287029) = 80621568 * k + 37930544 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 37930544) = 40310784 * k + 18965272 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 18965272) = 20155392 * k + 9482636 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 9482636) = 10077696 * k + 4741318 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 4741318) = 5038848 * k + 2370659 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2370659) = 7558272 * k + 3555989 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3555989) = 11337408 * k + 5333984 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 5333984) = 5668704 * k + 2666992 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 2666992) = 2834352 * k + 1333496 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1333496) = 1417176 * k + 666748 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 666748) = 708588 * k + 333374 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 333374) = 354294 * k + 166687 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 166687) = 531441 * k + 250031 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_3878 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (3878 + 8192 * k)) = 531441 * k + 251588 ∧
    shortcutStep^[19] (9 * (82 + 576 * (3878 + 8192 * k)) - 1) = 531441 * k + 251588 := by
  constructor
  · have arg_eq : 82 + 576 * (3878 + 8192 * k) = 4718592 * k + 2233810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2233810) = 2359296 * k + 1116905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1116905) = 3538944 * k + 1675358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1675358) = 1769472 * k + 837679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 837679) = 2654208 * k + 1256519 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1256519) = 3981312 * k + 1884779 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1884779) = 5971968 * k + 2827169 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 2827169) = 8957952 * k + 4240754 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4240754) = 4478976 * k + 2120377 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2120377) = 6718464 * k + 3180566 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3180566) = 3359232 * k + 1590283 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1590283) = 5038848 * k + 2385425 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2385425) = 7558272 * k + 3578138 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3578138) = 3779136 * k + 1789069 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1789069) = 5668704 * k + 2683604 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 2683604) = 2834352 * k + 1341802 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1341802) = 1417176 * k + 670901 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 670901) = 2125764 * k + 1006352 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1006352) = 1062882 * k + 503176 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 503176) = 531441 * k + 251588 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (3878 + 8192 * k)) - 1 = 42467328 * k + 20104289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 20104289) = 63700992 * k + 30156434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 30156434) = 31850496 * k + 15078217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 15078217) = 47775744 * k + 22617326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 22617326) = 23887872 * k + 11308663 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 11308663) = 35831808 * k + 16962995 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 16962995) = 53747712 * k + 25444493 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 25444493) = 80621568 * k + 38166740 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 38166740) = 40310784 * k + 19083370 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 19083370) = 20155392 * k + 9541685 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 9541685) = 30233088 * k + 14312528 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (30233088 * k + 14312528) = 15116544 * k + 7156264 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 7156264) = 7558272 * k + 3578132 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3578132) = 3779136 * k + 1789066 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1789066) = 1889568 * k + 894533 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 894533) = 2834352 * k + 1341800 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1341800) = 1417176 * k + 670900 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 670900) = 708588 * k + 335450 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 335450) = 354294 * k + 167725 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 167725) = 531441 * k + 251588 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_4099 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (4099 + 8192 * k)) = 531441 * k + 265925 ∧
    shortcutStep^[19] (9 * (82 + 576 * (4099 + 8192 * k)) - 1) = 531441 * k + 265925 := by
  constructor
  · have arg_eq : 82 + 576 * (4099 + 8192 * k) = 4718592 * k + 2361106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2361106) = 2359296 * k + 1180553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1180553) = 3538944 * k + 1770830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1770830) = 1769472 * k + 885415 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 885415) = 2654208 * k + 1328123 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1328123) = 3981312 * k + 1992185 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1992185) = 5971968 * k + 2988278 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 2988278) = 2985984 * k + 1494139 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2985984 * k + 1494139) = 4478976 * k + 2241209 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2241209) = 6718464 * k + 3361814 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3361814) = 3359232 * k + 1680907 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1680907) = 5038848 * k + 2521361 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2521361) = 7558272 * k + 3782042 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3782042) = 3779136 * k + 1891021 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1891021) = 5668704 * k + 2836532 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 2836532) = 2834352 * k + 1418266 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1418266) = 1417176 * k + 709133 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 709133) = 2125764 * k + 1063700 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1063700) = 1062882 * k + 531850 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 531850) = 531441 * k + 265925 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (4099 + 8192 * k)) - 1 = 42467328 * k + 21249953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 21249953) = 63700992 * k + 31874930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 31874930) = 31850496 * k + 15937465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 15937465) = 47775744 * k + 23906198 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 23906198) = 23887872 * k + 11953099 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 11953099) = 35831808 * k + 17929649 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 17929649) = 53747712 * k + 26894474 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 26894474) = 26873856 * k + 13447237 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (26873856 * k + 13447237) = 40310784 * k + 20170856 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 20170856) = 20155392 * k + 10085428 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 10085428) = 10077696 * k + 5042714 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 5042714) = 5038848 * k + 2521357 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2521357) = 7558272 * k + 3782036 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 3782036) = 3779136 * k + 1891018 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1891018) = 1889568 * k + 945509 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 945509) = 2834352 * k + 1418264 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1418264) = 1417176 * k + 709132 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 709132) = 708588 * k + 354566 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 354566) = 354294 * k + 177283 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 177283) = 531441 * k + 265925 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_4526 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (4526 + 8192 * k)) = 1594323 * k + 880877 ∧
    shortcutStep^[19] (9 * (82 + 576 * (4526 + 8192 * k)) - 1) = 1594323 * k + 880877 := by
  constructor
  · have arg_eq : 82 + 576 * (4526 + 8192 * k) = 4718592 * k + 2607058 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2607058) = 2359296 * k + 1303529 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1303529) = 3538944 * k + 1955294 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1955294) = 1769472 * k + 977647 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 977647) = 2654208 * k + 1466471 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1466471) = 3981312 * k + 2199707 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2199707) = 5971968 * k + 3299561 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 3299561) = 8957952 * k + 4949342 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4949342) = 4478976 * k + 2474671 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2474671) = 6718464 * k + 3712007 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3712007) = 10077696 * k + 5568011 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 5568011) = 15116544 * k + 8352017 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 8352017) = 22674816 * k + 12528026 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (22674816 * k + 12528026) = 11337408 * k + 6264013 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 6264013) = 17006112 * k + 9396020 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (17006112 * k + 9396020) = 8503056 * k + 4698010 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (8503056 * k + 4698010) = 4251528 * k + 2349005 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 2349005) = 6377292 * k + 3523508 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (6377292 * k + 3523508) = 3188646 * k + 1761754 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (3188646 * k + 1761754) = 1594323 * k + 880877 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (4526 + 8192 * k)) - 1 = 42467328 * k + 23463521 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 23463521) = 63700992 * k + 35195282 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 35195282) = 31850496 * k + 17597641 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 17597641) = 47775744 * k + 26396462 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 26396462) = 23887872 * k + 13198231 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 13198231) = 35831808 * k + 19797347 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 19797347) = 53747712 * k + 29696021 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 29696021) = 80621568 * k + 44544032 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 44544032) = 40310784 * k + 22272016 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 22272016) = 20155392 * k + 11136008 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 11136008) = 10077696 * k + 5568004 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 5568004) = 5038848 * k + 2784002 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2784002) = 2519424 * k + 1392001 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1392001) = 3779136 * k + 2088002 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2088002) = 1889568 * k + 1044001 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1044001) = 2834352 * k + 1566002 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1566002) = 1417176 * k + 783001 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 783001) = 2125764 * k + 1174502 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1174502) = 1062882 * k + 587251 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 587251) = 1594323 * k + 880877 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_4558 (k : ℕ) :
    shortcutStep^[19] (82 + 576 * (4558 + 8192 * k)) = 1594323 * k + 887105 ∧
    shortcutStep^[19] (9 * (82 + 576 * (4558 + 8192 * k)) - 1) = 1594323 * k + 887105 := by
  constructor
  · have arg_eq : 82 + 576 * (4558 + 8192 * k) = 4718592 * k + 2625490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2625490) = 2359296 * k + 1312745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1312745) = 3538944 * k + 1969118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1969118) = 1769472 * k + 984559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 984559) = 2654208 * k + 1476839 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1476839) = 3981312 * k + 2215259 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2215259) = 5971968 * k + 3322889 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (5971968 * k + 3322889) = 8957952 * k + 4984334 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4984334) = 4478976 * k + 2492167 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (4478976 * k + 2492167) = 6718464 * k + 3738251 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3738251) = 10077696 * k + 5607377 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 5607377) = 15116544 * k + 8411066 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (15116544 * k + 8411066) = 7558272 * k + 4205533 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 4205533) = 11337408 * k + 6308300 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 6308300) = 5668704 * k + 3154150 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 3154150) = 2834352 * k + 1577075 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2834352 * k + 1577075) = 4251528 * k + 2365613 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 2365613) = 6377292 * k + 3548420 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (6377292 * k + 3548420) = 3188646 * k + 1774210 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (3188646 * k + 1774210) = 1594323 * k + 887105 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (82 + 576 * (4558 + 8192 * k)) - 1 = 42467328 * k + 23629409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 23629409) = 63700992 * k + 35444114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 35444114) = 31850496 * k + 17722057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 17722057) = 47775744 * k + 26583086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 26583086) = 23887872 * k + 13291543 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 13291543) = 35831808 * k + 19937315 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 19937315) = 53747712 * k + 29905973 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (53747712 * k + 29905973) = 80621568 * k + 44858960 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (80621568 * k + 44858960) = 40310784 * k + 22429480 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (40310784 * k + 22429480) = 20155392 * k + 11214740 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 11214740) = 10077696 * k + 5607370 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 5607370) = 5038848 * k + 2803685 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2803685) = 7558272 * k + 4205528 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 4205528) = 3779136 * k + 2102764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2102764) = 1889568 * k + 1051382 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1051382) = 944784 * k + 525691 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 525691) = 1417176 * k + 788537 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 788537) = 2125764 * k + 1182806 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1182806) = 1062882 * k + 591403 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 591403) = 1594323 * k + 887105 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

end CollatzConjecture.QBDirectMeeting19A
