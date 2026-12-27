import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard1 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard1

open CollatzConjecture.QBDirectMeeting

theorem meet19_1782 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (1782 + 2048 * k)) = 531441 * k + 462653 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (1782 + 2048 * k)) - 1) = 531441 * k + 462653 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1782 + 2048 * k) = 4718592 * k + 4107826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4107826) = 2359296 * k + 2053913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2053913) = 3538944 * k + 3080870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3080870) = 1769472 * k + 1540435 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1540435) = 2654208 * k + 2310653 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2310653) = 3981312 * k + 3465980 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3465980) = 1990656 * k + 1732990 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 1732990) = 995328 * k + 866495 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 866495) = 1492992 * k + 1299743 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1299743) = 2239488 * k + 1949615 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1949615) = 3359232 * k + 2924423 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2924423) = 5038848 * k + 4386635 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4386635) = 7558272 * k + 6579953 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 6579953) = 11337408 * k + 9869930 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (11337408 * k + 9869930) = 5668704 * k + 4934965 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5668704 * k + 4934965) = 8503056 * k + 7402448 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (8503056 * k + 7402448) = 4251528 * k + 3701224 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (4251528 * k + 3701224) = 2125764 * k + 1850612 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1850612) = 1062882 * k + 925306 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 925306) = 531441 * k + 462653 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (1782 + 2048 * k)) - 1 = 42467328 * k + 36970433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 36970433) = 63700992 * k + 55455650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 55455650) = 31850496 * k + 27727825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 27727825) = 47775744 * k + 41591738 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 41591738) = 23887872 * k + 20795869 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 20795869) = 35831808 * k + 31193804 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 31193804) = 17915904 * k + 15596902 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 15596902) = 8957952 * k + 7798451 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 7798451) = 13436928 * k + 11697677 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 11697677) = 20155392 * k + 17546516 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 17546516) = 10077696 * k + 8773258 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 8773258) = 5038848 * k + 4386629 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4386629) = 7558272 * k + 6579944 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (7558272 * k + 6579944) = 3779136 * k + 3289972 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3289972) = 1889568 * k + 1644986 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1644986) = 944784 * k + 822493 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 822493) = 1417176 * k + 1233740 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1233740) = 708588 * k + 616870 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 616870) = 354294 * k + 308435 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 308435) = 531441 * k + 462653 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1822 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (1822 + 2048 * k)) = 531441 * k + 473033 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (1822 + 2048 * k)) - 1) = 531441 * k + 473033 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1822 + 2048 * k) = 4718592 * k + 4199986 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 4199986) = 2359296 * k + 2099993 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 2099993) = 3538944 * k + 3149990 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 3149990) = 1769472 * k + 1574995 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1574995) = 2654208 * k + 2362493 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2362493) = 3981312 * k + 3543740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3543740) = 1990656 * k + 1771870 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 1771870) = 995328 * k + 885935 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 885935) = 1492992 * k + 1328903 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1328903) = 2239488 * k + 1993355 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1993355) = 3359232 * k + 2990033 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2990033) = 5038848 * k + 4485050 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4485050) = 2519424 * k + 2242525 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2242525) = 3779136 * k + 3363788 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 3363788) = 1889568 * k + 1681894 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1681894) = 944784 * k + 840947 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 840947) = 1417176 * k + 1261421 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 1261421) = 2125764 * k + 1892132 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1892132) = 1062882 * k + 946066 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 946066) = 531441 * k + 473033 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (1822 + 2048 * k)) - 1 = 42467328 * k + 37799873 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 37799873) = 63700992 * k + 56699810 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 56699810) = 31850496 * k + 28349905 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 28349905) = 47775744 * k + 42524858 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 42524858) = 23887872 * k + 21262429 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 21262429) = 35831808 * k + 31893644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 31893644) = 17915904 * k + 15946822 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 15946822) = 8957952 * k + 7973411 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 7973411) = 13436928 * k + 11960117 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 11960117) = 20155392 * k + 17940176 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 17940176) = 10077696 * k + 8970088 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 8970088) = 5038848 * k + 4485044 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 4485044) = 2519424 * k + 2242522 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2242522) = 1259712 * k + 1121261 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1121261) = 1889568 * k + 1681892 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1681892) = 944784 * k + 840946 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 840946) = 472392 * k + 420473 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 420473) = 708588 * k + 630710 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 630710) = 354294 * k + 315355 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 315355) = 531441 * k + 473033 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet20_145 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (145 + 4096 * k)) = 177147 * k + 6311 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (145 + 4096 * k)) - 1) = 177147 * k + 6311 := by
  constructor
  · have arg_eq : 2098 + 2304 * (145 + 4096 * k) = 9437184 * k + 336178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 336178) = 4718592 * k + 168089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 168089) = 7077888 * k + 252134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 252134) = 3538944 * k + 126067 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 126067) = 5308416 * k + 189101 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 189101) = 7962624 * k + 283652 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 283652) = 3981312 * k + 141826 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 141826) = 1990656 * k + 70913 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 70913) = 2985984 * k + 106370 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 106370) = 1492992 * k + 53185 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 53185) = 2239488 * k + 79778 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 79778) = 1119744 * k + 39889 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 39889) = 1679616 * k + 59834 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 59834) = 839808 * k + 29917 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 29917) = 1259712 * k + 44876 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 44876) = 629856 * k + 22438 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 22438) = 314928 * k + 11219 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 11219) = 472392 * k + 16829 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 16829) = 708588 * k + 25244 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 25244) = 354294 * k + 12622 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 12622) = 177147 * k + 6311 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (145 + 4096 * k)) - 1 = 84934656 * k + 3025601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 3025601) = 127401984 * k + 4538402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 4538402) = 63700992 * k + 2269201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 2269201) = 95551488 * k + 3403802 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 3403802) = 47775744 * k + 1701901 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 1701901) = 71663616 * k + 2552852 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 2552852) = 35831808 * k + 1276426 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 1276426) = 17915904 * k + 638213 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 638213) = 26873856 * k + 957320 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 957320) = 13436928 * k + 478660 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 478660) = 6718464 * k + 239330 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 239330) = 3359232 * k + 119665 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 119665) = 5038848 * k + 179498 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 179498) = 2519424 * k + 89749 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 89749) = 3779136 * k + 134624 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 134624) = 1889568 * k + 67312 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 67312) = 944784 * k + 33656 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 33656) = 472392 * k + 16828 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 16828) = 236196 * k + 8414 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 8414) = 118098 * k + 4207 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 4207) = 177147 * k + 6311 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_334 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (334 + 4096 * k)) = 531441 * k + 43454 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (334 + 4096 * k)) - 1) = 531441 * k + 43454 := by
  constructor
  · have arg_eq : 2098 + 2304 * (334 + 4096 * k) = 9437184 * k + 771634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 771634) = 4718592 * k + 385817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 385817) = 7077888 * k + 578726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 578726) = 3538944 * k + 289363 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 289363) = 5308416 * k + 434045 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 434045) = 7962624 * k + 651068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 651068) = 3981312 * k + 325534 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 325534) = 1990656 * k + 162767 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 162767) = 2985984 * k + 244151 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 244151) = 4478976 * k + 366227 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 366227) = 6718464 * k + 549341 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 549341) = 10077696 * k + 824012 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 824012) = 5038848 * k + 412006 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 412006) = 2519424 * k + 206003 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 206003) = 3779136 * k + 309005 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 309005) = 5668704 * k + 463508 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 463508) = 2834352 * k + 231754 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 231754) = 1417176 * k + 115877 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 115877) = 2125764 * k + 173816 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 173816) = 1062882 * k + 86908 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 86908) = 531441 * k + 43454 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (334 + 4096 * k)) - 1 = 84934656 * k + 6944705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 6944705) = 127401984 * k + 10417058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 10417058) = 63700992 * k + 5208529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 5208529) = 95551488 * k + 7812794 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 7812794) = 47775744 * k + 3906397 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 3906397) = 71663616 * k + 5859596 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 5859596) = 35831808 * k + 2929798 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 2929798) = 17915904 * k + 1464899 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 1464899) = 26873856 * k + 2197349 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 2197349) = 40310784 * k + 3296024 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 3296024) = 20155392 * k + 1648012 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 1648012) = 10077696 * k + 824006 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 824006) = 5038848 * k + 412003 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 412003) = 7558272 * k + 618005 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 618005) = 11337408 * k + 927008 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 927008) = 5668704 * k + 463504 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 463504) = 2834352 * k + 231752 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 231752) = 1417176 * k + 115876 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 115876) = 708588 * k + 57938 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 57938) = 354294 * k + 28969 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 28969) = 531441 * k + 43454 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_425 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (425 + 4096 * k)) = 531441 * k + 55262 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (425 + 4096 * k)) - 1) = 531441 * k + 55262 := by
  constructor
  · have arg_eq : 2098 + 2304 * (425 + 4096 * k) = 9437184 * k + 981298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 981298) = 4718592 * k + 490649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 490649) = 7077888 * k + 735974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 735974) = 3538944 * k + 367987 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 367987) = 5308416 * k + 551981 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 551981) = 7962624 * k + 827972 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 827972) = 3981312 * k + 413986 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 413986) = 1990656 * k + 206993 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 206993) = 2985984 * k + 310490 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 310490) = 1492992 * k + 155245 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 155245) = 2239488 * k + 232868 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 232868) = 1119744 * k + 116434 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 116434) = 559872 * k + 58217 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (559872 * k + 58217) = 839808 * k + 87326 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 87326) = 419904 * k + 43663 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 43663) = 629856 * k + 65495 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 65495) = 944784 * k + 98243 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 98243) = 1417176 * k + 147365 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 147365) = 2125764 * k + 221048 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 221048) = 1062882 * k + 110524 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 110524) = 531441 * k + 55262 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (425 + 4096 * k)) - 1 = 84934656 * k + 8831681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 8831681) = 127401984 * k + 13247522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 13247522) = 63700992 * k + 6623761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 6623761) = 95551488 * k + 9935642 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 9935642) = 47775744 * k + 4967821 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 4967821) = 71663616 * k + 7451732 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 7451732) = 35831808 * k + 3725866 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 3725866) = 17915904 * k + 1862933 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 1862933) = 26873856 * k + 2794400 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 2794400) = 13436928 * k + 1397200 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 1397200) = 6718464 * k + 698600 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 698600) = 3359232 * k + 349300 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 349300) = 1679616 * k + 174650 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 174650) = 839808 * k + 87325 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 87325) = 1259712 * k + 130988 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 130988) = 629856 * k + 65494 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 65494) = 314928 * k + 32747 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 32747) = 472392 * k + 49121 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 49121) = 708588 * k + 73682 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 73682) = 354294 * k + 36841 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 36841) = 531441 * k + 55262 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_430 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (430 + 4096 * k)) = 531441 * k + 55910 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (430 + 4096 * k)) - 1) = 531441 * k + 55910 := by
  constructor
  · have arg_eq : 2098 + 2304 * (430 + 4096 * k) = 9437184 * k + 992818 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 992818) = 4718592 * k + 496409 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 496409) = 7077888 * k + 744614 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 744614) = 3538944 * k + 372307 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 372307) = 5308416 * k + 558461 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 558461) = 7962624 * k + 837692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 837692) = 3981312 * k + 418846 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 418846) = 1990656 * k + 209423 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 209423) = 2985984 * k + 314135 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 314135) = 4478976 * k + 471203 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 471203) = 6718464 * k + 706805 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 706805) = 10077696 * k + 1060208 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1060208) = 5038848 * k + 530104 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 530104) = 2519424 * k + 265052 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 265052) = 1259712 * k + 132526 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 132526) = 629856 * k + 66263 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 66263) = 944784 * k + 99395 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 99395) = 1417176 * k + 149093 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 149093) = 2125764 * k + 223640 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 223640) = 1062882 * k + 111820 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 111820) = 531441 * k + 55910 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (430 + 4096 * k)) - 1 = 84934656 * k + 8935361 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 8935361) = 127401984 * k + 13403042 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 13403042) = 63700992 * k + 6701521 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 6701521) = 95551488 * k + 10052282 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 10052282) = 47775744 * k + 5026141 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 5026141) = 71663616 * k + 7539212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 7539212) = 35831808 * k + 3769606 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 3769606) = 17915904 * k + 1884803 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 1884803) = 26873856 * k + 2827205 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 2827205) = 40310784 * k + 4240808 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 4240808) = 20155392 * k + 2120404 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 2120404) = 10077696 * k + 1060202 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1060202) = 5038848 * k + 530101 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 530101) = 7558272 * k + 795152 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 795152) = 3779136 * k + 397576 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 397576) = 1889568 * k + 198788 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 198788) = 944784 * k + 99394 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 99394) = 472392 * k + 49697 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 49697) = 708588 * k + 74546 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 74546) = 354294 * k + 37273 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 37273) = 531441 * k + 55910 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_973 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (973 + 4096 * k)) = 531441 * k + 126362 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (973 + 4096 * k)) - 1) = 531441 * k + 126362 := by
  constructor
  · have arg_eq : 2098 + 2304 * (973 + 4096 * k) = 9437184 * k + 2243890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2243890) = 4718592 * k + 1121945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1121945) = 7077888 * k + 1682918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1682918) = 3538944 * k + 841459 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 841459) = 5308416 * k + 1262189 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1262189) = 7962624 * k + 1893284 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1893284) = 3981312 * k + 946642 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 946642) = 1990656 * k + 473321 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 473321) = 2985984 * k + 709982 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 709982) = 1492992 * k + 354991 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 354991) = 2239488 * k + 532487 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 532487) = 3359232 * k + 798731 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 798731) = 5038848 * k + 1198097 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1198097) = 7558272 * k + 1797146 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1797146) = 3779136 * k + 898573 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 898573) = 5668704 * k + 1347860 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1347860) = 2834352 * k + 673930 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 673930) = 1417176 * k + 336965 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 336965) = 2125764 * k + 505448 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 505448) = 1062882 * k + 252724 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 252724) = 531441 * k + 126362 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (973 + 4096 * k)) - 1 = 84934656 * k + 20195009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 20195009) = 127401984 * k + 30292514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 30292514) = 63700992 * k + 15146257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 15146257) = 95551488 * k + 22719386 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 22719386) = 47775744 * k + 11359693 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 11359693) = 71663616 * k + 17039540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 17039540) = 35831808 * k + 8519770 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 8519770) = 17915904 * k + 4259885 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4259885) = 26873856 * k + 6389828 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 6389828) = 13436928 * k + 3194914 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3194914) = 6718464 * k + 1597457 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1597457) = 10077696 * k + 2396186 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 2396186) = 5038848 * k + 1198093 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1198093) = 7558272 * k + 1797140 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1797140) = 3779136 * k + 898570 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 898570) = 1889568 * k + 449285 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 449285) = 2834352 * k + 673928 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 673928) = 1417176 * k + 336964 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 336964) = 708588 * k + 168482 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 168482) = 354294 * k + 84241 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 84241) = 531441 * k + 126362 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1057 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1057 + 4096 * k)) = 531441 * k + 137261 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1057 + 4096 * k)) - 1) = 531441 * k + 137261 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1057 + 4096 * k) = 9437184 * k + 2437426 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2437426) = 4718592 * k + 1218713 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1218713) = 7077888 * k + 1828070 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1828070) = 3538944 * k + 914035 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 914035) = 5308416 * k + 1371053 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1371053) = 7962624 * k + 2056580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2056580) = 3981312 * k + 1028290 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1028290) = 1990656 * k + 514145 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 514145) = 2985984 * k + 771218 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 771218) = 1492992 * k + 385609 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 385609) = 2239488 * k + 578414 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 578414) = 1119744 * k + 289207 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 289207) = 1679616 * k + 433811 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 433811) = 2519424 * k + 650717 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 650717) = 3779136 * k + 976076 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 976076) = 1889568 * k + 488038 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 488038) = 944784 * k + 244019 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 244019) = 1417176 * k + 366029 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 366029) = 2125764 * k + 549044 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 549044) = 1062882 * k + 274522 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 274522) = 531441 * k + 137261 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1057 + 4096 * k)) - 1 = 84934656 * k + 21936833 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 21936833) = 127401984 * k + 32905250 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 32905250) = 63700992 * k + 16452625 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 16452625) = 95551488 * k + 24678938 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 24678938) = 47775744 * k + 12339469 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 12339469) = 71663616 * k + 18509204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 18509204) = 35831808 * k + 9254602 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 9254602) = 17915904 * k + 4627301 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4627301) = 26873856 * k + 6940952 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 6940952) = 13436928 * k + 3470476 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3470476) = 6718464 * k + 1735238 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1735238) = 3359232 * k + 867619 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 867619) = 5038848 * k + 1301429 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1301429) = 7558272 * k + 1952144 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1952144) = 3779136 * k + 976072 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 976072) = 1889568 * k + 488036 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 488036) = 944784 * k + 244018 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 244018) = 472392 * k + 122009 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 122009) = 708588 * k + 183014 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 183014) = 354294 * k + 91507 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 91507) = 531441 * k + 137261 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1065 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1065 + 4096 * k)) = 177147 * k + 46100 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1065 + 4096 * k)) - 1) = 177147 * k + 46100 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1065 + 4096 * k) = 9437184 * k + 2455858 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2455858) = 4718592 * k + 1227929 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1227929) = 7077888 * k + 1841894 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1841894) = 3538944 * k + 920947 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 920947) = 5308416 * k + 1381421 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1381421) = 7962624 * k + 2072132 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2072132) = 3981312 * k + 1036066 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1036066) = 1990656 * k + 518033 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 518033) = 2985984 * k + 777050 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 777050) = 1492992 * k + 388525 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 388525) = 2239488 * k + 582788 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 582788) = 1119744 * k + 291394 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 291394) = 559872 * k + 145697 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (559872 * k + 145697) = 839808 * k + 218546 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 218546) = 419904 * k + 109273 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 109273) = 629856 * k + 163910 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 163910) = 314928 * k + 81955 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 81955) = 472392 * k + 122933 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 122933) = 708588 * k + 184400 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 184400) = 354294 * k + 92200 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 92200) = 177147 * k + 46100 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1065 + 4096 * k)) - 1 = 84934656 * k + 22102721 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 22102721) = 127401984 * k + 33154082 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 33154082) = 63700992 * k + 16577041 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 16577041) = 95551488 * k + 24865562 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 24865562) = 47775744 * k + 12432781 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 12432781) = 71663616 * k + 18649172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 18649172) = 35831808 * k + 9324586 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 9324586) = 17915904 * k + 4662293 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4662293) = 26873856 * k + 6993440 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 6993440) = 13436928 * k + 3496720 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3496720) = 6718464 * k + 1748360 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1748360) = 3359232 * k + 874180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 874180) = 1679616 * k + 437090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 437090) = 839808 * k + 218545 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 218545) = 1259712 * k + 327818 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 327818) = 629856 * k + 163909 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 163909) = 944784 * k + 245864 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 245864) = 472392 * k + 122932 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 122932) = 236196 * k + 61466 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 61466) = 118098 * k + 30733 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 30733) = 177147 * k + 46100 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1182 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1182 + 4096 * k)) = 531441 * k + 153479 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1182 + 4096 * k)) - 1) = 531441 * k + 153479 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1182 + 4096 * k) = 9437184 * k + 2725426 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2725426) = 4718592 * k + 1362713 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1362713) = 7077888 * k + 2044070 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2044070) = 3538944 * k + 1022035 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1022035) = 5308416 * k + 1533053 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1533053) = 7962624 * k + 2299580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2299580) = 3981312 * k + 1149790 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1149790) = 1990656 * k + 574895 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 574895) = 2985984 * k + 862343 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 862343) = 4478976 * k + 1293515 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1293515) = 6718464 * k + 1940273 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1940273) = 10077696 * k + 2910410 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 2910410) = 5038848 * k + 1455205 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1455205) = 7558272 * k + 2182808 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2182808) = 3779136 * k + 1091404 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1091404) = 1889568 * k + 545702 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 545702) = 944784 * k + 272851 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 272851) = 1417176 * k + 409277 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 409277) = 2125764 * k + 613916 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 613916) = 1062882 * k + 306958 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 306958) = 531441 * k + 153479 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1182 + 4096 * k)) - 1 = 84934656 * k + 24528833 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 24528833) = 127401984 * k + 36793250 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 36793250) = 63700992 * k + 18396625 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 18396625) = 95551488 * k + 27594938 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 27594938) = 47775744 * k + 13797469 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 13797469) = 71663616 * k + 20696204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 20696204) = 35831808 * k + 10348102 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 10348102) = 17915904 * k + 5174051 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 5174051) = 26873856 * k + 7761077 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 7761077) = 40310784 * k + 11641616 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 11641616) = 20155392 * k + 5820808 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 5820808) = 10077696 * k + 2910404 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 2910404) = 5038848 * k + 1455202 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1455202) = 2519424 * k + 727601 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 727601) = 3779136 * k + 1091402 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1091402) = 1889568 * k + 545701 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 545701) = 2834352 * k + 818552 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 818552) = 1417176 * k + 409276 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 409276) = 708588 * k + 204638 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 204638) = 354294 * k + 102319 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 102319) = 531441 * k + 153479 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1201 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1201 + 4096 * k)) = 531441 * k + 155945 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1201 + 4096 * k)) - 1) = 531441 * k + 155945 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1201 + 4096 * k) = 9437184 * k + 2769202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2769202) = 4718592 * k + 1384601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1384601) = 7077888 * k + 2076902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2076902) = 3538944 * k + 1038451 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1038451) = 5308416 * k + 1557677 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1557677) = 7962624 * k + 2336516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2336516) = 3981312 * k + 1168258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1168258) = 1990656 * k + 584129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 584129) = 2985984 * k + 876194 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 876194) = 1492992 * k + 438097 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 438097) = 2239488 * k + 657146 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 657146) = 1119744 * k + 328573 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 328573) = 1679616 * k + 492860 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 492860) = 839808 * k + 246430 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 246430) = 419904 * k + 123215 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 123215) = 629856 * k + 184823 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 184823) = 944784 * k + 277235 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 277235) = 1417176 * k + 415853 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 415853) = 2125764 * k + 623780 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 623780) = 1062882 * k + 311890 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 311890) = 531441 * k + 155945 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1201 + 4096 * k)) - 1 = 84934656 * k + 24922817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 24922817) = 127401984 * k + 37384226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 37384226) = 63700992 * k + 18692113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 18692113) = 95551488 * k + 28038170 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 28038170) = 47775744 * k + 14019085 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 14019085) = 71663616 * k + 21028628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 21028628) = 35831808 * k + 10514314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 10514314) = 17915904 * k + 5257157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 5257157) = 26873856 * k + 7885736 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 7885736) = 13436928 * k + 3942868 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3942868) = 6718464 * k + 1971434 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1971434) = 3359232 * k + 985717 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 985717) = 5038848 * k + 1478576 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1478576) = 2519424 * k + 739288 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 739288) = 1259712 * k + 369644 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 369644) = 629856 * k + 184822 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 184822) = 314928 * k + 92411 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 92411) = 472392 * k + 138617 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 138617) = 708588 * k + 207926 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 207926) = 354294 * k + 103963 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 103963) = 531441 * k + 155945 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1373 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1373 + 4096 * k)) = 1594323 * k + 534782 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1373 + 4096 * k)) - 1) = 1594323 * k + 534782 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1373 + 4096 * k) = 9437184 * k + 3165490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3165490) = 4718592 * k + 1582745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1582745) = 7077888 * k + 2374118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2374118) = 3538944 * k + 1187059 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1187059) = 5308416 * k + 1780589 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1780589) = 7962624 * k + 2670884 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2670884) = 3981312 * k + 1335442 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1335442) = 1990656 * k + 667721 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 667721) = 2985984 * k + 1001582 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1001582) = 1492992 * k + 500791 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 500791) = 2239488 * k + 751187 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 751187) = 3359232 * k + 1126781 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1126781) = 5038848 * k + 1690172 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1690172) = 2519424 * k + 845086 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 845086) = 1259712 * k + 422543 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 422543) = 1889568 * k + 633815 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 633815) = 2834352 * k + 950723 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 950723) = 4251528 * k + 1426085 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1426085) = 6377292 * k + 2139128 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2139128) = 3188646 * k + 1069564 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1069564) = 1594323 * k + 534782 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1373 + 4096 * k)) - 1 = 84934656 * k + 28489409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 28489409) = 127401984 * k + 42734114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 42734114) = 63700992 * k + 21367057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 21367057) = 95551488 * k + 32050586 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 32050586) = 47775744 * k + 16025293 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 16025293) = 71663616 * k + 24037940 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 24037940) = 35831808 * k + 12018970 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 12018970) = 17915904 * k + 6009485 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 6009485) = 26873856 * k + 9014228 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 9014228) = 13436928 * k + 4507114 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4507114) = 6718464 * k + 2253557 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2253557) = 10077696 * k + 3380336 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3380336) = 5038848 * k + 1690168 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1690168) = 2519424 * k + 845084 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 845084) = 1259712 * k + 422542 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 422542) = 629856 * k + 211271 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 211271) = 944784 * k + 316907 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 316907) = 1417176 * k + 475361 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 475361) = 2125764 * k + 713042 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 713042) = 1062882 * k + 356521 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 356521) = 1594323 * k + 534782 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1481 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1481 + 4096 * k)) = 1594323 * k + 576821 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1481 + 4096 * k)) - 1) = 1594323 * k + 576821 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1481 + 4096 * k) = 9437184 * k + 3414322 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3414322) = 4718592 * k + 1707161 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1707161) = 7077888 * k + 2560742 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2560742) = 3538944 * k + 1280371 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1280371) = 5308416 * k + 1920557 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1920557) = 7962624 * k + 2880836 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2880836) = 3981312 * k + 1440418 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1440418) = 1990656 * k + 720209 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 720209) = 2985984 * k + 1080314 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1080314) = 1492992 * k + 540157 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 540157) = 2239488 * k + 810236 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 810236) = 1119744 * k + 405118 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 405118) = 559872 * k + 202559 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (559872 * k + 202559) = 839808 * k + 303839 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 303839) = 1259712 * k + 455759 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 455759) = 1889568 * k + 683639 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 683639) = 2834352 * k + 1025459 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1025459) = 4251528 * k + 1538189 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1538189) = 6377292 * k + 2307284 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2307284) = 3188646 * k + 1153642 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1153642) = 1594323 * k + 576821 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1481 + 4096 * k)) - 1 = 84934656 * k + 30728897 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 30728897) = 127401984 * k + 46093346 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 46093346) = 63700992 * k + 23046673 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 23046673) = 95551488 * k + 34570010 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 34570010) = 47775744 * k + 17285005 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 17285005) = 71663616 * k + 25927508 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 25927508) = 35831808 * k + 12963754 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 12963754) = 17915904 * k + 6481877 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 6481877) = 26873856 * k + 9722816 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 9722816) = 13436928 * k + 4861408 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4861408) = 6718464 * k + 2430704 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2430704) = 3359232 * k + 1215352 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1215352) = 1679616 * k + 607676 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 607676) = 839808 * k + 303838 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 303838) = 419904 * k + 151919 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 151919) = 629856 * k + 227879 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 227879) = 944784 * k + 341819 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 341819) = 1417176 * k + 512729 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 512729) = 2125764 * k + 769094 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 769094) = 1062882 * k + 384547 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 384547) = 1594323 * k + 576821 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1841 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (1841 + 4096 * k)) = 177147 * k + 79661 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (1841 + 4096 * k)) - 1) = 177147 * k + 79661 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1841 + 4096 * k) = 9437184 * k + 4243762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4243762) = 4718592 * k + 2121881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2121881) = 7077888 * k + 3182822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3182822) = 3538944 * k + 1591411 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1591411) = 5308416 * k + 2387117 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2387117) = 7962624 * k + 3580676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3580676) = 3981312 * k + 1790338 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 1790338) = 1990656 * k + 895169 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 895169) = 2985984 * k + 1342754 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1342754) = 1492992 * k + 671377 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 671377) = 2239488 * k + 1007066 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1007066) = 1119744 * k + 503533 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 503533) = 1679616 * k + 755300 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 755300) = 839808 * k + 377650 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 377650) = 419904 * k + 188825 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 188825) = 629856 * k + 283238 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 283238) = 314928 * k + 141619 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 141619) = 472392 * k + 212429 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 212429) = 708588 * k + 318644 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 318644) = 354294 * k + 159322 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 159322) = 177147 * k + 79661 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (1841 + 4096 * k)) - 1 = 84934656 * k + 38193857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 38193857) = 127401984 * k + 57290786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 57290786) = 63700992 * k + 28645393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 28645393) = 95551488 * k + 42968090 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 42968090) = 47775744 * k + 21484045 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 21484045) = 71663616 * k + 32226068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 32226068) = 35831808 * k + 16113034 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 16113034) = 17915904 * k + 8056517 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 8056517) = 26873856 * k + 12084776 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 12084776) = 13436928 * k + 6042388 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6042388) = 6718464 * k + 3021194 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3021194) = 3359232 * k + 1510597 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1510597) = 5038848 * k + 2265896 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2265896) = 2519424 * k + 1132948 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1132948) = 1259712 * k + 566474 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 566474) = 629856 * k + 283237 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 283237) = 944784 * k + 424856 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 424856) = 472392 * k + 212428 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 212428) = 236196 * k + 106214 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 106214) = 118098 * k + 53107 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 53107) = 177147 * k + 79661 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2163 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2163 + 4096 * k)) = 59049 * k + 31196 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2163 + 4096 * k)) - 1) = 59049 * k + 31196 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2163 + 4096 * k) = 9437184 * k + 4985650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4985650) = 4718592 * k + 2492825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2492825) = 7077888 * k + 3739238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3739238) = 3538944 * k + 1869619 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1869619) = 5308416 * k + 2804429 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2804429) = 7962624 * k + 4206644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4206644) = 3981312 * k + 2103322 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2103322) = 1990656 * k + 1051661 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1051661) = 2985984 * k + 1577492 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1577492) = 1492992 * k + 788746 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 788746) = 746496 * k + 394373 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (746496 * k + 394373) = 1119744 * k + 591560 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 591560) = 559872 * k + 295780 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (559872 * k + 295780) = 279936 * k + 147890 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (279936 * k + 147890) = 139968 * k + 73945 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (139968 * k + 73945) = 209952 * k + 110918 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (209952 * k + 110918) = 104976 * k + 55459 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (104976 * k + 55459) = 157464 * k + 83189 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (157464 * k + 83189) = 236196 * k + 124784 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 124784) = 118098 * k + 62392 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 62392) = 59049 * k + 31196 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2163 + 4096 * k)) - 1 = 84934656 * k + 44870849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 44870849) = 127401984 * k + 67306274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 67306274) = 63700992 * k + 33653137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 33653137) = 95551488 * k + 50479706 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 50479706) = 47775744 * k + 25239853 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 25239853) = 71663616 * k + 37859780 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 37859780) = 35831808 * k + 18929890 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 18929890) = 17915904 * k + 9464945 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 9464945) = 26873856 * k + 14197418 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 14197418) = 13436928 * k + 7098709 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7098709) = 20155392 * k + 10648064 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 10648064) = 10077696 * k + 5324032 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5324032) = 5038848 * k + 2662016 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2662016) = 2519424 * k + 1331008 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1331008) = 1259712 * k + 665504 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 665504) = 629856 * k + 332752 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 332752) = 314928 * k + 166376 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 166376) = 157464 * k + 83188 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (157464 * k + 83188) = 78732 * k + 41594 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (78732 * k + 41594) = 39366 * k + 20797 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (39366 * k + 20797) = 59049 * k + 31196 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end CollatzConjecture.OddMeeting23Shard1
