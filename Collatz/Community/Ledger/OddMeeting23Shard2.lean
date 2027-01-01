import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard2 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard2

open CollatzConjecture.QBDirectMeeting

theorem meet20_2294 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2294 + 4096 * k)) = 1594323 * k + 893270 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2294 + 4096 * k)) - 1) = 1594323 * k + 893270 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2294 + 4096 * k) = 9437184 * k + 5287474 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5287474) = 4718592 * k + 2643737 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2643737) = 7077888 * k + 3965606 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3965606) = 3538944 * k + 1982803 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1982803) = 5308416 * k + 2974205 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2974205) = 7962624 * k + 4461308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4461308) = 3981312 * k + 2230654 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2230654) = 1990656 * k + 1115327 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1115327) = 2985984 * k + 1672991 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1672991) = 4478976 * k + 2509487 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2509487) = 6718464 * k + 3764231 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3764231) = 10077696 * k + 5646347 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5646347) = 15116544 * k + 8469521 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 8469521) = 22674816 * k + 12704282 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 12704282) = 11337408 * k + 6352141 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 6352141) = 17006112 * k + 9528212 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 9528212) = 8503056 * k + 4764106 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 4764106) = 4251528 * k + 2382053 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2382053) = 6377292 * k + 3573080 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3573080) = 3188646 * k + 1786540 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1786540) = 1594323 * k + 893270 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2294 + 4096 * k)) - 1 = 84934656 * k + 47587265 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 47587265) = 127401984 * k + 71380898 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 71380898) = 63700992 * k + 35690449 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 35690449) = 95551488 * k + 53535674 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 53535674) = 47775744 * k + 26767837 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 26767837) = 71663616 * k + 40151756 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 40151756) = 35831808 * k + 20075878 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 20075878) = 17915904 * k + 10037939 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 10037939) = 26873856 * k + 15056909 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 15056909) = 40310784 * k + 22585364 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 22585364) = 20155392 * k + 11292682 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 11292682) = 10077696 * k + 5646341 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5646341) = 15116544 * k + 8469512 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 8469512) = 7558272 * k + 4234756 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4234756) = 3779136 * k + 2117378 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2117378) = 1889568 * k + 1058689 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1058689) = 2834352 * k + 1588034 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1588034) = 1417176 * k + 794017 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 794017) = 2125764 * k + 1191026 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1191026) = 1062882 * k + 595513 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 595513) = 1594323 * k + 893270 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2334 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2334 + 4096 * k)) = 1594323 * k + 908840 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2334 + 4096 * k)) - 1) = 1594323 * k + 908840 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2334 + 4096 * k) = 9437184 * k + 5379634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5379634) = 4718592 * k + 2689817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2689817) = 7077888 * k + 4034726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4034726) = 3538944 * k + 2017363 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2017363) = 5308416 * k + 3026045 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3026045) = 7962624 * k + 4539068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4539068) = 3981312 * k + 2269534 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2269534) = 1990656 * k + 1134767 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1134767) = 2985984 * k + 1702151 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1702151) = 4478976 * k + 2553227 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2553227) = 6718464 * k + 3829841 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3829841) = 10077696 * k + 5744762 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5744762) = 5038848 * k + 2872381 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2872381) = 7558272 * k + 4308572 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4308572) = 3779136 * k + 2154286 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2154286) = 1889568 * k + 1077143 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1077143) = 2834352 * k + 1615715 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1615715) = 4251528 * k + 2423573 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2423573) = 6377292 * k + 3635360 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3635360) = 3188646 * k + 1817680 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1817680) = 1594323 * k + 908840 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2334 + 4096 * k)) - 1 = 84934656 * k + 48416705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 48416705) = 127401984 * k + 72625058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 72625058) = 63700992 * k + 36312529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 36312529) = 95551488 * k + 54468794 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 54468794) = 47775744 * k + 27234397 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 27234397) = 71663616 * k + 40851596 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 40851596) = 35831808 * k + 20425798 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 20425798) = 17915904 * k + 10212899 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 10212899) = 26873856 * k + 15319349 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 15319349) = 40310784 * k + 22979024 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 22979024) = 20155392 * k + 11489512 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 11489512) = 10077696 * k + 5744756 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5744756) = 5038848 * k + 2872378 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2872378) = 2519424 * k + 1436189 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1436189) = 3779136 * k + 2154284 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2154284) = 1889568 * k + 1077142 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1077142) = 944784 * k + 538571 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 538571) = 1417176 * k + 807857 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 807857) = 2125764 * k + 1211786 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1211786) = 1062882 * k + 605893 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 605893) = 1594323 * k + 908840 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2581 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2581 + 4096 * k)) = 177147 * k + 111665 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2581 + 4096 * k)) - 1) = 177147 * k + 111665 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2581 + 4096 * k) = 9437184 * k + 5948722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5948722) = 4718592 * k + 2974361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2974361) = 7077888 * k + 4461542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4461542) = 3538944 * k + 2230771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2230771) = 5308416 * k + 3346157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3346157) = 7962624 * k + 5019236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5019236) = 3981312 * k + 2509618 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2509618) = 1990656 * k + 1254809 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1254809) = 2985984 * k + 1882214 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1882214) = 1492992 * k + 941107 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 941107) = 2239488 * k + 1411661 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1411661) = 3359232 * k + 2117492 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2117492) = 1679616 * k + 1058746 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1058746) = 839808 * k + 529373 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 529373) = 1259712 * k + 794060 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 794060) = 629856 * k + 397030 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 397030) = 314928 * k + 198515 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 198515) = 472392 * k + 297773 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 297773) = 708588 * k + 446660 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 446660) = 354294 * k + 223330 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 223330) = 177147 * k + 111665 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2581 + 4096 * k)) - 1 = 84934656 * k + 53538497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 53538497) = 127401984 * k + 80307746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 80307746) = 63700992 * k + 40153873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 40153873) = 95551488 * k + 60230810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 60230810) = 47775744 * k + 30115405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 30115405) = 71663616 * k + 45173108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 45173108) = 35831808 * k + 22586554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 22586554) = 17915904 * k + 11293277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 11293277) = 26873856 * k + 16939916 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 16939916) = 13436928 * k + 8469958 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 8469958) = 6718464 * k + 4234979 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4234979) = 10077696 * k + 6352469 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6352469) = 15116544 * k + 9528704 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 9528704) = 7558272 * k + 4764352 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4764352) = 3779136 * k + 2382176 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2382176) = 1889568 * k + 1191088 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1191088) = 944784 * k + 595544 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 595544) = 472392 * k + 297772 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 297772) = 236196 * k + 148886 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 148886) = 118098 * k + 74443 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 74443) = 177147 * k + 111665 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2621 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2621 + 4096 * k)) = 531441 * k + 340184 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2621 + 4096 * k)) - 1) = 531441 * k + 340184 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2621 + 4096 * k) = 9437184 * k + 6040882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6040882) = 4718592 * k + 3020441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3020441) = 7077888 * k + 4530662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4530662) = 3538944 * k + 2265331 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2265331) = 5308416 * k + 3397997 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3397997) = 7962624 * k + 5096996 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5096996) = 3981312 * k + 2548498 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2548498) = 1990656 * k + 1274249 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1274249) = 2985984 * k + 1911374 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1911374) = 1492992 * k + 955687 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 955687) = 2239488 * k + 1433531 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1433531) = 3359232 * k + 2150297 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2150297) = 5038848 * k + 3225446 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3225446) = 2519424 * k + 1612723 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1612723) = 3779136 * k + 2419085 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2419085) = 5668704 * k + 3628628 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3628628) = 2834352 * k + 1814314 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1814314) = 1417176 * k + 907157 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 907157) = 2125764 * k + 1360736 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1360736) = 1062882 * k + 680368 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 680368) = 531441 * k + 340184 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2621 + 4096 * k)) - 1 = 84934656 * k + 54367937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 54367937) = 127401984 * k + 81551906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 81551906) = 63700992 * k + 40775953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 40775953) = 95551488 * k + 61163930 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 61163930) = 47775744 * k + 30581965 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 30581965) = 71663616 * k + 45872948 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 45872948) = 35831808 * k + 22936474 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 22936474) = 17915904 * k + 11468237 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 11468237) = 26873856 * k + 17202356 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 17202356) = 13436928 * k + 8601178 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 8601178) = 6718464 * k + 4300589 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4300589) = 10077696 * k + 6450884 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6450884) = 5038848 * k + 3225442 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3225442) = 2519424 * k + 1612721 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1612721) = 3779136 * k + 2419082 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2419082) = 1889568 * k + 1209541 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1209541) = 2834352 * k + 1814312 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1814312) = 1417176 * k + 907156 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 907156) = 708588 * k + 453578 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 453578) = 354294 * k + 226789 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 226789) = 531441 * k + 340184 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2717 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2717 + 4096 * k)) = 531441 * k + 352640 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2717 + 4096 * k)) - 1) = 531441 * k + 352640 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2717 + 4096 * k) = 9437184 * k + 6262066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6262066) = 4718592 * k + 3131033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3131033) = 7077888 * k + 4696550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4696550) = 3538944 * k + 2348275 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2348275) = 5308416 * k + 3522413 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3522413) = 7962624 * k + 5283620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5283620) = 3981312 * k + 2641810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2641810) = 1990656 * k + 1320905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1320905) = 2985984 * k + 1981358 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1981358) = 1492992 * k + 990679 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 990679) = 2239488 * k + 1486019 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1486019) = 3359232 * k + 2229029 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2229029) = 5038848 * k + 3343544 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3343544) = 2519424 * k + 1671772 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1671772) = 1259712 * k + 835886 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 835886) = 629856 * k + 417943 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 417943) = 944784 * k + 626915 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 626915) = 1417176 * k + 940373 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 940373) = 2125764 * k + 1410560 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1410560) = 1062882 * k + 705280 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 705280) = 531441 * k + 352640 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2717 + 4096 * k)) - 1 = 84934656 * k + 56358593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 56358593) = 127401984 * k + 84537890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 84537890) = 63700992 * k + 42268945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 42268945) = 95551488 * k + 63403418 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 63403418) = 47775744 * k + 31701709 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 31701709) = 71663616 * k + 47552564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 47552564) = 35831808 * k + 23776282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 23776282) = 17915904 * k + 11888141 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 11888141) = 26873856 * k + 17832212 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 17832212) = 13436928 * k + 8916106 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 8916106) = 6718464 * k + 4458053 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4458053) = 10077696 * k + 6687080 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6687080) = 5038848 * k + 3343540 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3343540) = 2519424 * k + 1671770 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1671770) = 1259712 * k + 835885 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 835885) = 1889568 * k + 1253828 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1253828) = 944784 * k + 626914 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 626914) = 472392 * k + 313457 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 313457) = 708588 * k + 470186 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 470186) = 354294 * k + 235093 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 235093) = 531441 * k + 352640 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2905 (k : ℕ) :
    shortcutStep^[20] (2098 + 2304 * (2905 + 4096 * k)) = 177147 * k + 125678 ∧
    shortcutStep^[20] (9 * (2098 + 2304 * (2905 + 4096 * k)) - 1) = 177147 * k + 125678 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2905 + 4096 * k) = 9437184 * k + 6695218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6695218) = 4718592 * k + 3347609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3347609) = 7077888 * k + 5021414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 5021414) = 3538944 * k + 2510707 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2510707) = 5308416 * k + 3766061 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3766061) = 7962624 * k + 5649092 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5649092) = 3981312 * k + 2824546 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (3981312 * k + 2824546) = 1990656 * k + 1412273 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1990656 * k + 1412273) = 2985984 * k + 2118410 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2118410) = 1492992 * k + 1059205 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 1059205) = 2239488 * k + 1588808 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1588808) = 1119744 * k + 794404 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 794404) = 559872 * k + 397202 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (559872 * k + 397202) = 279936 * k + 198601 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (279936 * k + 198601) = 419904 * k + 297902 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 297902) = 209952 * k + 148951 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (209952 * k + 148951) = 314928 * k + 223427 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 223427) = 472392 * k + 335141 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 335141) = 708588 * k + 502712 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 502712) = 354294 * k + 251356 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 251356) = 177147 * k + 125678 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (2098 + 2304 * (2905 + 4096 * k)) - 1 = 84934656 * k + 60256961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 60256961) = 127401984 * k + 90385442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 90385442) = 63700992 * k + 45192721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 45192721) = 95551488 * k + 67789082 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 67789082) = 47775744 * k + 33894541 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 33894541) = 71663616 * k + 50841812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 50841812) = 35831808 * k + 25420906 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (35831808 * k + 25420906) = 17915904 * k + 12710453 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 12710453) = 26873856 * k + 19065680 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 19065680) = 13436928 * k + 9532840 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9532840) = 6718464 * k + 4766420 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4766420) = 3359232 * k + 2383210 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2383210) = 1679616 * k + 1191605 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1191605) = 2519424 * k + 1787408 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1787408) = 1259712 * k + 893704 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 893704) = 629856 * k + 446852 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 446852) = 314928 * k + 223426 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 223426) = 157464 * k + 111713 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (157464 * k + 111713) = 236196 * k + 167570 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 167570) = 118098 * k + 83785 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 83785) = 177147 * k + 125678 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet21_41 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (41 + 8192 * k)) = 531441 * k + 2720 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (41 + 8192 * k)) - 1) = 531441 * k + 2720 := by
  constructor
  · have arg_eq : 2098 + 2304 * (41 + 8192 * k) = 18874368 * k + 96562 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 96562) = 9437184 * k + 48281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 48281) = 14155776 * k + 72422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 72422) = 7077888 * k + 36211 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 36211) = 10616832 * k + 54317 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 54317) = 15925248 * k + 81476 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 81476) = 7962624 * k + 40738 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 40738) = 3981312 * k + 20369 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 20369) = 5971968 * k + 30554 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 30554) = 2985984 * k + 15277 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 15277) = 4478976 * k + 22916 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 22916) = 2239488 * k + 11458 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 11458) = 1119744 * k + 5729 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 5729) = 1679616 * k + 8594 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 8594) = 839808 * k + 4297 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 4297) = 1259712 * k + 6446 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 6446) = 629856 * k + 3223 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 3223) = 944784 * k + 4835 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 4835) = 1417176 * k + 7253 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 7253) = 2125764 * k + 10880 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 10880) = 1062882 * k + 5440 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 5440) = 531441 * k + 2720 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (41 + 8192 * k)) - 1 = 169869312 * k + 869057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 869057) = 254803968 * k + 1303586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 1303586) = 127401984 * k + 651793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 651793) = 191102976 * k + 977690 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 977690) = 95551488 * k + 488845 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 488845) = 143327232 * k + 733268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 733268) = 71663616 * k + 366634 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 366634) = 35831808 * k + 183317 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 183317) = 53747712 * k + 274976 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 274976) = 26873856 * k + 137488 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 137488) = 13436928 * k + 68744 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 68744) = 6718464 * k + 34372 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 34372) = 3359232 * k + 17186 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 17186) = 1679616 * k + 8593 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 8593) = 2519424 * k + 12890 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 12890) = 1259712 * k + 6445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 6445) = 1889568 * k + 9668 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 9668) = 944784 * k + 4834 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 4834) = 472392 * k + 2417 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 2417) = 708588 * k + 3626 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 3626) = 354294 * k + 1813 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 1813) = 531441 * k + 2720 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_349 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (349 + 8192 * k)) = 4782969 * k + 204302 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (349 + 8192 * k)) - 1) = 4782969 * k + 204302 := by
  constructor
  · have arg_eq : 2098 + 2304 * (349 + 8192 * k) = 18874368 * k + 806194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 806194) = 9437184 * k + 403097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 403097) = 14155776 * k + 604646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 604646) = 7077888 * k + 302323 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 302323) = 10616832 * k + 453485 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 453485) = 15925248 * k + 680228 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 680228) = 7962624 * k + 340114 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 340114) = 3981312 * k + 170057 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 170057) = 5971968 * k + 255086 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 255086) = 2985984 * k + 127543 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 127543) = 4478976 * k + 191315 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 191315) = 6718464 * k + 286973 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 286973) = 10077696 * k + 430460 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 430460) = 5038848 * k + 215230 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 215230) = 2519424 * k + 107615 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 107615) = 3779136 * k + 161423 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 161423) = 5668704 * k + 242135 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 242135) = 8503056 * k + 363203 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 363203) = 12754584 * k + 544805 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 544805) = 19131876 * k + 817208 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 817208) = 9565938 * k + 408604 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 408604) = 4782969 * k + 204302 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (349 + 8192 * k)) - 1 = 169869312 * k + 7255745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 7255745) = 254803968 * k + 10883618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 10883618) = 127401984 * k + 5441809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 5441809) = 191102976 * k + 8162714 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 8162714) = 95551488 * k + 4081357 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 4081357) = 143327232 * k + 6122036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 6122036) = 71663616 * k + 3061018 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 3061018) = 35831808 * k + 1530509 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 1530509) = 53747712 * k + 2295764 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 2295764) = 26873856 * k + 1147882 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 1147882) = 13436928 * k + 573941 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 573941) = 20155392 * k + 860912 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 860912) = 10077696 * k + 430456 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 430456) = 5038848 * k + 215228 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 215228) = 2519424 * k + 107614 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 107614) = 1259712 * k + 53807 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 53807) = 1889568 * k + 80711 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 80711) = 2834352 * k + 121067 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 121067) = 4251528 * k + 181601 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 181601) = 6377292 * k + 272402 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 272402) = 3188646 * k + 136201 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 136201) = 4782969 * k + 204302 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_730 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (730 + 8192 * k)) = 177147 * k + 15806 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (730 + 8192 * k)) - 1) = 177147 * k + 15806 := by
  constructor
  · have arg_eq : 2098 + 2304 * (730 + 8192 * k) = 18874368 * k + 1684018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 1684018) = 9437184 * k + 842009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 842009) = 14155776 * k + 1263014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1263014) = 7077888 * k + 631507 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 631507) = 10616832 * k + 947261 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 947261) = 15925248 * k + 1420892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1420892) = 7962624 * k + 710446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 710446) = 3981312 * k + 355223 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 355223) = 5971968 * k + 532835 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 532835) = 8957952 * k + 799253 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 799253) = 13436928 * k + 1198880 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 1198880) = 6718464 * k + 599440 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 599440) = 3359232 * k + 299720 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 299720) = 1679616 * k + 149860 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 149860) = 839808 * k + 74930 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 74930) = 419904 * k + 37465 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 37465) = 629856 * k + 56198 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 56198) = 314928 * k + 28099 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 28099) = 472392 * k + 42149 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 42149) = 708588 * k + 63224 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 63224) = 354294 * k + 31612 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 31612) = 177147 * k + 15806 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (730 + 8192 * k)) - 1 = 169869312 * k + 15156161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 15156161) = 254803968 * k + 22734242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 22734242) = 127401984 * k + 11367121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 11367121) = 191102976 * k + 17050682 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 17050682) = 95551488 * k + 8525341 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 8525341) = 143327232 * k + 12788012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 12788012) = 71663616 * k + 6394006 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 6394006) = 35831808 * k + 3197003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 3197003) = 53747712 * k + 4795505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 4795505) = 80621568 * k + 7193258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 7193258) = 40310784 * k + 3596629 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 3596629) = 60466176 * k + 5394944 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 5394944) = 30233088 * k + 2697472 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 2697472) = 15116544 * k + 1348736 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1348736) = 7558272 * k + 674368 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 674368) = 3779136 * k + 337184 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 337184) = 1889568 * k + 168592 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 168592) = 944784 * k + 84296 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 84296) = 472392 * k + 42148 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 42148) = 236196 * k + 21074 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 21074) = 118098 * k + 10537 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 10537) = 177147 * k + 15806 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1270 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (1270 + 8192 * k)) = 4782969 * k + 742034 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (1270 + 8192 * k)) - 1) = 4782969 * k + 742034 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1270 + 8192 * k) = 18874368 * k + 2928178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2928178) = 9437184 * k + 1464089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1464089) = 14155776 * k + 2196134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2196134) = 7077888 * k + 1098067 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1098067) = 10616832 * k + 1647101 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1647101) = 15925248 * k + 2470652 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2470652) = 7962624 * k + 1235326 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 1235326) = 3981312 * k + 617663 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 617663) = 5971968 * k + 926495 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 926495) = 8957952 * k + 1389743 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1389743) = 13436928 * k + 2084615 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2084615) = 20155392 * k + 3126923 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3126923) = 30233088 * k + 4690385 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 4690385) = 45349632 * k + 7035578 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 7035578) = 22674816 * k + 3517789 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 3517789) = 34012224 * k + 5276684 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 5276684) = 17006112 * k + 2638342 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 2638342) = 8503056 * k + 1319171 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1319171) = 12754584 * k + 1978757 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 1978757) = 19131876 * k + 2968136 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 2968136) = 9565938 * k + 1484068 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1484068) = 4782969 * k + 742034 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (1270 + 8192 * k)) - 1 = 169869312 * k + 26353601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 26353601) = 254803968 * k + 39530402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 39530402) = 127401984 * k + 19765201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 19765201) = 191102976 * k + 29647802 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 29647802) = 95551488 * k + 14823901 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 14823901) = 143327232 * k + 22235852 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 22235852) = 71663616 * k + 11117926 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 11117926) = 35831808 * k + 5558963 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 5558963) = 53747712 * k + 8338445 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 8338445) = 80621568 * k + 12507668 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 12507668) = 40310784 * k + 6253834 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 6253834) = 20155392 * k + 3126917 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3126917) = 30233088 * k + 4690376 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 4690376) = 15116544 * k + 2345188 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2345188) = 7558272 * k + 1172594 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1172594) = 3779136 * k + 586297 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 586297) = 5668704 * k + 879446 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 879446) = 2834352 * k + 439723 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 439723) = 4251528 * k + 659585 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 659585) = 6377292 * k + 989378 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 989378) = 3188646 * k + 494689 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 494689) = 4782969 * k + 742034 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1310 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (1310 + 8192 * k)) = 4782969 * k + 765389 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (1310 + 8192 * k)) - 1) = 4782969 * k + 765389 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1310 + 8192 * k) = 18874368 * k + 3020338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3020338) = 9437184 * k + 1510169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1510169) = 14155776 * k + 2265254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2265254) = 7077888 * k + 1132627 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1132627) = 10616832 * k + 1698941 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1698941) = 15925248 * k + 2548412 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2548412) = 7962624 * k + 1274206 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 1274206) = 3981312 * k + 637103 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 637103) = 5971968 * k + 955655 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 955655) = 8957952 * k + 1433483 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1433483) = 13436928 * k + 2150225 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2150225) = 20155392 * k + 3225338 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3225338) = 10077696 * k + 1612669 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1612669) = 15116544 * k + 2419004 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2419004) = 7558272 * k + 1209502 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1209502) = 3779136 * k + 604751 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 604751) = 5668704 * k + 907127 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 907127) = 8503056 * k + 1360691 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1360691) = 12754584 * k + 2041037 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 2041037) = 19131876 * k + 3061556 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 3061556) = 9565938 * k + 1530778 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1530778) = 4782969 * k + 765389 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (1310 + 8192 * k)) - 1 = 169869312 * k + 27183041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 27183041) = 254803968 * k + 40774562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 40774562) = 127401984 * k + 20387281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 20387281) = 191102976 * k + 30580922 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 30580922) = 95551488 * k + 15290461 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 15290461) = 143327232 * k + 22935692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 22935692) = 71663616 * k + 11467846 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 11467846) = 35831808 * k + 5733923 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 5733923) = 53747712 * k + 8600885 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 8600885) = 80621568 * k + 12901328 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 12901328) = 40310784 * k + 6450664 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 6450664) = 20155392 * k + 3225332 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3225332) = 10077696 * k + 1612666 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1612666) = 5038848 * k + 806333 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 806333) = 7558272 * k + 1209500 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1209500) = 3779136 * k + 604750 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 604750) = 1889568 * k + 302375 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 302375) = 2834352 * k + 453563 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 453563) = 4251528 * k + 680345 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 680345) = 6377292 * k + 1020518 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1020518) = 3188646 * k + 510259 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 510259) = 4782969 * k + 765389 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1393 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (1393 + 8192 * k)) = 177147 * k + 30143 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (1393 + 8192 * k)) - 1) = 177147 * k + 30143 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1393 + 8192 * k) = 18874368 * k + 3211570 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3211570) = 9437184 * k + 1605785 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1605785) = 14155776 * k + 2408678 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2408678) = 7077888 * k + 1204339 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1204339) = 10616832 * k + 1806509 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1806509) = 15925248 * k + 2709764 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2709764) = 7962624 * k + 1354882 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 1354882) = 3981312 * k + 677441 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 677441) = 5971968 * k + 1016162 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1016162) = 2985984 * k + 508081 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 508081) = 4478976 * k + 762122 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 762122) = 2239488 * k + 381061 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 381061) = 3359232 * k + 571592 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 571592) = 1679616 * k + 285796 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 285796) = 839808 * k + 142898 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 142898) = 419904 * k + 71449 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 71449) = 629856 * k + 107174 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 107174) = 314928 * k + 53587 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 53587) = 472392 * k + 80381 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 80381) = 708588 * k + 120572 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 120572) = 354294 * k + 60286 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 60286) = 177147 * k + 30143 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (1393 + 8192 * k)) - 1 = 169869312 * k + 28904129 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 28904129) = 254803968 * k + 43356194 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 43356194) = 127401984 * k + 21678097 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 21678097) = 191102976 * k + 32517146 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 32517146) = 95551488 * k + 16258573 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 16258573) = 143327232 * k + 24387860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 24387860) = 71663616 * k + 12193930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 12193930) = 35831808 * k + 6096965 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 6096965) = 53747712 * k + 9145448 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 9145448) = 26873856 * k + 4572724 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4572724) = 13436928 * k + 2286362 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2286362) = 6718464 * k + 1143181 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1143181) = 10077696 * k + 1714772 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1714772) = 5038848 * k + 857386 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 857386) = 2519424 * k + 428693 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 428693) = 3779136 * k + 643040 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 643040) = 1889568 * k + 321520 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 321520) = 944784 * k + 160760 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 160760) = 472392 * k + 80380 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 80380) = 236196 * k + 40190 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 40190) = 118098 * k + 20095 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 20095) = 177147 * k + 30143 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1763 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (1763 + 8192 * k)) = 177147 * k + 38144 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (1763 + 8192 * k)) - 1) = 177147 * k + 38144 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1763 + 8192 * k) = 18874368 * k + 4064050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4064050) = 9437184 * k + 2032025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2032025) = 14155776 * k + 3048038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3048038) = 7077888 * k + 1524019 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1524019) = 10616832 * k + 2286029 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2286029) = 15925248 * k + 3429044 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3429044) = 7962624 * k + 1714522 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 1714522) = 3981312 * k + 857261 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 857261) = 5971968 * k + 1285892 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1285892) = 2985984 * k + 642946 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 642946) = 1492992 * k + 321473 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 321473) = 2239488 * k + 482210 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 482210) = 1119744 * k + 241105 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 241105) = 1679616 * k + 361658 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 361658) = 839808 * k + 180829 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 180829) = 1259712 * k + 271244 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 271244) = 629856 * k + 135622 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 135622) = 314928 * k + 67811 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 67811) = 472392 * k + 101717 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 101717) = 708588 * k + 152576 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 152576) = 354294 * k + 76288 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 76288) = 177147 * k + 38144 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (1763 + 8192 * k)) - 1 = 169869312 * k + 36576449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 36576449) = 254803968 * k + 54864674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 54864674) = 127401984 * k + 27432337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 27432337) = 191102976 * k + 41148506 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 41148506) = 95551488 * k + 20574253 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 20574253) = 143327232 * k + 30861380 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 30861380) = 71663616 * k + 15430690 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 15430690) = 35831808 * k + 7715345 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 7715345) = 53747712 * k + 11573018 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 11573018) = 26873856 * k + 5786509 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 5786509) = 40310784 * k + 8679764 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 8679764) = 20155392 * k + 4339882 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 4339882) = 10077696 * k + 2169941 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2169941) = 15116544 * k + 3254912 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3254912) = 7558272 * k + 1627456 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1627456) = 3779136 * k + 813728 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 813728) = 1889568 * k + 406864 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 406864) = 944784 * k + 203432 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 203432) = 472392 * k + 101716 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 101716) = 236196 * k + 50858 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 50858) = 118098 * k + 25429 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 25429) = 177147 * k + 38144 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_1881 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (1881 + 8192 * k)) = 531441 * k + 122087 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (1881 + 8192 * k)) - 1) = 531441 * k + 122087 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1881 + 8192 * k) = 18874368 * k + 4335922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4335922) = 9437184 * k + 2167961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2167961) = 14155776 * k + 3251942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3251942) = 7077888 * k + 1625971 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1625971) = 10616832 * k + 2438957 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2438957) = 15925248 * k + 3658436 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3658436) = 7962624 * k + 1829218 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 1829218) = 3981312 * k + 914609 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 914609) = 5971968 * k + 1371914 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1371914) = 2985984 * k + 685957 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 685957) = 4478976 * k + 1028936 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1028936) = 2239488 * k + 514468 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 514468) = 1119744 * k + 257234 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 257234) = 559872 * k + 128617 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (559872 * k + 128617) = 839808 * k + 192926 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 192926) = 419904 * k + 96463 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 96463) = 629856 * k + 144695 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 144695) = 944784 * k + 217043 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 217043) = 1417176 * k + 325565 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 325565) = 2125764 * k + 488348 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 488348) = 1062882 * k + 244174 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 244174) = 531441 * k + 122087 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (1881 + 8192 * k)) - 1 = 169869312 * k + 39023297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 39023297) = 254803968 * k + 58534946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 58534946) = 127401984 * k + 29267473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 29267473) = 191102976 * k + 43901210 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 43901210) = 95551488 * k + 21950605 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 21950605) = 143327232 * k + 32925908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 32925908) = 71663616 * k + 16462954 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 16462954) = 35831808 * k + 8231477 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 8231477) = 53747712 * k + 12347216 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 12347216) = 26873856 * k + 6173608 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 6173608) = 13436928 * k + 3086804 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3086804) = 6718464 * k + 1543402 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1543402) = 3359232 * k + 771701 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 771701) = 5038848 * k + 1157552 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1157552) = 2519424 * k + 578776 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 578776) = 1259712 * k + 289388 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 289388) = 629856 * k + 144694 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 144694) = 314928 * k + 72347 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 72347) = 472392 * k + 108521 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 108521) = 708588 * k + 162782 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 162782) = 354294 * k + 81391 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 81391) = 531441 * k + 122087 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_2081 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (2081 + 8192 * k)) = 1594323 * k + 405182 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (2081 + 8192 * k)) - 1) = 1594323 * k + 405182 := by
  constructor
  · have arg_eq : 2098 + 2304 * (2081 + 8192 * k) = 18874368 * k + 4796722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4796722) = 9437184 * k + 2398361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2398361) = 14155776 * k + 3597542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3597542) = 7077888 * k + 1798771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1798771) = 10616832 * k + 2698157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2698157) = 15925248 * k + 4047236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4047236) = 7962624 * k + 2023618 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 2023618) = 3981312 * k + 1011809 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 1011809) = 5971968 * k + 1517714 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1517714) = 2985984 * k + 758857 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 758857) = 4478976 * k + 1138286 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1138286) = 2239488 * k + 569143 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 569143) = 3359232 * k + 853715 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 853715) = 5038848 * k + 1280573 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1280573) = 7558272 * k + 1920860 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1920860) = 3779136 * k + 960430 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 960430) = 1889568 * k + 480215 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 480215) = 2834352 * k + 720323 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 720323) = 4251528 * k + 1080485 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1080485) = 6377292 * k + 1620728 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1620728) = 3188646 * k + 810364 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 810364) = 1594323 * k + 405182 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (2081 + 8192 * k)) - 1 = 169869312 * k + 43170497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 43170497) = 254803968 * k + 64755746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 64755746) = 127401984 * k + 32377873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 32377873) = 191102976 * k + 48566810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 48566810) = 95551488 * k + 24283405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 24283405) = 143327232 * k + 36425108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 36425108) = 71663616 * k + 18212554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 18212554) = 35831808 * k + 9106277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9106277) = 53747712 * k + 13659416 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 13659416) = 26873856 * k + 6829708 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 6829708) = 13436928 * k + 3414854 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3414854) = 6718464 * k + 1707427 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1707427) = 10077696 * k + 2561141 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2561141) = 15116544 * k + 3841712 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3841712) = 7558272 * k + 1920856 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1920856) = 3779136 * k + 960428 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 960428) = 1889568 * k + 480214 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 480214) = 944784 * k + 240107 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 240107) = 1417176 * k + 360161 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 360161) = 2125764 * k + 540242 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 540242) = 1062882 * k + 270121 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 270121) = 1594323 * k + 405182 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.OddMeeting23Shard2
