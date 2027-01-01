import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 20, D: new classes mod 16384

lean-e, 2026-12-16. Shard D of the 59 new exactly-20 classes
mod 16384 (223 total with t<=19 lifts; completeness script-only
audit/gen_lean_e_paid20.py + n-3d8fd8764c, not asserted in Lean).
Each class meets at t=20 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty20 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting20D

open CollatzConjecture.QBDirectMeeting

theorem meet20_11356 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11356 + 16384 * k)) = 1594323 * k + 1105064 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11356 + 16384 * k)) - 1) = 1594323 * k + 1105064 := by
  constructor
  · have arg_eq : 82 + 576 * (11356 + 16384 * k) = 9437184 * k + 6541138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6541138) = 4718592 * k + 3270569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3270569) = 7077888 * k + 4905854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4905854) = 3538944 * k + 2452927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2452927) = 5308416 * k + 3679391 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3679391) = 7962624 * k + 5519087 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5519087) = 11943936 * k + 8278631 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8278631) = 17915904 * k + 12417947 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 12417947) = 26873856 * k + 18626921 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 18626921) = 40310784 * k + 27940382 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 27940382) = 20155392 * k + 13970191 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13970191) = 30233088 * k + 20955287 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 20955287) = 45349632 * k + 31432931 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 31432931) = 68024448 * k + 47149397 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (68024448 * k + 47149397) = 102036672 * k + 70724096 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (102036672 * k + 70724096) = 51018336 * k + 35362048 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (51018336 * k + 35362048) = 25509168 * k + 17681024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 17681024) = 12754584 * k + 8840512 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 8840512) = 6377292 * k + 4420256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 4420256) = 3188646 * k + 2210128 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2210128) = 1594323 * k + 1105064 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11356 + 16384 * k)) - 1 = 84934656 * k + 58870241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 58870241) = 127401984 * k + 88305362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 88305362) = 63700992 * k + 44152681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 44152681) = 95551488 * k + 66229022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 66229022) = 47775744 * k + 33114511 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 33114511) = 71663616 * k + 49671767 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 49671767) = 107495424 * k + 74507651 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 74507651) = 161243136 * k + 111761477 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 111761477) = 241864704 * k + 167642216 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 167642216) = 120932352 * k + 83821108 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 83821108) = 60466176 * k + 41910554 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 41910554) = 30233088 * k + 20955277 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 20955277) = 45349632 * k + 31432916 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 31432916) = 22674816 * k + 15716458 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 15716458) = 11337408 * k + 7858229 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 7858229) = 17006112 * k + 11787344 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 11787344) = 8503056 * k + 5893672 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 5893672) = 4251528 * k + 2946836 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2946836) = 2125764 * k + 1473418 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1473418) = 1062882 * k + 736709 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 736709) = 1594323 * k + 1105064 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11465 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11465 + 16384 * k)) = 531441 * k + 371891 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11465 + 16384 * k)) - 1) = 531441 * k + 371891 := by
  constructor
  · have arg_eq : 82 + 576 * (11465 + 16384 * k) = 9437184 * k + 6603922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6603922) = 4718592 * k + 3301961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3301961) = 7077888 * k + 4952942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4952942) = 3538944 * k + 2476471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2476471) = 5308416 * k + 3714707 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3714707) = 7962624 * k + 5572061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5572061) = 11943936 * k + 8358092 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8358092) = 5971968 * k + 4179046 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4179046) = 2985984 * k + 2089523 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2089523) = 4478976 * k + 3134285 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3134285) = 6718464 * k + 4701428 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4701428) = 3359232 * k + 2350714 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2350714) = 1679616 * k + 1175357 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1175357) = 2519424 * k + 1763036 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1763036) = 1259712 * k + 881518 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 881518) = 629856 * k + 440759 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 440759) = 944784 * k + 661139 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 661139) = 1417176 * k + 991709 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 991709) = 2125764 * k + 1487564 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1487564) = 1062882 * k + 743782 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 743782) = 531441 * k + 371891 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11465 + 16384 * k)) - 1 = 84934656 * k + 59435297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 59435297) = 127401984 * k + 89152946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 89152946) = 63700992 * k + 44576473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 44576473) = 95551488 * k + 66864710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 66864710) = 47775744 * k + 33432355 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 33432355) = 71663616 * k + 50148533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 50148533) = 107495424 * k + 75222800 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 75222800) = 53747712 * k + 37611400 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 37611400) = 26873856 * k + 18805700 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 18805700) = 13436928 * k + 9402850 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9402850) = 6718464 * k + 4701425 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4701425) = 10077696 * k + 7052138 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 7052138) = 5038848 * k + 3526069 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3526069) = 7558272 * k + 5289104 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5289104) = 3779136 * k + 2644552 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2644552) = 1889568 * k + 1322276 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1322276) = 944784 * k + 661138 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 661138) = 472392 * k + 330569 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 330569) = 708588 * k + 495854 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 495854) = 354294 * k + 247927 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 247927) = 531441 * k + 371891 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11839 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11839 + 16384 * k)) = 1594323 * k + 1152065 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11839 + 16384 * k)) - 1) = 1594323 * k + 1152065 := by
  constructor
  · have arg_eq : 82 + 576 * (11839 + 16384 * k) = 9437184 * k + 6819346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6819346) = 4718592 * k + 3409673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3409673) = 7077888 * k + 5114510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 5114510) = 3538944 * k + 2557255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2557255) = 5308416 * k + 3835883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3835883) = 7962624 * k + 5753825 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5753825) = 11943936 * k + 8630738 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8630738) = 5971968 * k + 4315369 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4315369) = 8957952 * k + 6473054 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 6473054) = 4478976 * k + 3236527 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3236527) = 6718464 * k + 4854791 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4854791) = 10077696 * k + 7282187 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 7282187) = 15116544 * k + 10923281 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 10923281) = 22674816 * k + 16384922 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 16384922) = 11337408 * k + 8192461 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 8192461) = 17006112 * k + 12288692 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 12288692) = 8503056 * k + 6144346 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 6144346) = 4251528 * k + 3072173 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 3072173) = 6377292 * k + 4608260 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 4608260) = 3188646 * k + 2304130 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2304130) = 1594323 * k + 1152065 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11839 + 16384 * k)) - 1 = 84934656 * k + 61374113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 61374113) = 127401984 * k + 92061170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 92061170) = 63700992 * k + 46030585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 46030585) = 95551488 * k + 69045878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 69045878) = 47775744 * k + 34522939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 34522939) = 71663616 * k + 51784409 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 51784409) = 107495424 * k + 77676614 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 77676614) = 53747712 * k + 38838307 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 38838307) = 80621568 * k + 58257461 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 58257461) = 120932352 * k + 87386192 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 87386192) = 60466176 * k + 43693096 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 43693096) = 30233088 * k + 21846548 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 21846548) = 15116544 * k + 10923274 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 10923274) = 7558272 * k + 5461637 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5461637) = 11337408 * k + 8192456 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 8192456) = 5668704 * k + 4096228 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 4096228) = 2834352 * k + 2048114 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2048114) = 1417176 * k + 1024057 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1024057) = 2125764 * k + 1536086 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1536086) = 1062882 * k + 768043 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 768043) = 1594323 * k + 1152065 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_12705 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (12705 + 16384 * k)) = 531441 * k + 412112 ∧
    shortcutStep^[20] (9 * (82 + 576 * (12705 + 16384 * k)) - 1) = 531441 * k + 412112 := by
  constructor
  · have arg_eq : 82 + 576 * (12705 + 16384 * k) = 9437184 * k + 7318162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 7318162) = 4718592 * k + 3659081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3659081) = 7077888 * k + 5488622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 5488622) = 3538944 * k + 2744311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2744311) = 5308416 * k + 4116467 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4116467) = 7962624 * k + 6174701 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 6174701) = 11943936 * k + 9262052 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 9262052) = 5971968 * k + 4631026 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4631026) = 2985984 * k + 2315513 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2315513) = 4478976 * k + 3473270 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3473270) = 2239488 * k + 1736635 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1736635) = 3359232 * k + 2604953 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2604953) = 5038848 * k + 3907430 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3907430) = 2519424 * k + 1953715 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1953715) = 3779136 * k + 2930573 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2930573) = 5668704 * k + 4395860 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 4395860) = 2834352 * k + 2197930 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2197930) = 1417176 * k + 1098965 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1098965) = 2125764 * k + 1648448 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1648448) = 1062882 * k + 824224 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 824224) = 531441 * k + 412112 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (12705 + 16384 * k)) - 1 = 84934656 * k + 65863457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 65863457) = 127401984 * k + 98795186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 98795186) = 63700992 * k + 49397593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 49397593) = 95551488 * k + 74096390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 74096390) = 47775744 * k + 37048195 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 37048195) = 71663616 * k + 55572293 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 55572293) = 107495424 * k + 83358440 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 83358440) = 53747712 * k + 41679220 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 41679220) = 26873856 * k + 20839610 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 20839610) = 13436928 * k + 10419805 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 10419805) = 20155392 * k + 15629708 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 15629708) = 10077696 * k + 7814854 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 7814854) = 5038848 * k + 3907427 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3907427) = 7558272 * k + 5861141 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5861141) = 11337408 * k + 8791712 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 8791712) = 5668704 * k + 4395856 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 4395856) = 2834352 * k + 2197928 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2197928) = 1417176 * k + 1098964 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1098964) = 708588 * k + 549482 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 549482) = 354294 * k + 274741 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 274741) = 531441 * k + 412112 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_13089 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (13089 + 16384 * k)) = 531441 * k + 424568 ∧
    shortcutStep^[20] (9 * (82 + 576 * (13089 + 16384 * k)) - 1) = 531441 * k + 424568 := by
  constructor
  · have arg_eq : 82 + 576 * (13089 + 16384 * k) = 9437184 * k + 7539346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 7539346) = 4718592 * k + 3769673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3769673) = 7077888 * k + 5654510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 5654510) = 3538944 * k + 2827255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2827255) = 5308416 * k + 4240883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4240883) = 7962624 * k + 6361325 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 6361325) = 11943936 * k + 9541988 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 9541988) = 5971968 * k + 4770994 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4770994) = 2985984 * k + 2385497 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2385497) = 4478976 * k + 3578246 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3578246) = 2239488 * k + 1789123 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 1789123) = 3359232 * k + 2683685 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2683685) = 5038848 * k + 4025528 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4025528) = 2519424 * k + 2012764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 2012764) = 1259712 * k + 1006382 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 1006382) = 629856 * k + 503191 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 503191) = 944784 * k + 754787 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 754787) = 1417176 * k + 1132181 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1132181) = 2125764 * k + 1698272 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1698272) = 1062882 * k + 849136 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 849136) = 531441 * k + 424568 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (13089 + 16384 * k)) - 1 = 84934656 * k + 67854113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 67854113) = 127401984 * k + 101781170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 101781170) = 63700992 * k + 50890585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 50890585) = 95551488 * k + 76335878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 76335878) = 47775744 * k + 38167939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 38167939) = 71663616 * k + 57251909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 57251909) = 107495424 * k + 85877864 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 85877864) = 53747712 * k + 42938932 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 42938932) = 26873856 * k + 21469466 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 21469466) = 13436928 * k + 10734733 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 10734733) = 20155392 * k + 16102100 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 16102100) = 10077696 * k + 8051050 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 8051050) = 5038848 * k + 4025525 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4025525) = 7558272 * k + 6038288 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6038288) = 3779136 * k + 3019144 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3019144) = 1889568 * k + 1509572 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1509572) = 944784 * k + 754786 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 754786) = 472392 * k + 377393 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 377393) = 708588 * k + 566090 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 566090) = 354294 * k + 283045 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 283045) = 531441 * k + 424568 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_14118 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (14118 + 16384 * k)) = 1594323 * k + 1373834 ∧
    shortcutStep^[20] (9 * (82 + 576 * (14118 + 16384 * k)) - 1) = 1594323 * k + 1373834 := by
  constructor
  · have arg_eq : 82 + 576 * (14118 + 16384 * k) = 9437184 * k + 8132050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 8132050) = 4718592 * k + 4066025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4066025) = 7077888 * k + 6099038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6099038) = 3538944 * k + 3049519 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3049519) = 5308416 * k + 4574279 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4574279) = 7962624 * k + 6861419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 6861419) = 11943936 * k + 10292129 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 10292129) = 17915904 * k + 15438194 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 15438194) = 8957952 * k + 7719097 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 7719097) = 13436928 * k + 11578646 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 11578646) = 6718464 * k + 5789323 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 5789323) = 10077696 * k + 8683985 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 8683985) = 15116544 * k + 13025978 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13025978) = 7558272 * k + 6512989 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6512989) = 11337408 * k + 9769484 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 9769484) = 5668704 * k + 4884742 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 4884742) = 2834352 * k + 2442371 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2442371) = 4251528 * k + 3663557 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 3663557) = 6377292 * k + 5495336 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 5495336) = 3188646 * k + 2747668 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2747668) = 1594323 * k + 1373834 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (14118 + 16384 * k)) - 1 = 84934656 * k + 73188449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 73188449) = 127401984 * k + 109782674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 109782674) = 63700992 * k + 54891337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 54891337) = 95551488 * k + 82337006 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 82337006) = 47775744 * k + 41168503 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 41168503) = 71663616 * k + 61752755 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 61752755) = 107495424 * k + 92629133 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 92629133) = 161243136 * k + 138943700 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 138943700) = 80621568 * k + 69471850 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 69471850) = 40310784 * k + 34735925 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 34735925) = 60466176 * k + 52103888 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 52103888) = 30233088 * k + 26051944 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 26051944) = 15116544 * k + 13025972 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13025972) = 7558272 * k + 6512986 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6512986) = 3779136 * k + 3256493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3256493) = 5668704 * k + 4884740 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 4884740) = 2834352 * k + 2442370 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2442370) = 1417176 * k + 1221185 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1221185) = 2125764 * k + 1831778 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1831778) = 1062882 * k + 915889 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 915889) = 1594323 * k + 1373834 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_14652 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (14652 + 16384 * k)) = 1594323 * k + 1425797 ∧
    shortcutStep^[20] (9 * (82 + 576 * (14652 + 16384 * k)) - 1) = 1594323 * k + 1425797 := by
  constructor
  · have arg_eq : 82 + 576 * (14652 + 16384 * k) = 9437184 * k + 8439634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 8439634) = 4718592 * k + 4219817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4219817) = 7077888 * k + 6329726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6329726) = 3538944 * k + 3164863 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3164863) = 5308416 * k + 4747295 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4747295) = 7962624 * k + 7120943 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7120943) = 11943936 * k + 10681415 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 10681415) = 17915904 * k + 16022123 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 16022123) = 26873856 * k + 24033185 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 24033185) = 40310784 * k + 36049778 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 36049778) = 20155392 * k + 18024889 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 18024889) = 30233088 * k + 27037334 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 27037334) = 15116544 * k + 13518667 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13518667) = 22674816 * k + 20278001 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 20278001) = 34012224 * k + 30417002 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 30417002) = 17006112 * k + 15208501 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 15208501) = 25509168 * k + 22812752 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 22812752) = 12754584 * k + 11406376 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 11406376) = 6377292 * k + 5703188 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 5703188) = 3188646 * k + 2851594 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2851594) = 1594323 * k + 1425797 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (14652 + 16384 * k)) - 1 = 84934656 * k + 75956705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 75956705) = 127401984 * k + 113935058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 113935058) = 63700992 * k + 56967529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 56967529) = 95551488 * k + 85451294 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 85451294) = 47775744 * k + 42725647 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 42725647) = 71663616 * k + 64088471 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 64088471) = 107495424 * k + 96132707 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 96132707) = 161243136 * k + 144199061 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 144199061) = 241864704 * k + 216298592 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 216298592) = 120932352 * k + 108149296 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 108149296) = 60466176 * k + 54074648 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 54074648) = 30233088 * k + 27037324 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 27037324) = 15116544 * k + 13518662 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13518662) = 7558272 * k + 6759331 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6759331) = 11337408 * k + 10138997 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 10138997) = 17006112 * k + 15208496 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 15208496) = 8503056 * k + 7604248 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 7604248) = 4251528 * k + 3802124 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 3802124) = 2125764 * k + 1901062 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1901062) = 1062882 * k + 950531 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 950531) = 1594323 * k + 1425797 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_14723 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (14723 + 16384 * k)) = 531441 * k + 477569 ∧
    shortcutStep^[20] (9 * (82 + 576 * (14723 + 16384 * k)) - 1) = 531441 * k + 477569 := by
  constructor
  · have arg_eq : 82 + 576 * (14723 + 16384 * k) = 9437184 * k + 8480530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 8480530) = 4718592 * k + 4240265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4240265) = 7077888 * k + 6360398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6360398) = 3538944 * k + 3180199 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3180199) = 5308416 * k + 4770299 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4770299) = 7962624 * k + 7155449 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7155449) = 11943936 * k + 10733174 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 10733174) = 5971968 * k + 5366587 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5366587) = 8957952 * k + 8049881 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 8049881) = 13436928 * k + 12074822 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 12074822) = 6718464 * k + 6037411 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6037411) = 10077696 * k + 9056117 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9056117) = 15116544 * k + 13584176 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13584176) = 7558272 * k + 6792088 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6792088) = 3779136 * k + 3396044 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3396044) = 1889568 * k + 1698022 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1698022) = 944784 * k + 849011 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 849011) = 1417176 * k + 1273517 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1273517) = 2125764 * k + 1910276 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1910276) = 1062882 * k + 955138 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 955138) = 531441 * k + 477569 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (14723 + 16384 * k)) - 1 = 84934656 * k + 76324769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 76324769) = 127401984 * k + 114487154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 114487154) = 63700992 * k + 57243577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 57243577) = 95551488 * k + 85865366 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 85865366) = 47775744 * k + 42932683 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 42932683) = 71663616 * k + 64399025 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 64399025) = 107495424 * k + 96598538 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 96598538) = 53747712 * k + 48299269 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 48299269) = 80621568 * k + 72448904 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 72448904) = 40310784 * k + 36224452 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 36224452) = 20155392 * k + 18112226 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 18112226) = 10077696 * k + 9056113 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9056113) = 15116544 * k + 13584170 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 13584170) = 7558272 * k + 6792085 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 6792085) = 11337408 * k + 10188128 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 10188128) = 5668704 * k + 5094064 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 5094064) = 2834352 * k + 2547032 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2547032) = 1417176 * k + 1273516 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1273516) = 708588 * k + 636758 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 636758) = 354294 * k + 318379 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 318379) = 531441 * k + 477569 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_14857 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (14857 + 16384 * k)) = 531441 * k + 481916 ∧
    shortcutStep^[20] (9 * (82 + 576 * (14857 + 16384 * k)) - 1) = 531441 * k + 481916 := by
  constructor
  · have arg_eq : 82 + 576 * (14857 + 16384 * k) = 9437184 * k + 8557714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 8557714) = 4718592 * k + 4278857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4278857) = 7077888 * k + 6418286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6418286) = 3538944 * k + 3209143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3209143) = 5308416 * k + 4813715 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 4813715) = 7962624 * k + 7220573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7220573) = 11943936 * k + 10830860 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 10830860) = 5971968 * k + 5415430 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5415430) = 2985984 * k + 2707715 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2707715) = 4478976 * k + 4061573 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 4061573) = 6718464 * k + 6092360 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6092360) = 3359232 * k + 3046180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 3046180) = 1679616 * k + 1523090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1523090) = 839808 * k + 761545 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 761545) = 1259712 * k + 1142318 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 1142318) = 629856 * k + 571159 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 571159) = 944784 * k + 856739 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 856739) = 1417176 * k + 1285109 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1285109) = 2125764 * k + 1927664 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1927664) = 1062882 * k + 963832 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 963832) = 531441 * k + 481916 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (14857 + 16384 * k)) - 1 = 84934656 * k + 77019425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 77019425) = 127401984 * k + 115529138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 115529138) = 63700992 * k + 57764569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 57764569) = 95551488 * k + 86646854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 86646854) = 47775744 * k + 43323427 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 43323427) = 71663616 * k + 64985141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 64985141) = 107495424 * k + 97477712 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 97477712) = 53747712 * k + 48738856 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 48738856) = 26873856 * k + 24369428 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 24369428) = 13436928 * k + 12184714 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 12184714) = 6718464 * k + 6092357 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6092357) = 10077696 * k + 9138536 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9138536) = 5038848 * k + 4569268 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4569268) = 2519424 * k + 2284634 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 2284634) = 1259712 * k + 1142317 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 1142317) = 1889568 * k + 1713476 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1713476) = 944784 * k + 856738 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 856738) = 472392 * k + 428369 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 428369) = 708588 * k + 642554 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 642554) = 354294 * k + 321277 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 321277) = 531441 * k + 481916 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_15641 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (15641 + 16384 * k)) = 1594323 * k + 1522037 ∧
    shortcutStep^[20] (9 * (82 + 576 * (15641 + 16384 * k)) - 1) = 1594323 * k + 1522037 := by
  constructor
  · have arg_eq : 82 + 576 * (15641 + 16384 * k) = 9437184 * k + 9009298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 9009298) = 4718592 * k + 4504649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4504649) = 7077888 * k + 6756974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6756974) = 3538944 * k + 3378487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3378487) = 5308416 * k + 5067731 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 5067731) = 7962624 * k + 7601597 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7601597) = 11943936 * k + 11402396 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 11402396) = 5971968 * k + 5701198 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5701198) = 2985984 * k + 2850599 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2850599) = 4478976 * k + 4275899 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 4275899) = 6718464 * k + 6413849 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6413849) = 10077696 * k + 9620774 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9620774) = 5038848 * k + 4810387 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4810387) = 7558272 * k + 7215581 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7215581) = 11337408 * k + 10823372 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 10823372) = 5668704 * k + 5411686 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 5411686) = 2834352 * k + 2705843 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2705843) = 4251528 * k + 4058765 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 4058765) = 6377292 * k + 6088148 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 6088148) = 3188646 * k + 3044074 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 3044074) = 1594323 * k + 1522037 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (15641 + 16384 * k)) - 1 = 84934656 * k + 81083681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 81083681) = 127401984 * k + 121625522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 121625522) = 63700992 * k + 60812761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 60812761) = 95551488 * k + 91219142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 91219142) = 47775744 * k + 45609571 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 45609571) = 71663616 * k + 68414357 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 68414357) = 107495424 * k + 102621536 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 102621536) = 53747712 * k + 51310768 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 51310768) = 26873856 * k + 25655384 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 25655384) = 13436928 * k + 12827692 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 12827692) = 6718464 * k + 6413846 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6413846) = 3359232 * k + 3206923 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 3206923) = 5038848 * k + 4810385 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4810385) = 7558272 * k + 7215578 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7215578) = 3779136 * k + 3607789 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3607789) = 5668704 * k + 5411684 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 5411684) = 2834352 * k + 2705842 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2705842) = 1417176 * k + 1352921 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1352921) = 2125764 * k + 2029382 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 2029382) = 1062882 * k + 1014691 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 1014691) = 1594323 * k + 1522037 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_15662 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (15662 + 16384 * k)) = 1594323 * k + 1524080 ∧
    shortcutStep^[20] (9 * (82 + 576 * (15662 + 16384 * k)) - 1) = 1594323 * k + 1524080 := by
  constructor
  · have arg_eq : 82 + 576 * (15662 + 16384 * k) = 9437184 * k + 9021394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 9021394) = 4718592 * k + 4510697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4510697) = 7077888 * k + 6766046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6766046) = 3538944 * k + 3383023 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3383023) = 5308416 * k + 5074535 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 5074535) = 7962624 * k + 7611803 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7611803) = 11943936 * k + 11417705 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 11417705) = 17915904 * k + 17126558 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 17126558) = 8957952 * k + 8563279 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 8563279) = 13436928 * k + 12844919 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 12844919) = 20155392 * k + 19267379 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 19267379) = 30233088 * k + 28901069 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 28901069) = 45349632 * k + 43351604 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 43351604) = 22674816 * k + 21675802 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 21675802) = 11337408 * k + 10837901 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 10837901) = 17006112 * k + 16256852 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 16256852) = 8503056 * k + 8128426 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 8128426) = 4251528 * k + 4064213 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 4064213) = 6377292 * k + 6096320 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 6096320) = 3188646 * k + 3048160 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 3048160) = 1594323 * k + 1524080 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (15662 + 16384 * k)) - 1 = 84934656 * k + 81192545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 81192545) = 127401984 * k + 121788818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 121788818) = 63700992 * k + 60894409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 60894409) = 95551488 * k + 91341614 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 91341614) = 47775744 * k + 45670807 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 45670807) = 71663616 * k + 68506211 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 68506211) = 107495424 * k + 102759317 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 102759317) = 161243136 * k + 154138976 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 154138976) = 80621568 * k + 77069488 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 77069488) = 40310784 * k + 38534744 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 38534744) = 20155392 * k + 19267372 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 19267372) = 10077696 * k + 9633686 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9633686) = 5038848 * k + 4816843 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4816843) = 7558272 * k + 7225265 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7225265) = 11337408 * k + 10837898 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 10837898) = 5668704 * k + 5418949 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 5418949) = 8503056 * k + 8128424 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 8128424) = 4251528 * k + 4064212 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 4064212) = 2125764 * k + 2032106 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 2032106) = 1062882 * k + 1016053 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 1016053) = 1594323 * k + 1524080 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_15833 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (15833 + 16384 * k)) = 1594323 * k + 1540721 ∧
    shortcutStep^[20] (9 * (82 + 576 * (15833 + 16384 * k)) - 1) = 1594323 * k + 1540721 := by
  constructor
  · have arg_eq : 82 + 576 * (15833 + 16384 * k) = 9437184 * k + 9119890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 9119890) = 4718592 * k + 4559945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4559945) = 7077888 * k + 6839918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6839918) = 3538944 * k + 3419959 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3419959) = 5308416 * k + 5129939 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 5129939) = 7962624 * k + 7694909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7694909) = 11943936 * k + 11542364 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 11542364) = 5971968 * k + 5771182 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5771182) = 2985984 * k + 2885591 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2885591) = 4478976 * k + 4328387 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 4328387) = 6718464 * k + 6492581 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6492581) = 10077696 * k + 9738872 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9738872) = 5038848 * k + 4869436 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4869436) = 2519424 * k + 2434718 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 2434718) = 1259712 * k + 1217359 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 1217359) = 1889568 * k + 1826039 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1826039) = 2834352 * k + 2739059 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2739059) = 4251528 * k + 4108589 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 4108589) = 6377292 * k + 6162884 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 6162884) = 3188646 * k + 3081442 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 3081442) = 1594323 * k + 1540721 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (15833 + 16384 * k)) - 1 = 84934656 * k + 82079009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 82079009) = 127401984 * k + 123118514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 123118514) = 63700992 * k + 61559257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 61559257) = 95551488 * k + 92338886 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 92338886) = 47775744 * k + 46169443 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 46169443) = 71663616 * k + 69254165 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 69254165) = 107495424 * k + 103881248 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 103881248) = 53747712 * k + 51940624 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 51940624) = 26873856 * k + 25970312 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 25970312) = 13436928 * k + 12985156 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 12985156) = 6718464 * k + 6492578 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 6492578) = 3359232 * k + 3246289 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 3246289) = 5038848 * k + 4869434 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4869434) = 2519424 * k + 2434717 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 2434717) = 3779136 * k + 3652076 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3652076) = 1889568 * k + 1826038 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1826038) = 944784 * k + 913019 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 913019) = 1417176 * k + 1369529 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1369529) = 2125764 * k + 2054294 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 2054294) = 1062882 * k + 1027147 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 1027147) = 1594323 * k + 1540721 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_16097 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (16097 + 16384 * k)) = 531441 * k + 522137 ∧
    shortcutStep^[20] (9 * (82 + 576 * (16097 + 16384 * k)) - 1) = 531441 * k + 522137 := by
  constructor
  · have arg_eq : 82 + 576 * (16097 + 16384 * k) = 9437184 * k + 9271954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 9271954) = 4718592 * k + 4635977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4635977) = 7077888 * k + 6953966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 6953966) = 3538944 * k + 3476983 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3476983) = 5308416 * k + 5215475 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 5215475) = 7962624 * k + 7823213 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7823213) = 11943936 * k + 11734820 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 11734820) = 5971968 * k + 5867410 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5867410) = 2985984 * k + 2933705 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2933705) = 4478976 * k + 4400558 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 4400558) = 2239488 * k + 2200279 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 2200279) = 3359232 * k + 3300419 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 3300419) = 5038848 * k + 4950629 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4950629) = 7558272 * k + 7425944 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7425944) = 3779136 * k + 3712972 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3712972) = 1889568 * k + 1856486 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1856486) = 944784 * k + 928243 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 928243) = 1417176 * k + 1392365 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1392365) = 2125764 * k + 2088548 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 2088548) = 1062882 * k + 1044274 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 1044274) = 531441 * k + 522137 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (16097 + 16384 * k)) - 1 = 84934656 * k + 83447585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 83447585) = 127401984 * k + 125171378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 125171378) = 63700992 * k + 62585689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 62585689) = 95551488 * k + 93878534 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 93878534) = 47775744 * k + 46939267 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 46939267) = 71663616 * k + 70408901 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 70408901) = 107495424 * k + 105613352 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 105613352) = 53747712 * k + 52806676 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 52806676) = 26873856 * k + 26403338 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 26403338) = 13436928 * k + 13201669 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 13201669) = 20155392 * k + 19802504 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 19802504) = 10077696 * k + 9901252 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 9901252) = 5038848 * k + 4950626 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 4950626) = 2519424 * k + 2475313 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 2475313) = 3779136 * k + 3712970 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3712970) = 1889568 * k + 1856485 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1856485) = 2834352 * k + 2784728 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2784728) = 1417176 * k + 1392364 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1392364) = 708588 * k + 696182 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 696182) = 354294 * k + 348091 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 348091) = 531441 * k + 522137 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_16347 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (16347 + 16384 * k)) = 531441 * k + 530246 ∧
    shortcutStep^[20] (9 * (82 + 576 * (16347 + 16384 * k)) - 1) = 531441 * k + 530246 := by
  constructor
  · have arg_eq : 82 + 576 * (16347 + 16384 * k) = 9437184 * k + 9415954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 9415954) = 4718592 * k + 4707977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 4707977) = 7077888 * k + 7061966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 7061966) = 3538944 * k + 3530983 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 3530983) = 5308416 * k + 5296475 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 5296475) = 7962624 * k + 7944713 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 7944713) = 11943936 * k + 11917070 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 11917070) = 5971968 * k + 5958535 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 5958535) = 8957952 * k + 8937803 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 8937803) = 13436928 * k + 13406705 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 13406705) = 20155392 * k + 20110058 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 20110058) = 10077696 * k + 10055029 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 10055029) = 15116544 * k + 15082544 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 15082544) = 7558272 * k + 7541272 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7541272) = 3779136 * k + 3770636 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 3770636) = 1889568 * k + 1885318 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1885318) = 944784 * k + 942659 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 942659) = 1417176 * k + 1413989 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1413989) = 2125764 * k + 2120984 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 2120984) = 1062882 * k + 1060492 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 1060492) = 531441 * k + 530246 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (16347 + 16384 * k)) - 1 = 84934656 * k + 84743585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 84743585) = 127401984 * k + 127115378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 127115378) = 63700992 * k + 63557689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 63557689) = 95551488 * k + 95336534 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 95336534) = 47775744 * k + 47668267 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 47668267) = 71663616 * k + 71502401 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 71502401) = 107495424 * k + 107253602 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 107253602) = 53747712 * k + 53626801 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 53626801) = 80621568 * k + 80440202 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 80440202) = 40310784 * k + 40220101 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 40220101) = 60466176 * k + 60330152 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 60330152) = 30233088 * k + 30165076 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 30165076) = 15116544 * k + 15082538 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 15082538) = 7558272 * k + 7541269 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 7541269) = 11337408 * k + 11311904 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 11311904) = 5668704 * k + 5655952 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 5655952) = 2834352 * k + 2827976 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 2827976) = 1417176 * k + 1413988 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 1413988) = 708588 * k + 706994 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 706994) = 354294 * k + 353497 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 353497) = 531441 * k + 530246 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end CollatzConjecture.QBDirectMeeting20D
