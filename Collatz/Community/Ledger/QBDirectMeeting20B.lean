import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 20, B: new classes mod 16384

lean-e, 2026-12-16. Shard B of the 59 new exactly-20 classes
mod 16384 (223 total with t<=19 lifts; completeness script-only
audit/gen_lean_e_paid20.py + n-3d8fd8764c, not asserted in Lean).
Each class meets at t=20 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty20 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting20B

open CollatzConjecture.QBDirectMeeting

theorem meet20_5027 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (5027 + 16384 * k)) = 531441 * k + 163064 ∧
    shortcutStep^[20] (9 * (82 + 576 * (5027 + 16384 * k)) - 1) = 531441 * k + 163064 := by
  constructor
  · have arg_eq : 82 + 576 * (5027 + 16384 * k) = 9437184 * k + 2895634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2895634) = 4718592 * k + 1447817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1447817) = 7077888 * k + 2171726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2171726) = 3538944 * k + 1085863 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1085863) = 5308416 * k + 1628795 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1628795) = 7962624 * k + 2443193 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2443193) = 11943936 * k + 3664790 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3664790) = 5971968 * k + 1832395 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 1832395) = 8957952 * k + 2748593 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 2748593) = 13436928 * k + 4122890 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4122890) = 6718464 * k + 2061445 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2061445) = 10077696 * k + 3092168 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3092168) = 5038848 * k + 1546084 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1546084) = 2519424 * k + 773042 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 773042) = 1259712 * k + 386521 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 386521) = 1889568 * k + 579782 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 579782) = 944784 * k + 289891 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 289891) = 1417176 * k + 434837 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 434837) = 2125764 * k + 652256 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 652256) = 1062882 * k + 326128 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 326128) = 531441 * k + 163064 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (5027 + 16384 * k)) - 1 = 84934656 * k + 26060705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 26060705) = 127401984 * k + 39091058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 39091058) = 63700992 * k + 19545529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 19545529) = 95551488 * k + 29318294 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 29318294) = 47775744 * k + 14659147 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 14659147) = 71663616 * k + 21988721 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 21988721) = 107495424 * k + 32983082 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 32983082) = 53747712 * k + 16491541 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 16491541) = 80621568 * k + 24737312 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 24737312) = 40310784 * k + 12368656 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 12368656) = 20155392 * k + 6184328 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 6184328) = 10077696 * k + 3092164 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3092164) = 5038848 * k + 1546082 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1546082) = 2519424 * k + 773041 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 773041) = 3779136 * k + 1159562 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1159562) = 1889568 * k + 579781 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 579781) = 2834352 * k + 869672 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 869672) = 1417176 * k + 434836 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 434836) = 708588 * k + 217418 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 217418) = 354294 * k + 108709 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 108709) = 531441 * k + 163064 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_5267 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (5267 + 16384 * k)) = 531441 * k + 170849 ∧
    shortcutStep^[20] (9 * (82 + 576 * (5267 + 16384 * k)) - 1) = 531441 * k + 170849 := by
  constructor
  · have arg_eq : 82 + 576 * (5267 + 16384 * k) = 9437184 * k + 3033874 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3033874) = 4718592 * k + 1516937 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1516937) = 7077888 * k + 2275406 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2275406) = 3538944 * k + 1137703 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1137703) = 5308416 * k + 1706555 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1706555) = 7962624 * k + 2559833 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2559833) = 11943936 * k + 3839750 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3839750) = 5971968 * k + 1919875 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 1919875) = 8957952 * k + 2879813 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 2879813) = 13436928 * k + 4319720 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4319720) = 6718464 * k + 2159860 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2159860) = 3359232 * k + 1079930 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1079930) = 1679616 * k + 539965 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 539965) = 2519424 * k + 809948 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 809948) = 1259712 * k + 404974 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 404974) = 629856 * k + 202487 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 202487) = 944784 * k + 303731 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 303731) = 1417176 * k + 455597 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 455597) = 2125764 * k + 683396 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 683396) = 1062882 * k + 341698 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 341698) = 531441 * k + 170849 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (5267 + 16384 * k)) - 1 = 84934656 * k + 27304865 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 27304865) = 127401984 * k + 40957298 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 40957298) = 63700992 * k + 20478649 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 20478649) = 95551488 * k + 30717974 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 30717974) = 47775744 * k + 15358987 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 15358987) = 71663616 * k + 23038481 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 23038481) = 107495424 * k + 34557722 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 34557722) = 53747712 * k + 17278861 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 17278861) = 80621568 * k + 25918292 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 25918292) = 40310784 * k + 12959146 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 12959146) = 20155392 * k + 6479573 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 6479573) = 30233088 * k + 9719360 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 9719360) = 15116544 * k + 4859680 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 4859680) = 7558272 * k + 2429840 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2429840) = 3779136 * k + 1214920 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1214920) = 1889568 * k + 607460 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 607460) = 944784 * k + 303730 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 303730) = 472392 * k + 151865 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 151865) = 708588 * k + 227798 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 227798) = 354294 * k + 113899 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 113899) = 531441 * k + 170849 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_5671 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (5671 + 16384 * k)) = 531441 * k + 183953 ∧
    shortcutStep^[20] (9 * (82 + 576 * (5671 + 16384 * k)) - 1) = 531441 * k + 183953 := by
  constructor
  · have arg_eq : 82 + 576 * (5671 + 16384 * k) = 9437184 * k + 3266578 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3266578) = 4718592 * k + 1633289 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1633289) = 7077888 * k + 2449934 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2449934) = 3538944 * k + 1224967 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1224967) = 5308416 * k + 1837451 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1837451) = 7962624 * k + 2756177 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2756177) = 11943936 * k + 4134266 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4134266) = 5971968 * k + 2067133 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2067133) = 8957952 * k + 3100700 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3100700) = 4478976 * k + 1550350 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1550350) = 2239488 * k + 775175 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 775175) = 3359232 * k + 1162763 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1162763) = 5038848 * k + 1744145 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1744145) = 7558272 * k + 2616218 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2616218) = 3779136 * k + 1308109 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1308109) = 5668704 * k + 1962164 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1962164) = 2834352 * k + 981082 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 981082) = 1417176 * k + 490541 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 490541) = 2125764 * k + 735812 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 735812) = 1062882 * k + 367906 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 367906) = 531441 * k + 183953 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (5671 + 16384 * k)) - 1 = 84934656 * k + 29399201 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 29399201) = 127401984 * k + 44098802 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 44098802) = 63700992 * k + 22049401 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 22049401) = 95551488 * k + 33074102 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 33074102) = 47775744 * k + 16537051 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 16537051) = 71663616 * k + 24805577 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 24805577) = 107495424 * k + 37208366 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 37208366) = 53747712 * k + 18604183 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 18604183) = 80621568 * k + 27906275 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 27906275) = 120932352 * k + 41859413 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 41859413) = 181398528 * k + 62789120 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (181398528 * k + 62789120) = 90699264 * k + 31394560 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (90699264 * k + 31394560) = 45349632 * k + 15697280 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 15697280) = 22674816 * k + 7848640 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 7848640) = 11337408 * k + 3924320 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 3924320) = 5668704 * k + 1962160 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1962160) = 2834352 * k + 981080 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 981080) = 1417176 * k + 490540 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 490540) = 708588 * k + 245270 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 245270) = 354294 * k + 122635 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 122635) = 531441 * k + 183953 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_5838 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (5838 + 16384 * k)) = 1594323 * k + 568109 ∧
    shortcutStep^[20] (9 * (82 + 576 * (5838 + 16384 * k)) - 1) = 1594323 * k + 568109 := by
  constructor
  · have arg_eq : 82 + 576 * (5838 + 16384 * k) = 9437184 * k + 3362770 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3362770) = 4718592 * k + 1681385 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1681385) = 7077888 * k + 2522078 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2522078) = 3538944 * k + 1261039 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1261039) = 5308416 * k + 1891559 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1891559) = 7962624 * k + 2837339 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2837339) = 11943936 * k + 4256009 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4256009) = 17915904 * k + 6384014 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 6384014) = 8957952 * k + 3192007 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3192007) = 13436928 * k + 4788011 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4788011) = 20155392 * k + 7182017 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7182017) = 30233088 * k + 10773026 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 10773026) = 15116544 * k + 5386513 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5386513) = 22674816 * k + 8079770 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 8079770) = 11337408 * k + 4039885 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4039885) = 17006112 * k + 6059828 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 6059828) = 8503056 * k + 3029914 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 3029914) = 4251528 * k + 1514957 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1514957) = 6377292 * k + 2272436 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2272436) = 3188646 * k + 1136218 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1136218) = 1594323 * k + 568109 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (5838 + 16384 * k)) - 1 = 84934656 * k + 30264929 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 30264929) = 127401984 * k + 45397394 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 45397394) = 63700992 * k + 22698697 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 22698697) = 95551488 * k + 34048046 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 34048046) = 47775744 * k + 17024023 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 17024023) = 71663616 * k + 25536035 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 25536035) = 107495424 * k + 38304053 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 38304053) = 161243136 * k + 57456080 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 57456080) = 80621568 * k + 28728040 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 28728040) = 40310784 * k + 14364020 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 14364020) = 20155392 * k + 7182010 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7182010) = 10077696 * k + 3591005 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3591005) = 15116544 * k + 5386508 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5386508) = 7558272 * k + 2693254 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2693254) = 3779136 * k + 1346627 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1346627) = 5668704 * k + 2019941 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2019941) = 8503056 * k + 3029912 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 3029912) = 4251528 * k + 1514956 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1514956) = 2125764 * k + 757478 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 757478) = 1062882 * k + 378739 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 378739) = 1594323 * k + 568109 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_5902 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (5902 + 16384 * k)) = 1594323 * k + 574337 ∧
    shortcutStep^[20] (9 * (82 + 576 * (5902 + 16384 * k)) - 1) = 1594323 * k + 574337 := by
  constructor
  · have arg_eq : 82 + 576 * (5902 + 16384 * k) = 9437184 * k + 3399634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3399634) = 4718592 * k + 1699817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1699817) = 7077888 * k + 2549726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2549726) = 3538944 * k + 1274863 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1274863) = 5308416 * k + 1912295 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1912295) = 7962624 * k + 2868443 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2868443) = 11943936 * k + 4302665 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4302665) = 17915904 * k + 6453998 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 6453998) = 8957952 * k + 3226999 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3226999) = 13436928 * k + 4840499 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4840499) = 20155392 * k + 7260749 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7260749) = 30233088 * k + 10891124 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 10891124) = 15116544 * k + 5445562 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5445562) = 7558272 * k + 2722781 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2722781) = 11337408 * k + 4084172 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4084172) = 5668704 * k + 2042086 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2042086) = 2834352 * k + 1021043 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1021043) = 4251528 * k + 1531565 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1531565) = 6377292 * k + 2297348 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2297348) = 3188646 * k + 1148674 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1148674) = 1594323 * k + 574337 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (5902 + 16384 * k)) - 1 = 84934656 * k + 30596705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 30596705) = 127401984 * k + 45895058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 45895058) = 63700992 * k + 22947529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 22947529) = 95551488 * k + 34421294 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 34421294) = 47775744 * k + 17210647 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 17210647) = 71663616 * k + 25815971 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 25815971) = 107495424 * k + 38723957 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 38723957) = 161243136 * k + 58085936 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 58085936) = 80621568 * k + 29042968 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 29042968) = 40310784 * k + 14521484 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 14521484) = 20155392 * k + 7260742 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7260742) = 10077696 * k + 3630371 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3630371) = 15116544 * k + 5445557 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5445557) = 22674816 * k + 8168336 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 8168336) = 11337408 * k + 4084168 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4084168) = 5668704 * k + 2042084 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2042084) = 2834352 * k + 1021042 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1021042) = 1417176 * k + 510521 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 510521) = 2125764 * k + 765782 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 765782) = 1062882 * k + 382891 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 382891) = 1594323 * k + 574337 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_6147 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (6147 + 16384 * k)) = 1594323 * k + 598178 ∧
    shortcutStep^[20] (9 * (82 + 576 * (6147 + 16384 * k)) - 1) = 1594323 * k + 598178 := by
  constructor
  · have arg_eq : 82 + 576 * (6147 + 16384 * k) = 9437184 * k + 3540754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3540754) = 4718592 * k + 1770377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1770377) = 7077888 * k + 2655566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2655566) = 3538944 * k + 1327783 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1327783) = 5308416 * k + 1991675 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1991675) = 7962624 * k + 2987513 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2987513) = 11943936 * k + 4481270 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4481270) = 5971968 * k + 2240635 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2240635) = 8957952 * k + 3360953 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3360953) = 13436928 * k + 5041430 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 5041430) = 6718464 * k + 2520715 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2520715) = 10077696 * k + 3781073 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3781073) = 15116544 * k + 5671610 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5671610) = 7558272 * k + 2835805 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2835805) = 11337408 * k + 4253708 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4253708) = 5668704 * k + 2126854 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2126854) = 2834352 * k + 1063427 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1063427) = 4251528 * k + 1595141 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1595141) = 6377292 * k + 2392712 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2392712) = 3188646 * k + 1196356 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1196356) = 1594323 * k + 598178 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (6147 + 16384 * k)) - 1 = 84934656 * k + 31866785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 31866785) = 127401984 * k + 47800178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 47800178) = 63700992 * k + 23900089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 23900089) = 95551488 * k + 35850134 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 35850134) = 47775744 * k + 17925067 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 17925067) = 71663616 * k + 26887601 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 26887601) = 107495424 * k + 40331402 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 40331402) = 53747712 * k + 20165701 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 20165701) = 80621568 * k + 30248552 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 30248552) = 40310784 * k + 15124276 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 15124276) = 20155392 * k + 7562138 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7562138) = 10077696 * k + 3781069 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3781069) = 15116544 * k + 5671604 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5671604) = 7558272 * k + 2835802 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2835802) = 3779136 * k + 1417901 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1417901) = 5668704 * k + 2126852 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2126852) = 2834352 * k + 1063426 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1063426) = 1417176 * k + 531713 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 531713) = 2125764 * k + 797570 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 797570) = 1062882 * k + 398785 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 398785) = 1594323 * k + 598178 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_6209 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (6209 + 16384 * k)) = 531441 * k + 201404 ∧
    shortcutStep^[20] (9 * (82 + 576 * (6209 + 16384 * k)) - 1) = 531441 * k + 201404 := by
  constructor
  · have arg_eq : 82 + 576 * (6209 + 16384 * k) = 9437184 * k + 3576466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3576466) = 4718592 * k + 1788233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1788233) = 7077888 * k + 2682350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2682350) = 3538944 * k + 1341175 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1341175) = 5308416 * k + 2011763 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2011763) = 7962624 * k + 3017645 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3017645) = 11943936 * k + 4526468 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4526468) = 5971968 * k + 2263234 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2263234) = 2985984 * k + 1131617 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1131617) = 4478976 * k + 1697426 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1697426) = 2239488 * k + 848713 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 848713) = 3359232 * k + 1273070 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1273070) = 1679616 * k + 636535 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 636535) = 2519424 * k + 954803 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 954803) = 3779136 * k + 1432205 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1432205) = 5668704 * k + 2148308 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2148308) = 2834352 * k + 1074154 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1074154) = 1417176 * k + 537077 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 537077) = 2125764 * k + 805616 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 805616) = 1062882 * k + 402808 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 402808) = 531441 * k + 201404 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (6209 + 16384 * k)) - 1 = 84934656 * k + 32188193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 32188193) = 127401984 * k + 48282290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 48282290) = 63700992 * k + 24141145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 24141145) = 95551488 * k + 36211718 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 36211718) = 47775744 * k + 18105859 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 18105859) = 71663616 * k + 27158789 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 27158789) = 107495424 * k + 40738184 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 40738184) = 53747712 * k + 20369092 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 20369092) = 26873856 * k + 10184546 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 10184546) = 13436928 * k + 5092273 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 5092273) = 20155392 * k + 7638410 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 7638410) = 10077696 * k + 3819205 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3819205) = 15116544 * k + 5728808 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5728808) = 7558272 * k + 2864404 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2864404) = 3779136 * k + 1432202 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1432202) = 1889568 * k + 716101 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 716101) = 2834352 * k + 1074152 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1074152) = 1417176 * k + 537076 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 537076) = 708588 * k + 268538 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 268538) = 354294 * k + 134269 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 134269) = 531441 * k + 201404 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_6310 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (6310 + 16384 * k)) = 531441 * k + 204680 ∧
    shortcutStep^[20] (9 * (82 + 576 * (6310 + 16384 * k)) - 1) = 531441 * k + 204680 := by
  constructor
  · have arg_eq : 82 + 576 * (6310 + 16384 * k) = 9437184 * k + 3634642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3634642) = 4718592 * k + 1817321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1817321) = 7077888 * k + 2725982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2725982) = 3538944 * k + 1362991 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1362991) = 5308416 * k + 2044487 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2044487) = 7962624 * k + 3066731 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3066731) = 11943936 * k + 4600097 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4600097) = 17915904 * k + 6900146 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 6900146) = 8957952 * k + 3450073 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3450073) = 13436928 * k + 5175110 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 5175110) = 6718464 * k + 2587555 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2587555) = 10077696 * k + 3881333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3881333) = 15116544 * k + 5822000 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5822000) = 7558272 * k + 2911000 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2911000) = 3779136 * k + 1455500 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1455500) = 1889568 * k + 727750 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 727750) = 944784 * k + 363875 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 363875) = 1417176 * k + 545813 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 545813) = 2125764 * k + 818720 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 818720) = 1062882 * k + 409360 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 409360) = 531441 * k + 204680 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (6310 + 16384 * k)) - 1 = 84934656 * k + 32711777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 32711777) = 127401984 * k + 49067666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 49067666) = 63700992 * k + 24533833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 24533833) = 95551488 * k + 36800750 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 36800750) = 47775744 * k + 18400375 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 18400375) = 71663616 * k + 27600563 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 27600563) = 107495424 * k + 41400845 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 41400845) = 161243136 * k + 62101268 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 62101268) = 80621568 * k + 31050634 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 31050634) = 40310784 * k + 15525317 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 15525317) = 60466176 * k + 23287976 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 23287976) = 30233088 * k + 11643988 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 11643988) = 15116544 * k + 5821994 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5821994) = 7558272 * k + 2910997 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2910997) = 11337408 * k + 4366496 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4366496) = 5668704 * k + 2183248 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2183248) = 2834352 * k + 1091624 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1091624) = 1417176 * k + 545812 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 545812) = 708588 * k + 272906 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 272906) = 354294 * k + 136453 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 136453) = 531441 * k + 204680 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_6335 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (6335 + 16384 * k)) = 1594323 * k + 616472 ∧
    shortcutStep^[20] (9 * (82 + 576 * (6335 + 16384 * k)) - 1) = 1594323 * k + 616472 := by
  constructor
  · have arg_eq : 82 + 576 * (6335 + 16384 * k) = 9437184 * k + 3649042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3649042) = 4718592 * k + 1824521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1824521) = 7077888 * k + 2736782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2736782) = 3538944 * k + 1368391 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1368391) = 5308416 * k + 2052587 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2052587) = 7962624 * k + 3078881 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3078881) = 11943936 * k + 4618322 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4618322) = 5971968 * k + 2309161 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2309161) = 8957952 * k + 3463742 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 3463742) = 4478976 * k + 1731871 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1731871) = 6718464 * k + 2597807 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2597807) = 10077696 * k + 3896711 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 3896711) = 15116544 * k + 5845067 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5845067) = 22674816 * k + 8767601 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 8767601) = 34012224 * k + 13151402 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 13151402) = 17006112 * k + 6575701 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 6575701) = 25509168 * k + 9863552 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 9863552) = 12754584 * k + 4931776 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 4931776) = 6377292 * k + 2465888 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2465888) = 3188646 * k + 1232944 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1232944) = 1594323 * k + 616472 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (6335 + 16384 * k)) - 1 = 84934656 * k + 32841377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 32841377) = 127401984 * k + 49262066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 49262066) = 63700992 * k + 24631033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 24631033) = 95551488 * k + 36946550 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 36946550) = 47775744 * k + 18473275 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 18473275) = 71663616 * k + 27709913 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 27709913) = 107495424 * k + 41564870 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 41564870) = 53747712 * k + 20782435 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 20782435) = 80621568 * k + 31173653 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 31173653) = 120932352 * k + 46760480 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 46760480) = 60466176 * k + 23380240 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 23380240) = 30233088 * k + 11690120 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 11690120) = 15116544 * k + 5845060 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 5845060) = 7558272 * k + 2922530 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2922530) = 3779136 * k + 1461265 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1461265) = 5668704 * k + 2191898 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2191898) = 2834352 * k + 1095949 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1095949) = 4251528 * k + 1643924 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1643924) = 2125764 * k + 821962 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 821962) = 1062882 * k + 410981 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 410981) = 1594323 * k + 616472 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_6436 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (6436 + 16384 * k)) = 1594323 * k + 626300 ∧
    shortcutStep^[20] (9 * (82 + 576 * (6436 + 16384 * k)) - 1) = 1594323 * k + 626300 := by
  constructor
  · have arg_eq : 82 + 576 * (6436 + 16384 * k) = 9437184 * k + 3707218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 3707218) = 4718592 * k + 1853609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1853609) = 7077888 * k + 2780414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2780414) = 3538944 * k + 1390207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1390207) = 5308416 * k + 2085311 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2085311) = 7962624 * k + 3127967 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3127967) = 11943936 * k + 4691951 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 4691951) = 17915904 * k + 7037927 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 7037927) = 26873856 * k + 10556891 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 10556891) = 40310784 * k + 15835337 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 15835337) = 60466176 * k + 23753006 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 23753006) = 30233088 * k + 11876503 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 11876503) = 45349632 * k + 17814755 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 17814755) = 68024448 * k + 26722133 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (68024448 * k + 26722133) = 102036672 * k + 40083200 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (102036672 * k + 40083200) = 51018336 * k + 20041600 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (51018336 * k + 20041600) = 25509168 * k + 10020800 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 10020800) = 12754584 * k + 5010400 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 5010400) = 6377292 * k + 2505200 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 2505200) = 3188646 * k + 1252600 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1252600) = 1594323 * k + 626300 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (6436 + 16384 * k)) - 1 = 84934656 * k + 33364961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 33364961) = 127401984 * k + 50047442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 50047442) = 63700992 * k + 25023721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 25023721) = 95551488 * k + 37535582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 37535582) = 47775744 * k + 18767791 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 18767791) = 71663616 * k + 28151687 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 28151687) = 107495424 * k + 42227531 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 42227531) = 161243136 * k + 63341297 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 63341297) = 241864704 * k + 95011946 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 95011946) = 120932352 * k + 47505973 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 47505973) = 181398528 * k + 71258960 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (181398528 * k + 71258960) = 90699264 * k + 35629480 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (90699264 * k + 35629480) = 45349632 * k + 17814740 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 17814740) = 22674816 * k + 8907370 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 8907370) = 11337408 * k + 4453685 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 4453685) = 17006112 * k + 6680528 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 6680528) = 8503056 * k + 3340264 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 3340264) = 4251528 * k + 1670132 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1670132) = 2125764 * k + 835066 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 835066) = 1062882 * k + 417533 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 417533) = 1594323 * k + 626300 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_7771 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (7771 + 16384 * k)) = 1594323 * k + 756209 ∧
    shortcutStep^[20] (9 * (82 + 576 * (7771 + 16384 * k)) - 1) = 1594323 * k + 756209 := by
  constructor
  · have arg_eq : 82 + 576 * (7771 + 16384 * k) = 9437184 * k + 4476178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4476178) = 4718592 * k + 2238089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2238089) = 7077888 * k + 3357134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3357134) = 3538944 * k + 1678567 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1678567) = 5308416 * k + 2517851 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2517851) = 7962624 * k + 3776777 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3776777) = 11943936 * k + 5665166 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 5665166) = 5971968 * k + 2832583 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2832583) = 8957952 * k + 4248875 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 4248875) = 13436928 * k + 6373313 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6373313) = 20155392 * k + 9559970 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 9559970) = 10077696 * k + 4779985 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 4779985) = 15116544 * k + 7169978 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7169978) = 7558272 * k + 3584989 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3584989) = 11337408 * k + 5377484 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5377484) = 5668704 * k + 2688742 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2688742) = 2834352 * k + 1344371 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1344371) = 4251528 * k + 2016557 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2016557) = 6377292 * k + 3024836 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3024836) = 3188646 * k + 1512418 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1512418) = 1594323 * k + 756209 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (7771 + 16384 * k)) - 1 = 84934656 * k + 40285601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 40285601) = 127401984 * k + 60428402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 60428402) = 63700992 * k + 30214201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 30214201) = 95551488 * k + 45321302 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 45321302) = 47775744 * k + 22660651 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 22660651) = 71663616 * k + 33990977 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 33990977) = 107495424 * k + 50986466 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 50986466) = 53747712 * k + 25493233 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 25493233) = 80621568 * k + 38239850 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 38239850) = 40310784 * k + 19119925 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 19119925) = 60466176 * k + 28679888 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 28679888) = 30233088 * k + 14339944 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 14339944) = 15116544 * k + 7169972 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7169972) = 7558272 * k + 3584986 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3584986) = 3779136 * k + 1792493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1792493) = 5668704 * k + 2688740 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2688740) = 2834352 * k + 1344370 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1344370) = 1417176 * k + 672185 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 672185) = 2125764 * k + 1008278 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1008278) = 1062882 * k + 504139 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 504139) = 1594323 * k + 756209 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_7817 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (7817 + 16384 * k)) = 177147 * k + 84521 ∧
    shortcutStep^[20] (9 * (82 + 576 * (7817 + 16384 * k)) - 1) = 177147 * k + 84521 := by
  constructor
  · have arg_eq : 82 + 576 * (7817 + 16384 * k) = 9437184 * k + 4502674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4502674) = 4718592 * k + 2251337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2251337) = 7077888 * k + 3377006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3377006) = 3538944 * k + 1688503 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1688503) = 5308416 * k + 2532755 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2532755) = 7962624 * k + 3799133 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3799133) = 11943936 * k + 5698700 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 5698700) = 5971968 * k + 2849350 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2849350) = 2985984 * k + 1424675 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1424675) = 4478976 * k + 2137013 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2137013) = 6718464 * k + 3205520 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3205520) = 3359232 * k + 1602760 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1602760) = 1679616 * k + 801380 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 801380) = 839808 * k + 400690 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 400690) = 419904 * k + 200345 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 200345) = 629856 * k + 300518 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 300518) = 314928 * k + 150259 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 150259) = 472392 * k + 225389 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 225389) = 708588 * k + 338084 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 338084) = 354294 * k + 169042 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 169042) = 177147 * k + 84521 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (7817 + 16384 * k)) - 1 = 84934656 * k + 40524065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 40524065) = 127401984 * k + 60786098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 60786098) = 63700992 * k + 30393049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 30393049) = 95551488 * k + 45589574 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 45589574) = 47775744 * k + 22794787 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 22794787) = 71663616 * k + 34192181 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 34192181) = 107495424 * k + 51288272 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 51288272) = 53747712 * k + 25644136 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 25644136) = 26873856 * k + 12822068 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 12822068) = 13436928 * k + 6411034 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6411034) = 6718464 * k + 3205517 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3205517) = 10077696 * k + 4808276 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 4808276) = 5038848 * k + 2404138 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2404138) = 2519424 * k + 1202069 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1202069) = 3779136 * k + 1803104 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1803104) = 1889568 * k + 901552 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 901552) = 944784 * k + 450776 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 450776) = 472392 * k + 225388 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 225388) = 236196 * k + 112694 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 112694) = 118098 * k + 56347 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 56347) = 177147 * k + 84521 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_7833 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (7833 + 16384 * k)) = 531441 * k + 254081 ∧
    shortcutStep^[20] (9 * (82 + 576 * (7833 + 16384 * k)) - 1) = 531441 * k + 254081 := by
  constructor
  · have arg_eq : 82 + 576 * (7833 + 16384 * k) = 9437184 * k + 4511890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4511890) = 4718592 * k + 2255945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2255945) = 7077888 * k + 3383918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3383918) = 3538944 * k + 1691959 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1691959) = 5308416 * k + 2537939 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2537939) = 7962624 * k + 3806909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3806909) = 11943936 * k + 5710364 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 5710364) = 5971968 * k + 2855182 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 2855182) = 2985984 * k + 1427591 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1427591) = 4478976 * k + 2141387 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2141387) = 6718464 * k + 3212081 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3212081) = 10077696 * k + 4818122 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 4818122) = 5038848 * k + 2409061 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2409061) = 7558272 * k + 3613592 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3613592) = 3779136 * k + 1806796 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1806796) = 1889568 * k + 903398 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 903398) = 944784 * k + 451699 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 451699) = 1417176 * k + 677549 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 677549) = 2125764 * k + 1016324 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1016324) = 1062882 * k + 508162 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 508162) = 531441 * k + 254081 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (7833 + 16384 * k)) - 1 = 84934656 * k + 40607009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 40607009) = 127401984 * k + 60910514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 60910514) = 63700992 * k + 30455257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 30455257) = 95551488 * k + 45682886 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 45682886) = 47775744 * k + 22841443 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 22841443) = 71663616 * k + 34262165 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 34262165) = 107495424 * k + 51393248 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 51393248) = 53747712 * k + 25696624 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 25696624) = 26873856 * k + 12848312 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 12848312) = 13436928 * k + 6424156 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6424156) = 6718464 * k + 3212078 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3212078) = 3359232 * k + 1606039 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1606039) = 5038848 * k + 2409059 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2409059) = 7558272 * k + 3613589 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3613589) = 11337408 * k + 5420384 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5420384) = 5668704 * k + 2710192 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2710192) = 2834352 * k + 1355096 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1355096) = 1417176 * k + 677548 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 677548) = 708588 * k + 338774 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 338774) = 354294 * k + 169387 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 169387) = 531441 * k + 254081 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_7920 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (7920 + 16384 * k)) = 1594323 * k + 770708 ∧
    shortcutStep^[20] (9 * (82 + 576 * (7920 + 16384 * k)) - 1) = 1594323 * k + 770708 := by
  constructor
  · have arg_eq : 82 + 576 * (7920 + 16384 * k) = 9437184 * k + 4562002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4562002) = 4718592 * k + 2281001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2281001) = 7077888 * k + 3421502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3421502) = 3538944 * k + 1710751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1710751) = 5308416 * k + 2566127 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2566127) = 7962624 * k + 3849191 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3849191) = 11943936 * k + 5773787 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 5773787) = 17915904 * k + 8660681 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 8660681) = 26873856 * k + 12991022 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 12991022) = 13436928 * k + 6495511 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6495511) = 20155392 * k + 9743267 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 9743267) = 30233088 * k + 14614901 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 14614901) = 45349632 * k + 21922352 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 21922352) = 22674816 * k + 10961176 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 10961176) = 11337408 * k + 5480588 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5480588) = 5668704 * k + 2740294 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2740294) = 2834352 * k + 1370147 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1370147) = 4251528 * k + 2055221 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2055221) = 6377292 * k + 3082832 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3082832) = 3188646 * k + 1541416 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1541416) = 1594323 * k + 770708 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (7920 + 16384 * k)) - 1 = 84934656 * k + 41058017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 41058017) = 127401984 * k + 61587026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 61587026) = 63700992 * k + 30793513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 30793513) = 95551488 * k + 46190270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 46190270) = 47775744 * k + 23095135 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 23095135) = 71663616 * k + 34642703 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 34642703) = 107495424 * k + 51964055 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 51964055) = 161243136 * k + 77946083 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 77946083) = 241864704 * k + 116919125 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 116919125) = 362797056 * k + 175378688 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (362797056 * k + 175378688) = 181398528 * k + 87689344 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (181398528 * k + 87689344) = 90699264 * k + 43844672 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (90699264 * k + 43844672) = 45349632 * k + 21922336 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 21922336) = 22674816 * k + 10961168 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 10961168) = 11337408 * k + 5480584 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5480584) = 5668704 * k + 2740292 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2740292) = 2834352 * k + 1370146 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1370146) = 1417176 * k + 685073 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 685073) = 2125764 * k + 1027610 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1027610) = 1062882 * k + 513805 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 513805) = 1594323 * k + 770708 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_7934 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (7934 + 16384 * k)) = 531441 * k + 257357 ∧
    shortcutStep^[20] (9 * (82 + 576 * (7934 + 16384 * k)) - 1) = 531441 * k + 257357 := by
  constructor
  · have arg_eq : 82 + 576 * (7934 + 16384 * k) = 9437184 * k + 4570066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4570066) = 4718592 * k + 2285033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2285033) = 7077888 * k + 3427550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3427550) = 3538944 * k + 1713775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1713775) = 5308416 * k + 2570663 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2570663) = 7962624 * k + 3855995 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 3855995) = 11943936 * k + 5783993 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 5783993) = 17915904 * k + 8675990 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 8675990) = 8957952 * k + 4337995 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 4337995) = 13436928 * k + 6506993 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 6506993) = 20155392 * k + 9760490 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 9760490) = 10077696 * k + 4880245 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 4880245) = 15116544 * k + 7320368 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7320368) = 7558272 * k + 3660184 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3660184) = 3779136 * k + 1830092 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1830092) = 1889568 * k + 915046 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 915046) = 944784 * k + 457523 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 457523) = 1417176 * k + 686285 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 686285) = 2125764 * k + 1029428 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1029428) = 1062882 * k + 514714 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 514714) = 531441 * k + 257357 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (7934 + 16384 * k)) - 1 = 84934656 * k + 41130593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 41130593) = 127401984 * k + 61695890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 61695890) = 63700992 * k + 30847945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 30847945) = 95551488 * k + 46271918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 46271918) = 47775744 * k + 23135959 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 23135959) = 71663616 * k + 34703939 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 34703939) = 107495424 * k + 52055909 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 52055909) = 161243136 * k + 78083864 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 78083864) = 80621568 * k + 39041932 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 39041932) = 40310784 * k + 19520966 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 19520966) = 20155392 * k + 9760483 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 9760483) = 30233088 * k + 14640725 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 14640725) = 45349632 * k + 21961088 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 21961088) = 22674816 * k + 10980544 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 10980544) = 11337408 * k + 5490272 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5490272) = 5668704 * k + 2745136 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2745136) = 2834352 * k + 1372568 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1372568) = 1417176 * k + 686284 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 686284) = 708588 * k + 343142 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 343142) = 354294 * k + 171571 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 171571) = 531441 * k + 257357 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end CollatzConjecture.QBDirectMeeting20B
