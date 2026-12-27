import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 20, A: new classes mod 16384

lean-e, 2026-12-16. Shard A of the 59 new exactly-20 classes
mod 16384 (223 total with t<=19 lifts; completeness script-only
audit/gen_lean_e_paid20.py + n-3d8fd8764c, not asserted in Lean).
Each class meets at t=20 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty20 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting20A

open CollatzConjecture.QBDirectMeeting

theorem meet20_334 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (334 + 16384 * k)) = 1594323 * k + 32516 ∧
    shortcutStep^[20] (9 * (82 + 576 * (334 + 16384 * k)) - 1) = 1594323 * k + 32516 := by
  constructor
  · have arg_eq : 82 + 576 * (334 + 16384 * k) = 9437184 * k + 192466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 192466) = 4718592 * k + 96233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 96233) = 7077888 * k + 144350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 144350) = 3538944 * k + 72175 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 72175) = 5308416 * k + 108263 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 108263) = 7962624 * k + 162395 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 162395) = 11943936 * k + 243593 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 243593) = 17915904 * k + 365390 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 365390) = 8957952 * k + 182695 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 182695) = 13436928 * k + 274043 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 274043) = 20155392 * k + 411065 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 411065) = 30233088 * k + 616598 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 616598) = 15116544 * k + 308299 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 308299) = 22674816 * k + 462449 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 462449) = 34012224 * k + 693674 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 693674) = 17006112 * k + 346837 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 346837) = 25509168 * k + 520256 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 520256) = 12754584 * k + 260128 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 260128) = 6377292 * k + 130064 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 130064) = 3188646 * k + 65032 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 65032) = 1594323 * k + 32516 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (334 + 16384 * k)) - 1 = 84934656 * k + 1732193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 1732193) = 127401984 * k + 2598290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 2598290) = 63700992 * k + 1299145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 1299145) = 95551488 * k + 1948718 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 1948718) = 47775744 * k + 974359 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 974359) = 71663616 * k + 1461539 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 1461539) = 107495424 * k + 2192309 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 2192309) = 161243136 * k + 3288464 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 3288464) = 80621568 * k + 1644232 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 1644232) = 40310784 * k + 822116 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 822116) = 20155392 * k + 411058 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 411058) = 10077696 * k + 205529 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 205529) = 15116544 * k + 308294 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 308294) = 7558272 * k + 154147 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 154147) = 11337408 * k + 231221 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 231221) = 17006112 * k + 346832 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 346832) = 8503056 * k + 173416 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 173416) = 4251528 * k + 86708 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 86708) = 2125764 * k + 43354 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 43354) = 1062882 * k + 21677 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 21677) = 1594323 * k + 32516 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_579 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (579 + 16384 * k)) = 1594323 * k + 56357 ∧
    shortcutStep^[20] (9 * (82 + 576 * (579 + 16384 * k)) - 1) = 1594323 * k + 56357 := by
  constructor
  · have arg_eq : 82 + 576 * (579 + 16384 * k) = 9437184 * k + 333586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 333586) = 4718592 * k + 166793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 166793) = 7077888 * k + 250190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 250190) = 3538944 * k + 125095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 125095) = 5308416 * k + 187643 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 187643) = 7962624 * k + 281465 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 281465) = 11943936 * k + 422198 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 422198) = 5971968 * k + 211099 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 211099) = 8957952 * k + 316649 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 316649) = 13436928 * k + 474974 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 474974) = 6718464 * k + 237487 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 237487) = 10077696 * k + 356231 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 356231) = 15116544 * k + 534347 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 534347) = 22674816 * k + 801521 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 801521) = 34012224 * k + 1202282 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 1202282) = 17006112 * k + 601141 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 601141) = 25509168 * k + 901712 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 901712) = 12754584 * k + 450856 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 450856) = 6377292 * k + 225428 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 225428) = 3188646 * k + 112714 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 112714) = 1594323 * k + 56357 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (579 + 16384 * k)) - 1 = 84934656 * k + 3002273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 3002273) = 127401984 * k + 4503410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 4503410) = 63700992 * k + 2251705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 2251705) = 95551488 * k + 3377558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 3377558) = 47775744 * k + 1688779 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 1688779) = 71663616 * k + 2533169 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 2533169) = 107495424 * k + 3799754 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 3799754) = 53747712 * k + 1899877 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 1899877) = 80621568 * k + 2849816 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 2849816) = 40310784 * k + 1424908 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 1424908) = 20155392 * k + 712454 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 712454) = 10077696 * k + 356227 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 356227) = 15116544 * k + 534341 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 534341) = 22674816 * k + 801512 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 801512) = 11337408 * k + 400756 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 400756) = 5668704 * k + 200378 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 200378) = 2834352 * k + 100189 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 100189) = 4251528 * k + 150284 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 150284) = 2125764 * k + 75142 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 75142) = 1062882 * k + 37571 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 37571) = 1594323 * k + 56357 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_857 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (857 + 16384 * k)) = 4782969 * k + 250229 ∧
    shortcutStep^[20] (9 * (82 + 576 * (857 + 16384 * k)) - 1) = 4782969 * k + 250229 := by
  constructor
  · have arg_eq : 82 + 576 * (857 + 16384 * k) = 9437184 * k + 493714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 493714) = 4718592 * k + 246857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 246857) = 7077888 * k + 370286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 370286) = 3538944 * k + 185143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 185143) = 5308416 * k + 277715 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 277715) = 7962624 * k + 416573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 416573) = 11943936 * k + 624860 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 624860) = 5971968 * k + 312430 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 312430) = 2985984 * k + 156215 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 156215) = 4478976 * k + 234323 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 234323) = 6718464 * k + 351485 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 351485) = 10077696 * k + 527228 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 527228) = 5038848 * k + 263614 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 263614) = 2519424 * k + 131807 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 131807) = 3779136 * k + 197711 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 197711) = 5668704 * k + 296567 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 296567) = 8503056 * k + 444851 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 444851) = 12754584 * k + 667277 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 667277) = 19131876 * k + 1000916 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (19131876 * k + 1000916) = 9565938 * k + 500458 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (9565938 * k + 500458) = 4782969 * k + 250229 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (857 + 16384 * k)) - 1 = 84934656 * k + 4443425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 4443425) = 127401984 * k + 6665138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 6665138) = 63700992 * k + 3332569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 3332569) = 95551488 * k + 4998854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 4998854) = 47775744 * k + 2499427 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 2499427) = 71663616 * k + 3749141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 3749141) = 107495424 * k + 5623712 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 5623712) = 53747712 * k + 2811856 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 2811856) = 26873856 * k + 1405928 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 1405928) = 13436928 * k + 702964 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 702964) = 6718464 * k + 351482 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 351482) = 3359232 * k + 175741 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 175741) = 5038848 * k + 263612 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 263612) = 2519424 * k + 131806 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 131806) = 1259712 * k + 65903 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 65903) = 1889568 * k + 98855 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 98855) = 2834352 * k + 148283 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 148283) = 4251528 * k + 222425 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 222425) = 6377292 * k + 333638 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 333638) = 3188646 * k + 166819 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 166819) = 4782969 * k + 250229 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1465 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (1465 + 16384 * k)) = 177147 * k + 15842 ∧
    shortcutStep^[20] (9 * (82 + 576 * (1465 + 16384 * k)) - 1) = 177147 * k + 15842 := by
  constructor
  · have arg_eq : 82 + 576 * (1465 + 16384 * k) = 9437184 * k + 843922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 843922) = 4718592 * k + 421961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 421961) = 7077888 * k + 632942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 632942) = 3538944 * k + 316471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 316471) = 5308416 * k + 474707 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 474707) = 7962624 * k + 712061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 712061) = 11943936 * k + 1068092 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 1068092) = 5971968 * k + 534046 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 534046) = 2985984 * k + 267023 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 267023) = 4478976 * k + 400535 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 400535) = 6718464 * k + 600803 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 600803) = 10077696 * k + 901205 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 901205) = 15116544 * k + 1351808 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 1351808) = 7558272 * k + 675904 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 675904) = 3779136 * k + 337952 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 337952) = 1889568 * k + 168976 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 168976) = 944784 * k + 84488 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 84488) = 472392 * k + 42244 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 42244) = 236196 * k + 21122 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 21122) = 118098 * k + 10561 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 10561) = 177147 * k + 15842 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (1465 + 16384 * k)) - 1 = 84934656 * k + 7595297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 7595297) = 127401984 * k + 11392946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 11392946) = 63700992 * k + 5696473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 5696473) = 95551488 * k + 8544710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 8544710) = 47775744 * k + 4272355 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 4272355) = 71663616 * k + 6408533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 6408533) = 107495424 * k + 9612800 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 9612800) = 53747712 * k + 4806400 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 4806400) = 26873856 * k + 2403200 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 2403200) = 13436928 * k + 1201600 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 1201600) = 6718464 * k + 600800 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 600800) = 3359232 * k + 300400 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 300400) = 1679616 * k + 150200 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 150200) = 839808 * k + 75100 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 75100) = 419904 * k + 37550 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (419904 * k + 37550) = 209952 * k + 18775 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (209952 * k + 18775) = 314928 * k + 28163 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 28163) = 472392 * k + 42245 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 42245) = 708588 * k + 63368 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 63368) = 354294 * k + 31684 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 31684) = 177147 * k + 15842 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_1635 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (1635 + 16384 * k)) = 531441 * k + 53039 ∧
    shortcutStep^[20] (9 * (82 + 576 * (1635 + 16384 * k)) - 1) = 531441 * k + 53039 := by
  constructor
  · have arg_eq : 82 + 576 * (1635 + 16384 * k) = 9437184 * k + 941842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 941842) = 4718592 * k + 470921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 470921) = 7077888 * k + 706382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 706382) = 3538944 * k + 353191 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 353191) = 5308416 * k + 529787 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 529787) = 7962624 * k + 794681 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 794681) = 11943936 * k + 1192022 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 1192022) = 5971968 * k + 596011 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 596011) = 8957952 * k + 894017 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 894017) = 13436928 * k + 1341026 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 1341026) = 6718464 * k + 670513 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 670513) = 10077696 * k + 1005770 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1005770) = 5038848 * k + 502885 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 502885) = 7558272 * k + 754328 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 754328) = 3779136 * k + 377164 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 377164) = 1889568 * k + 188582 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 188582) = 944784 * k + 94291 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 94291) = 1417176 * k + 141437 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 141437) = 2125764 * k + 212156 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 212156) = 1062882 * k + 106078 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 106078) = 531441 * k + 53039 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (1635 + 16384 * k)) - 1 = 84934656 * k + 8476577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 8476577) = 127401984 * k + 12714866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 12714866) = 63700992 * k + 6357433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 6357433) = 95551488 * k + 9536150 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 9536150) = 47775744 * k + 4768075 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 4768075) = 71663616 * k + 7152113 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 7152113) = 107495424 * k + 10728170 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 10728170) = 53747712 * k + 5364085 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 5364085) = 80621568 * k + 8046128 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 8046128) = 40310784 * k + 4023064 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 4023064) = 20155392 * k + 2011532 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 2011532) = 10077696 * k + 1005766 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1005766) = 5038848 * k + 502883 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 502883) = 7558272 * k + 754325 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 754325) = 11337408 * k + 1131488 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 1131488) = 5668704 * k + 565744 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 565744) = 2834352 * k + 282872 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 282872) = 1417176 * k + 141436 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 141436) = 708588 * k + 70718 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 70718) = 354294 * k + 35359 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 35359) = 531441 * k + 53039 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2061 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (2061 + 16384 * k)) = 177147 * k + 22286 ∧
    shortcutStep^[20] (9 * (82 + 576 * (2061 + 16384 * k)) - 1) = 177147 * k + 22286 := by
  constructor
  · have arg_eq : 82 + 576 * (2061 + 16384 * k) = 9437184 * k + 1187218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 1187218) = 4718592 * k + 593609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 593609) = 7077888 * k + 890414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 890414) = 3538944 * k + 445207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 445207) = 5308416 * k + 667811 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 667811) = 7962624 * k + 1001717 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1001717) = 11943936 * k + 1502576 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 1502576) = 5971968 * k + 751288 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 751288) = 2985984 * k + 375644 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 375644) = 1492992 * k + 187822 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 187822) = 746496 * k + 93911 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (746496 * k + 93911) = 1119744 * k + 140867 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 140867) = 1679616 * k + 211301 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 211301) = 2519424 * k + 316952 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 316952) = 1259712 * k + 158476 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 158476) = 629856 * k + 79238 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 79238) = 314928 * k + 39619 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (314928 * k + 39619) = 472392 * k + 59429 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 59429) = 708588 * k + 89144 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 89144) = 354294 * k + 44572 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 44572) = 177147 * k + 22286 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (2061 + 16384 * k)) - 1 = 84934656 * k + 10684961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 10684961) = 127401984 * k + 16027442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 16027442) = 63700992 * k + 8013721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 8013721) = 95551488 * k + 12020582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 12020582) = 47775744 * k + 6010291 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 6010291) = 71663616 * k + 9015437 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 9015437) = 107495424 * k + 13523156 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 13523156) = 53747712 * k + 6761578 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 6761578) = 26873856 * k + 3380789 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 3380789) = 40310784 * k + 5071184 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 5071184) = 20155392 * k + 2535592 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 2535592) = 10077696 * k + 1267796 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1267796) = 5038848 * k + 633898 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 633898) = 2519424 * k + 316949 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 316949) = 3779136 * k + 475424 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 475424) = 1889568 * k + 237712 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 237712) = 944784 * k + 118856 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 118856) = 472392 * k + 59428 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 59428) = 236196 * k + 29714 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (236196 * k + 29714) = 118098 * k + 14857 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (118098 * k + 14857) = 177147 * k + 22286 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2203 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (2203 + 16384 * k)) = 1594323 * k + 214388 ∧
    shortcutStep^[20] (9 * (82 + 576 * (2203 + 16384 * k)) - 1) = 1594323 * k + 214388 := by
  constructor
  · have arg_eq : 82 + 576 * (2203 + 16384 * k) = 9437184 * k + 1269010 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 1269010) = 4718592 * k + 634505 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 634505) = 7077888 * k + 951758 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 951758) = 3538944 * k + 475879 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 475879) = 5308416 * k + 713819 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 713819) = 7962624 * k + 1070729 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1070729) = 11943936 * k + 1606094 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 1606094) = 5971968 * k + 803047 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 803047) = 8957952 * k + 1204571 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 1204571) = 13436928 * k + 1806857 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 1806857) = 20155392 * k + 2710286 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 2710286) = 10077696 * k + 1355143 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1355143) = 15116544 * k + 2032715 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 2032715) = 22674816 * k + 3049073 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 3049073) = 34012224 * k + 4573610 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 4573610) = 17006112 * k + 2286805 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 2286805) = 25509168 * k + 3430208 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 3430208) = 12754584 * k + 1715104 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 1715104) = 6377292 * k + 857552 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 857552) = 3188646 * k + 428776 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 428776) = 1594323 * k + 214388 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (2203 + 16384 * k)) - 1 = 84934656 * k + 11421089 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 11421089) = 127401984 * k + 17131634 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 17131634) = 63700992 * k + 8565817 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 8565817) = 95551488 * k + 12848726 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 12848726) = 47775744 * k + 6424363 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 6424363) = 71663616 * k + 9636545 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 9636545) = 107495424 * k + 14454818 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 14454818) = 53747712 * k + 7227409 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 7227409) = 80621568 * k + 10841114 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 10841114) = 40310784 * k + 5420557 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 5420557) = 60466176 * k + 8130836 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 8130836) = 30233088 * k + 4065418 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 4065418) = 15116544 * k + 2032709 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 2032709) = 22674816 * k + 3049064 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 3049064) = 11337408 * k + 1524532 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 1524532) = 5668704 * k + 762266 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 762266) = 2834352 * k + 381133 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 381133) = 4251528 * k + 571700 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 571700) = 2125764 * k + 285850 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 285850) = 1062882 * k + 142925 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 142925) = 1594323 * k + 214388 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_2654 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (2654 + 16384 * k)) = 1594323 * k + 258275 ∧
    shortcutStep^[20] (9 * (82 + 576 * (2654 + 16384 * k)) - 1) = 1594323 * k + 258275 := by
  constructor
  · have arg_eq : 82 + 576 * (2654 + 16384 * k) = 9437184 * k + 1528786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 1528786) = 4718592 * k + 764393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 764393) = 7077888 * k + 1146590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1146590) = 3538944 * k + 573295 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 573295) = 5308416 * k + 859943 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 859943) = 7962624 * k + 1289915 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1289915) = 11943936 * k + 1934873 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 1934873) = 17915904 * k + 2902310 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 2902310) = 8957952 * k + 1451155 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 1451155) = 13436928 * k + 2176733 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 2176733) = 20155392 * k + 3265100 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 3265100) = 10077696 * k + 1632550 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 1632550) = 5038848 * k + 816275 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 816275) = 7558272 * k + 1224413 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1224413) = 11337408 * k + 1836620 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 1836620) = 5668704 * k + 918310 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 918310) = 2834352 * k + 459155 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 459155) = 4251528 * k + 688733 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 688733) = 6377292 * k + 1033100 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 1033100) = 3188646 * k + 516550 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 516550) = 1594323 * k + 258275 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (2654 + 16384 * k)) - 1 = 84934656 * k + 13759073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 13759073) = 127401984 * k + 20638610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 20638610) = 63700992 * k + 10319305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 10319305) = 95551488 * k + 15478958 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 15478958) = 47775744 * k + 7739479 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 7739479) = 71663616 * k + 11609219 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 11609219) = 107495424 * k + 17413829 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 17413829) = 161243136 * k + 26120744 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 26120744) = 80621568 * k + 13060372 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 13060372) = 40310784 * k + 6530186 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 6530186) = 20155392 * k + 3265093 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 3265093) = 30233088 * k + 4897640 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 4897640) = 15116544 * k + 2448820 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 2448820) = 7558272 * k + 1224410 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1224410) = 3779136 * k + 612205 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 612205) = 5668704 * k + 918308 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 918308) = 2834352 * k + 459154 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 459154) = 1417176 * k + 229577 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 229577) = 2125764 * k + 344366 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 344366) = 1062882 * k + 172183 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 172183) = 1594323 * k + 258275 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_3772 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (3772 + 16384 * k)) = 1594323 * k + 367067 ∧
    shortcutStep^[20] (9 * (82 + 576 * (3772 + 16384 * k)) - 1) = 1594323 * k + 367067 := by
  constructor
  · have arg_eq : 82 + 576 * (3772 + 16384 * k) = 9437184 * k + 2172754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2172754) = 4718592 * k + 1086377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1086377) = 7077888 * k + 1629566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1629566) = 3538944 * k + 814783 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 814783) = 5308416 * k + 1222175 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1222175) = 7962624 * k + 1833263 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1833263) = 11943936 * k + 2749895 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 2749895) = 17915904 * k + 4124843 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4124843) = 26873856 * k + 6187265 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 6187265) = 40310784 * k + 9280898 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 9280898) = 20155392 * k + 4640449 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 4640449) = 30233088 * k + 6960674 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 6960674) = 15116544 * k + 3480337 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3480337) = 22674816 * k + 5220506 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 5220506) = 11337408 * k + 2610253 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 2610253) = 17006112 * k + 3915380 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 3915380) = 8503056 * k + 1957690 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 1957690) = 4251528 * k + 978845 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 978845) = 6377292 * k + 1468268 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 1468268) = 3188646 * k + 734134 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 734134) = 1594323 * k + 367067 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (3772 + 16384 * k)) - 1 = 84934656 * k + 19554785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 19554785) = 127401984 * k + 29332178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 29332178) = 63700992 * k + 14666089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 14666089) = 95551488 * k + 21999134 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 21999134) = 47775744 * k + 10999567 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 10999567) = 71663616 * k + 16499351 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 16499351) = 107495424 * k + 24749027 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 24749027) = 161243136 * k + 37123541 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 37123541) = 241864704 * k + 55685312 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 55685312) = 120932352 * k + 27842656 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 27842656) = 60466176 * k + 13921328 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 13921328) = 30233088 * k + 6960664 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 6960664) = 15116544 * k + 3480332 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3480332) = 7558272 * k + 1740166 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1740166) = 3779136 * k + 870083 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 870083) = 5668704 * k + 1305125 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1305125) = 8503056 * k + 1957688 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 1957688) = 4251528 * k + 978844 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 978844) = 2125764 * k + 489422 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 489422) = 1062882 * k + 244711 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 244711) = 1594323 * k + 367067 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_3836 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (3836 + 16384 * k)) = 1594323 * k + 373295 ∧
    shortcutStep^[20] (9 * (82 + 576 * (3836 + 16384 * k)) - 1) = 1594323 * k + 373295 := by
  constructor
  · have arg_eq : 82 + 576 * (3836 + 16384 * k) = 9437184 * k + 2209618 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2209618) = 4718592 * k + 1104809 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1104809) = 7077888 * k + 1657214 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1657214) = 3538944 * k + 828607 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 828607) = 5308416 * k + 1242911 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1242911) = 7962624 * k + 1864367 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1864367) = 11943936 * k + 2796551 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 2796551) = 17915904 * k + 4194827 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4194827) = 26873856 * k + 6292241 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 6292241) = 40310784 * k + 9438362 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 9438362) = 20155392 * k + 4719181 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 4719181) = 30233088 * k + 7078772 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 7078772) = 15116544 * k + 3539386 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3539386) = 7558272 * k + 1769693 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1769693) = 11337408 * k + 2654540 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 2654540) = 5668704 * k + 1327270 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1327270) = 2834352 * k + 663635 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 663635) = 4251528 * k + 995453 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 995453) = 6377292 * k + 1493180 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 1493180) = 3188646 * k + 746590 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 746590) = 1594323 * k + 373295 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (3836 + 16384 * k)) - 1 = 84934656 * k + 19886561 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 19886561) = 127401984 * k + 29829842 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 29829842) = 63700992 * k + 14914921 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 14914921) = 95551488 * k + 22372382 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 22372382) = 47775744 * k + 11186191 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 11186191) = 71663616 * k + 16779287 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 16779287) = 107495424 * k + 25168931 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 25168931) = 161243136 * k + 37753397 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 37753397) = 241864704 * k + 56630096 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 56630096) = 120932352 * k + 28315048 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 28315048) = 60466176 * k + 14157524 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 14157524) = 30233088 * k + 7078762 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 7078762) = 15116544 * k + 3539381 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3539381) = 22674816 * k + 5309072 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 5309072) = 11337408 * k + 2654536 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 2654536) = 5668704 * k + 1327268 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1327268) = 2834352 * k + 663634 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 663634) = 1417176 * k + 331817 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 331817) = 2125764 * k + 497726 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 497726) = 1062882 * k + 248863 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 248863) = 1594323 * k + 373295 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_3850 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (3850 + 16384 * k)) = 531441 * k + 124886 ∧
    shortcutStep^[20] (9 * (82 + 576 * (3850 + 16384 * k)) - 1) = 531441 * k + 124886 := by
  constructor
  · have arg_eq : 82 + 576 * (3850 + 16384 * k) = 9437184 * k + 2217682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2217682) = 4718592 * k + 1108841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1108841) = 7077888 * k + 1663262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1663262) = 3538944 * k + 831631 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 831631) = 5308416 * k + 1247447 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1247447) = 7962624 * k + 1871171 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 1871171) = 11943936 * k + 2806757 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 2806757) = 17915904 * k + 4210136 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4210136) = 8957952 * k + 2105068 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 2105068) = 4478976 * k + 1052534 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1052534) = 2239488 * k + 526267 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 526267) = 3359232 * k + 789401 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 789401) = 5038848 * k + 1184102 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1184102) = 2519424 * k + 592051 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 592051) = 3779136 * k + 888077 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 888077) = 5668704 * k + 1332116 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1332116) = 2834352 * k + 666058 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 666058) = 1417176 * k + 333029 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 333029) = 2125764 * k + 499544 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 499544) = 1062882 * k + 249772 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 249772) = 531441 * k + 124886 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (3850 + 16384 * k)) - 1 = 84934656 * k + 19959137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 19959137) = 127401984 * k + 29938706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 29938706) = 63700992 * k + 14969353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 14969353) = 95551488 * k + 22454030 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 22454030) = 47775744 * k + 11227015 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 11227015) = 71663616 * k + 16840523 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 16840523) = 107495424 * k + 25260785 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 25260785) = 161243136 * k + 37891178 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 37891178) = 80621568 * k + 18945589 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 18945589) = 120932352 * k + 28418384 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 28418384) = 60466176 * k + 14209192 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 14209192) = 30233088 * k + 7104596 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 7104596) = 15116544 * k + 3552298 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3552298) = 7558272 * k + 1776149 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1776149) = 11337408 * k + 2664224 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 2664224) = 5668704 * k + 1332112 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1332112) = 2834352 * k + 666056 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 666056) = 1417176 * k + 333028 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 333028) = 708588 * k + 166514 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 166514) = 354294 * k + 83257 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 83257) = 531441 * k + 124886 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_4234 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (4234 + 16384 * k)) = 531441 * k + 137342 ∧
    shortcutStep^[20] (9 * (82 + 576 * (4234 + 16384 * k)) - 1) = 531441 * k + 137342 := by
  constructor
  · have arg_eq : 82 + 576 * (4234 + 16384 * k) = 9437184 * k + 2438866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2438866) = 4718592 * k + 1219433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1219433) = 7077888 * k + 1829150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1829150) = 3538944 * k + 914575 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 914575) = 5308416 * k + 1371863 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1371863) = 7962624 * k + 2057795 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2057795) = 11943936 * k + 3086693 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3086693) = 17915904 * k + 4630040 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 4630040) = 8957952 * k + 2315020 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 2315020) = 4478976 * k + 1157510 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1157510) = 2239488 * k + 578755 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 578755) = 3359232 * k + 868133 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 868133) = 5038848 * k + 1302200 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1302200) = 2519424 * k + 651100 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 651100) = 1259712 * k + 325550 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 325550) = 629856 * k + 162775 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 162775) = 944784 * k + 244163 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 244163) = 1417176 * k + 366245 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 366245) = 2125764 * k + 549368 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 549368) = 1062882 * k + 274684 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 274684) = 531441 * k + 137342 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (4234 + 16384 * k)) - 1 = 84934656 * k + 21949793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 21949793) = 127401984 * k + 32924690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 32924690) = 63700992 * k + 16462345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 16462345) = 95551488 * k + 24693518 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 24693518) = 47775744 * k + 12346759 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 12346759) = 71663616 * k + 18520139 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 18520139) = 107495424 * k + 27780209 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 27780209) = 161243136 * k + 41670314 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 41670314) = 80621568 * k + 20835157 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 20835157) = 120932352 * k + 31252736 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 31252736) = 60466176 * k + 15626368 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 15626368) = 30233088 * k + 7813184 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 7813184) = 15116544 * k + 3906592 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 3906592) = 7558272 * k + 1953296 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1953296) = 3779136 * k + 976648 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 976648) = 1889568 * k + 488324 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 488324) = 944784 * k + 244162 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 244162) = 472392 * k + 122081 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 122081) = 708588 * k + 183122 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 183122) = 354294 * k + 91561 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 91561) = 531441 * k + 137342 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_4321 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (4321 + 16384 * k)) = 1594323 * k + 420491 ∧
    shortcutStep^[20] (9 * (82 + 576 * (4321 + 16384 * k)) - 1) = 1594323 * k + 420491 := by
  constructor
  · have arg_eq : 82 + 576 * (4321 + 16384 * k) = 9437184 * k + 2488978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2488978) = 4718592 * k + 1244489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1244489) = 7077888 * k + 1866734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1866734) = 3538944 * k + 933367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 933367) = 5308416 * k + 1400051 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1400051) = 7962624 * k + 2100077 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2100077) = 11943936 * k + 3150116 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3150116) = 5971968 * k + 1575058 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 1575058) = 2985984 * k + 787529 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 787529) = 4478976 * k + 1181294 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1181294) = 2239488 * k + 590647 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2239488 * k + 590647) = 3359232 * k + 885971 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 885971) = 5038848 * k + 1328957 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1328957) = 7558272 * k + 1993436 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 1993436) = 3779136 * k + 996718 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 996718) = 1889568 * k + 498359 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 498359) = 2834352 * k + 747539 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 747539) = 4251528 * k + 1121309 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 1121309) = 6377292 * k + 1681964 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 1681964) = 3188646 * k + 840982 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 840982) = 1594323 * k + 420491 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (4321 + 16384 * k)) - 1 = 84934656 * k + 22400801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 22400801) = 127401984 * k + 33601202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 33601202) = 63700992 * k + 16800601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 16800601) = 95551488 * k + 25200902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 25200902) = 47775744 * k + 12600451 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 12600451) = 71663616 * k + 18900677 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 18900677) = 107495424 * k + 28351016 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 28351016) = 53747712 * k + 14175508 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 14175508) = 26873856 * k + 7087754 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 7087754) = 13436928 * k + 3543877 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3543877) = 20155392 * k + 5315816 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 5315816) = 10077696 * k + 2657908 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 2657908) = 5038848 * k + 1328954 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1328954) = 2519424 * k + 664477 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 664477) = 3779136 * k + 996716 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 996716) = 1889568 * k + 498358 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 498358) = 944784 * k + 249179 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 249179) = 1417176 * k + 373769 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 373769) = 2125764 * k + 560654 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 560654) = 1062882 * k + 280327 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 280327) = 1594323 * k + 420491 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_4585 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (4585 + 16384 * k)) = 531441 * k + 148727 ∧
    shortcutStep^[20] (9 * (82 + 576 * (4585 + 16384 * k)) - 1) = 531441 * k + 148727 := by
  constructor
  · have arg_eq : 82 + 576 * (4585 + 16384 * k) = 9437184 * k + 2641042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2641042) = 4718592 * k + 1320521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1320521) = 7077888 * k + 1980782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 1980782) = 3538944 * k + 990391 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 990391) = 5308416 * k + 1485587 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1485587) = 7962624 * k + 2228381 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2228381) = 11943936 * k + 3342572 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3342572) = 5971968 * k + 1671286 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 1671286) = 2985984 * k + 835643 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 835643) = 4478976 * k + 1253465 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 1253465) = 6718464 * k + 1880198 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1880198) = 3359232 * k + 940099 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 940099) = 5038848 * k + 1410149 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 1410149) = 7558272 * k + 2115224 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2115224) = 3779136 * k + 1057612 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1057612) = 1889568 * k + 528806 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 528806) = 944784 * k + 264403 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 264403) = 1417176 * k + 396605 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 396605) = 2125764 * k + 594908 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 594908) = 1062882 * k + 297454 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 297454) = 531441 * k + 148727 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (4585 + 16384 * k)) - 1 = 84934656 * k + 23769377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 23769377) = 127401984 * k + 35654066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 35654066) = 63700992 * k + 17827033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 17827033) = 95551488 * k + 26740550 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 26740550) = 47775744 * k + 13370275 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 13370275) = 71663616 * k + 20055413 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 20055413) = 107495424 * k + 30083120 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 30083120) = 53747712 * k + 15041560 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 15041560) = 26873856 * k + 7520780 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 7520780) = 13436928 * k + 3760390 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 3760390) = 6718464 * k + 1880195 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 1880195) = 10077696 * k + 2820293 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 2820293) = 15116544 * k + 4230440 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 4230440) = 7558272 * k + 2115220 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2115220) = 3779136 * k + 1057610 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1057610) = 1889568 * k + 528805 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 528805) = 2834352 * k + 793208 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 793208) = 1417176 * k + 396604 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 396604) = 708588 * k + 198302 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 198302) = 354294 * k + 99151 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 99151) = 531441 * k + 148727 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_4883 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (4883 + 16384 * k)) = 531441 * k + 158393 ∧
    shortcutStep^[20] (9 * (82 + 576 * (4883 + 16384 * k)) - 1) = 531441 * k + 158393 := by
  constructor
  · have arg_eq : 82 + 576 * (4883 + 16384 * k) = 9437184 * k + 2812690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 2812690) = 4718592 * k + 1406345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 1406345) = 7077888 * k + 2109518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 2109518) = 3538944 * k + 1054759 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1054759) = 5308416 * k + 1582139 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 1582139) = 7962624 * k + 2373209 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 2373209) = 11943936 * k + 3559814 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 3559814) = 5971968 * k + 1779907 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 1779907) = 8957952 * k + 2669861 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 2669861) = 13436928 * k + 4004792 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 4004792) = 6718464 * k + 2002396 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 2002396) = 3359232 * k + 1001198 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1001198) = 1679616 * k + 500599 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 500599) = 2519424 * k + 750899 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 750899) = 3779136 * k + 1126349 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1126349) = 5668704 * k + 1689524 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1689524) = 2834352 * k + 844762 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 844762) = 1417176 * k + 422381 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 422381) = 2125764 * k + 633572 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 633572) = 1062882 * k + 316786 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 316786) = 531441 * k + 158393 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (4883 + 16384 * k)) - 1 = 84934656 * k + 25314209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 25314209) = 127401984 * k + 37971314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 37971314) = 63700992 * k + 18985657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 18985657) = 95551488 * k + 28478486 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 28478486) = 47775744 * k + 14239243 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 14239243) = 71663616 * k + 21358865 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 21358865) = 107495424 * k + 32038298 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 32038298) = 53747712 * k + 16019149 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 16019149) = 80621568 * k + 24028724 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 24028724) = 40310784 * k + 12014362 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 12014362) = 20155392 * k + 6007181 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 6007181) = 30233088 * k + 9010772 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 9010772) = 15116544 * k + 4505386 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 4505386) = 7558272 * k + 2252693 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 2252693) = 11337408 * k + 3379040 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 3379040) = 5668704 * k + 1689520 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 1689520) = 2834352 * k + 844760 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 844760) = 1417176 * k + 422380 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 422380) = 708588 * k + 211190 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 211190) = 354294 * k + 105595 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 105595) = 531441 * k + 158393 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end CollatzConjecture.QBDirectMeeting20A
