import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, N: new classes mod 65536

lean-e, 2026-12-16. Shard N of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22N

open CollatzConjecture.QBDirectMeeting

theorem meet22_50851 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (50851 + 65536 * k)) = 1594323 * k + 1237079 ∧
    shortcutStep^[22] (9 * (82 + 576 * (50851 + 65536 * k)) - 1) = 1594323 * k + 1237079 := by
  constructor
  · have arg_eq : 82 + 576 * (50851 + 65536 * k) = 37748736 * k + 29290258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29290258) = 18874368 * k + 14645129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14645129) = 28311552 * k + 21967694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21967694) = 14155776 * k + 10983847 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10983847) = 21233664 * k + 16475771 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16475771) = 31850496 * k + 24713657 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24713657) = 47775744 * k + 37070486 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 37070486) = 23887872 * k + 18535243 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18535243) = 35831808 * k + 27802865 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 27802865) = 53747712 * k + 41704298 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 41704298) = 26873856 * k + 20852149 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20852149) = 40310784 * k + 31278224 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31278224) = 20155392 * k + 15639112 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15639112) = 10077696 * k + 7819556 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7819556) = 5038848 * k + 3909778 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3909778) = 2519424 * k + 1954889 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1954889) = 3779136 * k + 2932334 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2932334) = 1889568 * k + 1466167 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1466167) = 2834352 * k + 2199251 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2199251) = 4251528 * k + 3298877 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3298877) = 6377292 * k + 4948316 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4948316) = 3188646 * k + 2474158 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2474158) = 1594323 * k + 1237079 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (50851 + 65536 * k)) - 1 = 339738624 * k + 263612321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 263612321) = 509607936 * k + 395418482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 395418482) = 254803968 * k + 197709241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 197709241) = 382205952 * k + 296563862 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 296563862) = 191102976 * k + 148281931 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 148281931) = 286654464 * k + 222422897 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 222422897) = 429981696 * k + 333634346 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 333634346) = 214990848 * k + 166817173 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 166817173) = 322486272 * k + 250225760 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 250225760) = 161243136 * k + 125112880 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 125112880) = 80621568 * k + 62556440 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 62556440) = 40310784 * k + 31278220 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31278220) = 20155392 * k + 15639110 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15639110) = 10077696 * k + 7819555 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7819555) = 15116544 * k + 11729333 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11729333) = 22674816 * k + 17594000 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17594000) = 11337408 * k + 8797000 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8797000) = 5668704 * k + 4398500 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4398500) = 2834352 * k + 2199250 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2199250) = 1417176 * k + 1099625 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1099625) = 2125764 * k + 1649438 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1649438) = 1062882 * k + 824719 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 824719) = 1594323 * k + 1237079 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_50982 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (50982 + 65536 * k)) = 14348907 * k + 11162387 ∧
    shortcutStep^[22] (9 * (82 + 576 * (50982 + 65536 * k)) - 1) = 14348907 * k + 11162387 := by
  constructor
  · have arg_eq : 82 + 576 * (50982 + 65536 * k) = 37748736 * k + 29365714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29365714) = 18874368 * k + 14682857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14682857) = 28311552 * k + 22024286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22024286) = 14155776 * k + 11012143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11012143) = 21233664 * k + 16518215 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16518215) = 31850496 * k + 24777323 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24777323) = 47775744 * k + 37165985 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 37165985) = 71663616 * k + 55748978 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 55748978) = 35831808 * k + 27874489 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 27874489) = 53747712 * k + 41811734 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 41811734) = 26873856 * k + 20905867 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20905867) = 40310784 * k + 31358801 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31358801) = 60466176 * k + 47038202 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 47038202) = 30233088 * k + 23519101 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23519101) = 45349632 * k + 35278652 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 35278652) = 22674816 * k + 17639326 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17639326) = 11337408 * k + 8819663 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8819663) = 17006112 * k + 13229495 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13229495) = 25509168 * k + 19844243 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 19844243) = 38263752 * k + 29766365 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 29766365) = 57395628 * k + 44649548 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 44649548) = 28697814 * k + 22324774 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 22324774) = 14348907 * k + 11162387 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (50982 + 65536 * k)) - 1 = 339738624 * k + 264291425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 264291425) = 509607936 * k + 396437138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 396437138) = 254803968 * k + 198218569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 198218569) = 382205952 * k + 297327854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 297327854) = 191102976 * k + 148663927 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 148663927) = 286654464 * k + 222995891 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 222995891) = 429981696 * k + 334493837 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 334493837) = 644972544 * k + 501740756 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 501740756) = 322486272 * k + 250870378 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 250870378) = 161243136 * k + 125435189 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 125435189) = 241864704 * k + 188152784 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 188152784) = 120932352 * k + 94076392 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 94076392) = 60466176 * k + 47038196 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 47038196) = 30233088 * k + 23519098 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23519098) = 15116544 * k + 11759549 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11759549) = 22674816 * k + 17639324 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17639324) = 11337408 * k + 8819662 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8819662) = 5668704 * k + 4409831 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4409831) = 8503056 * k + 6614747 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6614747) = 12754584 * k + 9922121 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9922121) = 19131876 * k + 14883182 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14883182) = 9565938 * k + 7441591 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7441591) = 14348907 * k + 11162387 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_51295 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (51295 + 65536 * k)) = 4782969 * k + 3743639 ∧
    shortcutStep^[22] (9 * (82 + 576 * (51295 + 65536 * k)) - 1) = 4782969 * k + 3743639 := by
  constructor
  · have arg_eq : 82 + 576 * (51295 + 65536 * k) = 37748736 * k + 29546002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29546002) = 18874368 * k + 14773001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14773001) = 28311552 * k + 22159502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22159502) = 14155776 * k + 11079751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11079751) = 21233664 * k + 16619627 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16619627) = 31850496 * k + 24929441 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24929441) = 47775744 * k + 37394162 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 37394162) = 23887872 * k + 18697081 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18697081) = 35831808 * k + 28045622 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 28045622) = 17915904 * k + 14022811 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14022811) = 26873856 * k + 21034217 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 21034217) = 40310784 * k + 31551326 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31551326) = 20155392 * k + 15775663 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15775663) = 30233088 * k + 23663495 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23663495) = 45349632 * k + 35495243 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 35495243) = 68024448 * k + 53242865 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 53242865) = 102036672 * k + 79864298 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 79864298) = 51018336 * k + 39932149 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 39932149) = 76527504 * k + 59898224 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 59898224) = 38263752 * k + 29949112 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 29949112) = 19131876 * k + 14974556 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14974556) = 9565938 * k + 7487278 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7487278) = 4782969 * k + 3743639 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (51295 + 65536 * k)) - 1 = 339738624 * k + 265914017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 265914017) = 509607936 * k + 398871026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 398871026) = 254803968 * k + 199435513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 199435513) = 382205952 * k + 299153270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 299153270) = 191102976 * k + 149576635 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 149576635) = 286654464 * k + 224364953 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 224364953) = 429981696 * k + 336547430 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 336547430) = 214990848 * k + 168273715 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 168273715) = 322486272 * k + 252410573 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 252410573) = 483729408 * k + 378615860 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 378615860) = 241864704 * k + 189307930 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 189307930) = 120932352 * k + 94653965 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 94653965) = 181398528 * k + 141980948 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 141980948) = 90699264 * k + 70990474 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 70990474) = 45349632 * k + 35495237 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 35495237) = 68024448 * k + 53242856 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 53242856) = 34012224 * k + 26621428 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 26621428) = 17006112 * k + 13310714 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13310714) = 8503056 * k + 6655357 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6655357) = 12754584 * k + 9983036 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9983036) = 6377292 * k + 4991518 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4991518) = 3188646 * k + 2495759 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2495759) = 4782969 * k + 3743639 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_51521 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (51521 + 65536 * k)) = 1594323 * k + 1253378 ∧
    shortcutStep^[22] (9 * (82 + 576 * (51521 + 65536 * k)) - 1) = 1594323 * k + 1253378 := by
  constructor
  · have arg_eq : 82 + 576 * (51521 + 65536 * k) = 37748736 * k + 29676178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29676178) = 18874368 * k + 14838089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14838089) = 28311552 * k + 22257134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22257134) = 14155776 * k + 11128567 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11128567) = 21233664 * k + 16692851 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16692851) = 31850496 * k + 25039277 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25039277) = 47775744 * k + 37558916 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 37558916) = 23887872 * k + 18779458 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18779458) = 11943936 * k + 9389729 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9389729) = 17915904 * k + 14084594 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14084594) = 8957952 * k + 7042297 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7042297) = 13436928 * k + 10563446 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10563446) = 6718464 * k + 5281723 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5281723) = 10077696 * k + 7922585 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7922585) = 15116544 * k + 11883878 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11883878) = 7558272 * k + 5941939 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5941939) = 11337408 * k + 8912909 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8912909) = 17006112 * k + 13369364 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13369364) = 8503056 * k + 6684682 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6684682) = 4251528 * k + 3342341 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3342341) = 6377292 * k + 5013512 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5013512) = 3188646 * k + 2506756 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2506756) = 1594323 * k + 1253378 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (51521 + 65536 * k)) - 1 = 339738624 * k + 267085601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 267085601) = 509607936 * k + 400628402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 400628402) = 254803968 * k + 200314201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 200314201) = 382205952 * k + 300471302 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 300471302) = 191102976 * k + 150235651 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 150235651) = 286654464 * k + 225353477 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 225353477) = 429981696 * k + 338030216 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 338030216) = 214990848 * k + 169015108 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 169015108) = 107495424 * k + 84507554 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 84507554) = 53747712 * k + 42253777 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 42253777) = 80621568 * k + 63380666 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 63380666) = 40310784 * k + 31690333 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31690333) = 60466176 * k + 47535500 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 47535500) = 30233088 * k + 23767750 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23767750) = 15116544 * k + 11883875 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11883875) = 22674816 * k + 17825813 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17825813) = 34012224 * k + 26738720 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 26738720) = 17006112 * k + 13369360 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13369360) = 8503056 * k + 6684680 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6684680) = 4251528 * k + 3342340 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3342340) = 2125764 * k + 1671170 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1671170) = 1062882 * k + 835585 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 835585) = 1594323 * k + 1253378 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52033 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52033 + 65536 * k)) = 1594323 * k + 1265834 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52033 + 65536 * k)) - 1) = 1594323 * k + 1265834 := by
  constructor
  · have arg_eq : 82 + 576 * (52033 + 65536 * k) = 37748736 * k + 29971090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29971090) = 18874368 * k + 14985545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14985545) = 28311552 * k + 22478318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22478318) = 14155776 * k + 11239159 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11239159) = 21233664 * k + 16858739 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16858739) = 31850496 * k + 25288109 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25288109) = 47775744 * k + 37932164 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 37932164) = 23887872 * k + 18966082 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18966082) = 11943936 * k + 9483041 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9483041) = 17915904 * k + 14224562 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14224562) = 8957952 * k + 7112281 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7112281) = 13436928 * k + 10668422 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10668422) = 6718464 * k + 5334211 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5334211) = 10077696 * k + 8001317 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8001317) = 15116544 * k + 12001976 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12001976) = 7558272 * k + 6000988 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6000988) = 3779136 * k + 3000494 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3000494) = 1889568 * k + 1500247 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1500247) = 2834352 * k + 2250371 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2250371) = 4251528 * k + 3375557 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3375557) = 6377292 * k + 5063336 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5063336) = 3188646 * k + 2531668 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2531668) = 1594323 * k + 1265834 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52033 + 65536 * k)) - 1 = 339738624 * k + 269739809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 269739809) = 509607936 * k + 404609714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 404609714) = 254803968 * k + 202304857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 202304857) = 382205952 * k + 303457286 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 303457286) = 191102976 * k + 151728643 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 151728643) = 286654464 * k + 227592965 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 227592965) = 429981696 * k + 341389448 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 341389448) = 214990848 * k + 170694724 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 170694724) = 107495424 * k + 85347362 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 85347362) = 53747712 * k + 42673681 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 42673681) = 80621568 * k + 64010522 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 64010522) = 40310784 * k + 32005261 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 32005261) = 60466176 * k + 48007892 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 48007892) = 30233088 * k + 24003946 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24003946) = 15116544 * k + 12001973 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12001973) = 22674816 * k + 18002960 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 18002960) = 11337408 * k + 9001480 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9001480) = 5668704 * k + 4500740 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4500740) = 2834352 * k + 2250370 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2250370) = 1417176 * k + 1125185 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1125185) = 2125764 * k + 1687778 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1687778) = 1062882 * k + 843889 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 843889) = 1594323 * k + 1265834 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52132 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52132 + 65536 * k)) = 4782969 * k + 3804725 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52132 + 65536 * k)) - 1) = 4782969 * k + 3804725 := by
  constructor
  · have arg_eq : 82 + 576 * (52132 + 65536 * k) = 37748736 * k + 30028114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30028114) = 18874368 * k + 15014057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15014057) = 28311552 * k + 22521086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22521086) = 14155776 * k + 11260543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11260543) = 21233664 * k + 16890815 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16890815) = 31850496 * k + 25336223 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25336223) = 47775744 * k + 38004335 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38004335) = 71663616 * k + 57006503 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 57006503) = 107495424 * k + 85509755 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 85509755) = 161243136 * k + 128264633 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 128264633) = 241864704 * k + 192396950 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 192396950) = 120932352 * k + 96198475 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 96198475) = 181398528 * k + 144297713 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 144297713) = 272097792 * k + 216446570 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 216446570) = 136048896 * k + 108223285 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 108223285) = 204073344 * k + 162334928 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 162334928) = 102036672 * k + 81167464 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 81167464) = 51018336 * k + 40583732 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 40583732) = 25509168 * k + 20291866 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20291866) = 12754584 * k + 10145933 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10145933) = 19131876 * k + 15218900 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15218900) = 9565938 * k + 7609450 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7609450) = 4782969 * k + 3804725 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52132 + 65536 * k)) - 1 = 339738624 * k + 270253025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 270253025) = 509607936 * k + 405379538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 405379538) = 254803968 * k + 202689769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 202689769) = 382205952 * k + 304034654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 304034654) = 191102976 * k + 152017327 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 152017327) = 286654464 * k + 228025991 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 228025991) = 429981696 * k + 342038987 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 342038987) = 644972544 * k + 513058481 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 513058481) = 967458816 * k + 769587722 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 769587722) = 483729408 * k + 384793861 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 384793861) = 725594112 * k + 577190792 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 577190792) = 362797056 * k + 288595396 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 288595396) = 181398528 * k + 144297698 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 144297698) = 90699264 * k + 72148849 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 72148849) = 136048896 * k + 108223274 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 108223274) = 68024448 * k + 54111637 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 54111637) = 102036672 * k + 81167456 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 81167456) = 51018336 * k + 40583728 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 40583728) = 25509168 * k + 20291864 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20291864) = 12754584 * k + 10145932 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10145932) = 6377292 * k + 5072966 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5072966) = 3188646 * k + 2536483 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2536483) = 4782969 * k + 3804725 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52315 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52315 + 65536 * k)) = 4782969 * k + 3818081 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52315 + 65536 * k)) - 1) = 4782969 * k + 3818081 := by
  constructor
  · have arg_eq : 82 + 576 * (52315 + 65536 * k) = 37748736 * k + 30133522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30133522) = 18874368 * k + 15066761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15066761) = 28311552 * k + 22600142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22600142) = 14155776 * k + 11300071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11300071) = 21233664 * k + 16950107 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16950107) = 31850496 * k + 25425161 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25425161) = 47775744 * k + 38137742 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38137742) = 23887872 * k + 19068871 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 19068871) = 35831808 * k + 28603307 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 28603307) = 53747712 * k + 42904961 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 42904961) = 80621568 * k + 64357442 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 64357442) = 40310784 * k + 32178721 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 32178721) = 60466176 * k + 48268082 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 48268082) = 30233088 * k + 24134041 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24134041) = 45349632 * k + 36201062 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 36201062) = 22674816 * k + 18100531 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 18100531) = 34012224 * k + 27150797 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 27150797) = 51018336 * k + 40726196 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 40726196) = 25509168 * k + 20363098 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20363098) = 12754584 * k + 10181549 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10181549) = 19131876 * k + 15272324 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15272324) = 9565938 * k + 7636162 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7636162) = 4782969 * k + 3818081 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52315 + 65536 * k)) - 1 = 339738624 * k + 271201697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 271201697) = 509607936 * k + 406802546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 406802546) = 254803968 * k + 203401273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 203401273) = 382205952 * k + 305101910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 305101910) = 191102976 * k + 152550955 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 152550955) = 286654464 * k + 228826433 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 228826433) = 429981696 * k + 343239650 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 343239650) = 214990848 * k + 171619825 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 171619825) = 322486272 * k + 257429738 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 257429738) = 161243136 * k + 128714869 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 128714869) = 241864704 * k + 193072304 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 193072304) = 120932352 * k + 96536152 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 96536152) = 60466176 * k + 48268076 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 48268076) = 30233088 * k + 24134038 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24134038) = 15116544 * k + 12067019 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12067019) = 22674816 * k + 18100529 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 18100529) = 34012224 * k + 27150794 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 27150794) = 17006112 * k + 13575397 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13575397) = 25509168 * k + 20363096 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20363096) = 12754584 * k + 10181548 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10181548) = 6377292 * k + 5090774 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5090774) = 3188646 * k + 2545387 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2545387) = 4782969 * k + 3818081 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52434 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52434 + 65536 * k)) = 4782969 * k + 3826766 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52434 + 65536 * k)) - 1) = 4782969 * k + 3826766 := by
  constructor
  · have arg_eq : 82 + 576 * (52434 + 65536 * k) = 37748736 * k + 30202066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30202066) = 18874368 * k + 15101033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15101033) = 28311552 * k + 22651550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22651550) = 14155776 * k + 11325775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11325775) = 21233664 * k + 16988663 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16988663) = 31850496 * k + 25482995 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25482995) = 47775744 * k + 38224493 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38224493) = 71663616 * k + 57336740 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 57336740) = 35831808 * k + 28668370 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 28668370) = 17915904 * k + 14334185 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14334185) = 26873856 * k + 21501278 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 21501278) = 13436928 * k + 10750639 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10750639) = 20155392 * k + 16125959 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16125959) = 30233088 * k + 24188939 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24188939) = 45349632 * k + 36283409 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 36283409) = 68024448 * k + 54425114 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 54425114) = 34012224 * k + 27212557 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 27212557) = 51018336 * k + 40818836 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 40818836) = 25509168 * k + 20409418 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20409418) = 12754584 * k + 10204709 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10204709) = 19131876 * k + 15307064 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15307064) = 9565938 * k + 7653532 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7653532) = 4782969 * k + 3826766 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52434 + 65536 * k)) - 1 = 339738624 * k + 271818593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 271818593) = 509607936 * k + 407727890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 407727890) = 254803968 * k + 203863945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 203863945) = 382205952 * k + 305795918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 305795918) = 191102976 * k + 152897959 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 152897959) = 286654464 * k + 229346939 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 229346939) = 429981696 * k + 344020409 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 344020409) = 644972544 * k + 516030614 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 516030614) = 322486272 * k + 258015307 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 258015307) = 483729408 * k + 387022961 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 387022961) = 725594112 * k + 580534442 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 580534442) = 362797056 * k + 290267221 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 290267221) = 544195584 * k + 435400832 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 435400832) = 272097792 * k + 217700416 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 217700416) = 136048896 * k + 108850208 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 108850208) = 68024448 * k + 54425104 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 54425104) = 34012224 * k + 27212552 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 27212552) = 17006112 * k + 13606276 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13606276) = 8503056 * k + 6803138 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6803138) = 4251528 * k + 3401569 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3401569) = 6377292 * k + 5102354 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5102354) = 3188646 * k + 2551177 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2551177) = 4782969 * k + 3826766 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52665 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52665 + 65536 * k)) = 531441 * k + 427070 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52665 + 65536 * k)) - 1) = 531441 * k + 427070 := by
  constructor
  · have arg_eq : 82 + 576 * (52665 + 65536 * k) = 37748736 * k + 30335122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30335122) = 18874368 * k + 15167561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15167561) = 28311552 * k + 22751342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22751342) = 14155776 * k + 11375671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11375671) = 21233664 * k + 17063507 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17063507) = 31850496 * k + 25595261 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25595261) = 47775744 * k + 38392892 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38392892) = 23887872 * k + 19196446 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 19196446) = 11943936 * k + 9598223 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9598223) = 17915904 * k + 14397335 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14397335) = 26873856 * k + 21596003 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 21596003) = 40310784 * k + 32394005 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 32394005) = 60466176 * k + 48591008 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 48591008) = 30233088 * k + 24295504 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24295504) = 15116544 * k + 12147752 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12147752) = 7558272 * k + 6073876 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6073876) = 3779136 * k + 3036938 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3036938) = 1889568 * k + 1518469 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1518469) = 2834352 * k + 2277704 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2277704) = 1417176 * k + 1138852 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1138852) = 708588 * k + 569426 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 569426) = 354294 * k + 284713 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 284713) = 531441 * k + 427070 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52665 + 65536 * k)) - 1 = 339738624 * k + 273016097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 273016097) = 509607936 * k + 409524146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 409524146) = 254803968 * k + 204762073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 204762073) = 382205952 * k + 307143110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 307143110) = 191102976 * k + 153571555 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 153571555) = 286654464 * k + 230357333 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 230357333) = 429981696 * k + 345536000 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 345536000) = 214990848 * k + 172768000 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 172768000) = 107495424 * k + 86384000 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 86384000) = 53747712 * k + 43192000 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 43192000) = 26873856 * k + 21596000 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 21596000) = 13436928 * k + 10798000 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10798000) = 6718464 * k + 5399000 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5399000) = 3359232 * k + 2699500 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2699500) = 1679616 * k + 1349750 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1349750) = 839808 * k + 674875 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 674875) = 1259712 * k + 1012313 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1012313) = 1889568 * k + 1518470 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1518470) = 944784 * k + 759235 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 759235) = 1417176 * k + 1138853 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1138853) = 2125764 * k + 1708280 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1708280) = 1062882 * k + 854140 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 854140) = 531441 * k + 427070 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52752 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52752 + 65536 * k)) = 4782969 * k + 3849974 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52752 + 65536 * k)) - 1) = 4782969 * k + 3849974 := by
  constructor
  · have arg_eq : 82 + 576 * (52752 + 65536 * k) = 37748736 * k + 30385234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30385234) = 18874368 * k + 15192617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15192617) = 28311552 * k + 22788926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22788926) = 14155776 * k + 11394463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11394463) = 21233664 * k + 17091695 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17091695) = 31850496 * k + 25637543 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25637543) = 47775744 * k + 38456315 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38456315) = 71663616 * k + 57684473 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 57684473) = 107495424 * k + 86526710 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 86526710) = 53747712 * k + 43263355 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 43263355) = 80621568 * k + 64895033 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 64895033) = 120932352 * k + 97342550 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 97342550) = 60466176 * k + 48671275 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 48671275) = 90699264 * k + 73006913 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 73006913) = 136048896 * k + 109510370 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 109510370) = 68024448 * k + 54755185 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 54755185) = 102036672 * k + 82132778 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 82132778) = 51018336 * k + 41066389 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 41066389) = 76527504 * k + 61599584 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 61599584) = 38263752 * k + 30799792 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 30799792) = 19131876 * k + 15399896 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15399896) = 9565938 * k + 7699948 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7699948) = 4782969 * k + 3849974 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52752 + 65536 * k)) - 1 = 339738624 * k + 273467105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 273467105) = 509607936 * k + 410200658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 410200658) = 254803968 * k + 205100329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 205100329) = 382205952 * k + 307650494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 307650494) = 191102976 * k + 153825247 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 153825247) = 286654464 * k + 230737871 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 230737871) = 429981696 * k + 346106807 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 346106807) = 644972544 * k + 519160211 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 519160211) = 967458816 * k + 778740317 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 778740317) = 1451188224 * k + 1168110476 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 1168110476) = 725594112 * k + 584055238 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 584055238) = 362797056 * k + 292027619 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 292027619) = 544195584 * k + 438041429 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 438041429) = 816293376 * k + 657062144 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (816293376 * k + 657062144) = 408146688 * k + 328531072 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 328531072) = 204073344 * k + 164265536 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 164265536) = 102036672 * k + 82132768 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 82132768) = 51018336 * k + 41066384 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 41066384) = 25509168 * k + 20533192 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20533192) = 12754584 * k + 10266596 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10266596) = 6377292 * k + 5133298 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5133298) = 3188646 * k + 2566649 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2566649) = 4782969 * k + 3849974 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_52782 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (52782 + 65536 * k)) = 4782969 * k + 3852164 ∧
    shortcutStep^[22] (9 * (82 + 576 * (52782 + 65536 * k)) - 1) = 4782969 * k + 3852164 := by
  constructor
  · have arg_eq : 82 + 576 * (52782 + 65536 * k) = 37748736 * k + 30402514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30402514) = 18874368 * k + 15201257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15201257) = 28311552 * k + 22801886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 22801886) = 14155776 * k + 11400943 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11400943) = 21233664 * k + 17101415 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17101415) = 31850496 * k + 25652123 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25652123) = 47775744 * k + 38478185 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38478185) = 71663616 * k + 57717278 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 57717278) = 35831808 * k + 28858639 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 28858639) = 53747712 * k + 43287959 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 43287959) = 80621568 * k + 64931939 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 64931939) = 120932352 * k + 97397909 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 97397909) = 181398528 * k + 146096864 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 146096864) = 90699264 * k + 73048432 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 73048432) = 45349632 * k + 36524216 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 36524216) = 22674816 * k + 18262108 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 18262108) = 11337408 * k + 9131054 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9131054) = 5668704 * k + 4565527 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4565527) = 8503056 * k + 6848291 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6848291) = 12754584 * k + 10272437 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10272437) = 19131876 * k + 15408656 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15408656) = 9565938 * k + 7704328 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7704328) = 4782969 * k + 3852164 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (52782 + 65536 * k)) - 1 = 339738624 * k + 273622625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 273622625) = 509607936 * k + 410433938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 410433938) = 254803968 * k + 205216969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 205216969) = 382205952 * k + 307825454 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 307825454) = 191102976 * k + 153912727 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 153912727) = 286654464 * k + 230869091 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 230869091) = 429981696 * k + 346303637 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 346303637) = 644972544 * k + 519455456 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 519455456) = 322486272 * k + 259727728 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 259727728) = 161243136 * k + 129863864 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 129863864) = 80621568 * k + 64931932 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 64931932) = 40310784 * k + 32465966 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 32465966) = 20155392 * k + 16232983 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16232983) = 30233088 * k + 24349475 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 24349475) = 45349632 * k + 36524213 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 36524213) = 68024448 * k + 54786320 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 54786320) = 34012224 * k + 27393160 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 27393160) = 17006112 * k + 13696580 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13696580) = 8503056 * k + 6848290 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6848290) = 4251528 * k + 3424145 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3424145) = 6377292 * k + 5136218 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5136218) = 3188646 * k + 2568109 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2568109) = 4782969 * k + 3852164 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_53261 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (53261 + 65536 * k)) = 531441 * k + 431903 ∧
    shortcutStep^[22] (9 * (82 + 576 * (53261 + 65536 * k)) - 1) = 531441 * k + 431903 := by
  constructor
  · have arg_eq : 82 + 576 * (53261 + 65536 * k) = 37748736 * k + 30678418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30678418) = 18874368 * k + 15339209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15339209) = 28311552 * k + 23008814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23008814) = 14155776 * k + 11504407 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11504407) = 21233664 * k + 17256611 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17256611) = 31850496 * k + 25884917 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 25884917) = 47775744 * k + 38827376 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 38827376) = 23887872 * k + 19413688 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 19413688) = 11943936 * k + 9706844 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9706844) = 5971968 * k + 4853422 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4853422) = 2985984 * k + 2426711 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2426711) = 4478976 * k + 3640067 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3640067) = 6718464 * k + 5460101 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5460101) = 10077696 * k + 8190152 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8190152) = 5038848 * k + 4095076 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4095076) = 2519424 * k + 2047538 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2047538) = 1259712 * k + 1023769 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1023769) = 1889568 * k + 1535654 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1535654) = 944784 * k + 767827 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 767827) = 1417176 * k + 1151741 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1151741) = 2125764 * k + 1727612 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1727612) = 1062882 * k + 863806 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 863806) = 531441 * k + 431903 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (53261 + 65536 * k)) - 1 = 339738624 * k + 276105761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 276105761) = 509607936 * k + 414158642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 414158642) = 254803968 * k + 207079321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 207079321) = 382205952 * k + 310618982 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 310618982) = 191102976 * k + 155309491 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 155309491) = 286654464 * k + 232964237 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 232964237) = 429981696 * k + 349446356 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 349446356) = 214990848 * k + 174723178 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 174723178) = 107495424 * k + 87361589 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 87361589) = 161243136 * k + 131042384 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 131042384) = 80621568 * k + 65521192 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 65521192) = 40310784 * k + 32760596 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 32760596) = 20155392 * k + 16380298 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 16380298) = 10077696 * k + 8190149 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8190149) = 15116544 * k + 12285224 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12285224) = 7558272 * k + 6142612 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6142612) = 3779136 * k + 3071306 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3071306) = 1889568 * k + 1535653 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1535653) = 2834352 * k + 2303480 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2303480) = 1417176 * k + 1151740 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1151740) = 708588 * k + 575870 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 575870) = 354294 * k + 287935 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 287935) = 531441 * k + 431903 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_53753 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (53753 + 65536 * k)) = 4782969 * k + 3923030 ∧
    shortcutStep^[22] (9 * (82 + 576 * (53753 + 65536 * k)) - 1) = 4782969 * k + 3923030 := by
  constructor
  · have arg_eq : 82 + 576 * (53753 + 65536 * k) = 37748736 * k + 30961810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 30961810) = 18874368 * k + 15480905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15480905) = 28311552 * k + 23221358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23221358) = 14155776 * k + 11610679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11610679) = 21233664 * k + 17416019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17416019) = 31850496 * k + 26124029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26124029) = 47775744 * k + 39186044 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 39186044) = 23887872 * k + 19593022 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 19593022) = 11943936 * k + 9796511 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9796511) = 17915904 * k + 14694767 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 14694767) = 26873856 * k + 22042151 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22042151) = 40310784 * k + 33063227 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33063227) = 60466176 * k + 49594841 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 49594841) = 90699264 * k + 74392262 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 74392262) = 45349632 * k + 37196131 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 37196131) = 68024448 * k + 55794197 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 55794197) = 102036672 * k + 83691296 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 83691296) = 51018336 * k + 41845648 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 41845648) = 25509168 * k + 20922824 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 20922824) = 12754584 * k + 10461412 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10461412) = 6377292 * k + 5230706 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5230706) = 3188646 * k + 2615353 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2615353) = 4782969 * k + 3923030 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (53753 + 65536 * k)) - 1 = 339738624 * k + 278656289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 278656289) = 509607936 * k + 417984434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 417984434) = 254803968 * k + 208992217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 208992217) = 382205952 * k + 313488326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 313488326) = 191102976 * k + 156744163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 156744163) = 286654464 * k + 235116245 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 235116245) = 429981696 * k + 352674368 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 352674368) = 214990848 * k + 176337184 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 176337184) = 107495424 * k + 88168592 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 88168592) = 53747712 * k + 44084296 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 44084296) = 26873856 * k + 22042148 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22042148) = 13436928 * k + 11021074 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11021074) = 6718464 * k + 5510537 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5510537) = 10077696 * k + 8265806 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8265806) = 5038848 * k + 4132903 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4132903) = 7558272 * k + 6199355 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6199355) = 11337408 * k + 9299033 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9299033) = 17006112 * k + 13948550 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13948550) = 8503056 * k + 6974275 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6974275) = 12754584 * k + 10461413 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10461413) = 19131876 * k + 15692120 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15692120) = 9565938 * k + 7846060 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7846060) = 4782969 * k + 3923030 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_54798 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (54798 + 65536 * k)) = 4782969 * k + 3999296 ∧
    shortcutStep^[22] (9 * (82 + 576 * (54798 + 65536 * k)) - 1) = 4782969 * k + 3999296 := by
  constructor
  · have arg_eq : 82 + 576 * (54798 + 65536 * k) = 37748736 * k + 31563730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31563730) = 18874368 * k + 15781865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15781865) = 28311552 * k + 23672798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23672798) = 14155776 * k + 11836399 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11836399) = 21233664 * k + 17754599 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17754599) = 31850496 * k + 26631899 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26631899) = 47775744 * k + 39947849 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 39947849) = 71663616 * k + 59921774 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 59921774) = 35831808 * k + 29960887 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 29960887) = 53747712 * k + 44941331 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 44941331) = 80621568 * k + 67411997 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 67411997) = 120932352 * k + 101117996 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 101117996) = 60466176 * k + 50558998 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50558998) = 30233088 * k + 25279499 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25279499) = 45349632 * k + 37919249 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 37919249) = 68024448 * k + 56878874 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 56878874) = 34012224 * k + 28439437 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28439437) = 51018336 * k + 42659156 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 42659156) = 25509168 * k + 21329578 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21329578) = 12754584 * k + 10664789 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10664789) = 19131876 * k + 15997184 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 15997184) = 9565938 * k + 7998592 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7998592) = 4782969 * k + 3999296 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (54798 + 65536 * k)) - 1 = 339738624 * k + 284073569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 284073569) = 509607936 * k + 426110354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 426110354) = 254803968 * k + 213055177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 213055177) = 382205952 * k + 319582766 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 319582766) = 191102976 * k + 159791383 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 159791383) = 286654464 * k + 239687075 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 239687075) = 429981696 * k + 359530613 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 359530613) = 644972544 * k + 539295920 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 539295920) = 322486272 * k + 269647960 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 269647960) = 161243136 * k + 134823980 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 134823980) = 80621568 * k + 67411990 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 67411990) = 40310784 * k + 33705995 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33705995) = 60466176 * k + 50558993 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50558993) = 90699264 * k + 75838490 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 75838490) = 45349632 * k + 37919245 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 37919245) = 68024448 * k + 56878868 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 56878868) = 34012224 * k + 28439434 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28439434) = 17006112 * k + 14219717 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14219717) = 25509168 * k + 21329576 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21329576) = 12754584 * k + 10664788 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10664788) = 6377292 * k + 5332394 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5332394) = 3188646 * k + 2666197 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2666197) = 4782969 * k + 3999296 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_54972 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (54972 + 65536 * k)) = 4782969 * k + 4011995 ∧
    shortcutStep^[22] (9 * (82 + 576 * (54972 + 65536 * k)) - 1) = 4782969 * k + 4011995 := by
  constructor
  · have arg_eq : 82 + 576 * (54972 + 65536 * k) = 37748736 * k + 31663954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31663954) = 18874368 * k + 15831977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15831977) = 28311552 * k + 23747966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23747966) = 14155776 * k + 11873983 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11873983) = 21233664 * k + 17810975 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17810975) = 31850496 * k + 26716463 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26716463) = 47775744 * k + 40074695 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40074695) = 71663616 * k + 60112043 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 60112043) = 107495424 * k + 90168065 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 90168065) = 161243136 * k + 135252098 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 135252098) = 80621568 * k + 67626049 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 67626049) = 120932352 * k + 101439074 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 101439074) = 60466176 * k + 50719537 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50719537) = 90699264 * k + 76079306 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 76079306) = 45349632 * k + 38039653 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 38039653) = 68024448 * k + 57059480 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 57059480) = 34012224 * k + 28529740 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28529740) = 17006112 * k + 14264870 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14264870) = 8503056 * k + 7132435 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7132435) = 12754584 * k + 10698653 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10698653) = 19131876 * k + 16047980 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16047980) = 9565938 * k + 8023990 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8023990) = 4782969 * k + 4011995 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (54972 + 65536 * k)) - 1 = 339738624 * k + 284975585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 284975585) = 509607936 * k + 427463378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 427463378) = 254803968 * k + 213731689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 213731689) = 382205952 * k + 320597534 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 320597534) = 191102976 * k + 160298767 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 160298767) = 286654464 * k + 240448151 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 240448151) = 429981696 * k + 360672227 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 360672227) = 644972544 * k + 541008341 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 541008341) = 967458816 * k + 811512512 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 811512512) = 483729408 * k + 405756256 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 405756256) = 241864704 * k + 202878128 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 202878128) = 120932352 * k + 101439064 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 101439064) = 60466176 * k + 50719532 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50719532) = 30233088 * k + 25359766 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25359766) = 15116544 * k + 12679883 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12679883) = 22674816 * k + 19019825 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19019825) = 34012224 * k + 28529738 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28529738) = 17006112 * k + 14264869 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14264869) = 25509168 * k + 21397304 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21397304) = 12754584 * k + 10698652 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10698652) = 6377292 * k + 5349326 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5349326) = 3188646 * k + 2674663 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2674663) = 4782969 * k + 4011995 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22N
