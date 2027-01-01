import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, G: new classes mod 65536

lean-e, 2026-12-16. Shard G of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22G

open CollatzConjecture.QBDirectMeeting

theorem meet22_22954 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (22954 + 65536 * k)) = 1594323 * k + 558416 ∧
    shortcutStep^[22] (9 * (82 + 576 * (22954 + 65536 * k)) - 1) = 1594323 * k + 558416 := by
  constructor
  · have arg_eq : 82 + 576 * (22954 + 65536 * k) = 37748736 * k + 13221586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13221586) = 18874368 * k + 6610793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6610793) = 28311552 * k + 9916190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9916190) = 14155776 * k + 4958095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4958095) = 21233664 * k + 7437143 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7437143) = 31850496 * k + 11155715 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11155715) = 47775744 * k + 16733573 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16733573) = 71663616 * k + 25100360 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25100360) = 35831808 * k + 12550180 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12550180) = 17915904 * k + 6275090 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6275090) = 8957952 * k + 3137545 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3137545) = 13436928 * k + 4706318 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4706318) = 6718464 * k + 2353159 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2353159) = 10077696 * k + 3529739 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3529739) = 15116544 * k + 5294609 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5294609) = 22674816 * k + 7941914 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7941914) = 11337408 * k + 3970957 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3970957) = 17006112 * k + 5956436 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5956436) = 8503056 * k + 2978218 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2978218) = 4251528 * k + 1489109 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1489109) = 6377292 * k + 2233664 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2233664) = 3188646 * k + 1116832 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1116832) = 1594323 * k + 558416 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (22954 + 65536 * k)) - 1 = 339738624 * k + 118994273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 118994273) = 509607936 * k + 178491410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 178491410) = 254803968 * k + 89245705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 89245705) = 382205952 * k + 133868558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 133868558) = 191102976 * k + 66934279 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 66934279) = 286654464 * k + 100401419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 100401419) = 429981696 * k + 150602129 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 150602129) = 644972544 * k + 225903194 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 225903194) = 322486272 * k + 112951597 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 112951597) = 483729408 * k + 169427396 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 169427396) = 241864704 * k + 84713698 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 84713698) = 120932352 * k + 42356849 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 42356849) = 181398528 * k + 63535274 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 63535274) = 90699264 * k + 31767637 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 31767637) = 136048896 * k + 47651456 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 47651456) = 68024448 * k + 23825728 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 23825728) = 34012224 * k + 11912864 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 11912864) = 17006112 * k + 5956432 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5956432) = 8503056 * k + 2978216 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2978216) = 4251528 * k + 1489108 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1489108) = 2125764 * k + 744554 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 744554) = 1062882 * k + 372277 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 372277) = 1594323 * k + 558416 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23082 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23082 + 65536 * k)) = 1594323 * k + 561530 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23082 + 65536 * k)) - 1) = 1594323 * k + 561530 := by
  constructor
  · have arg_eq : 82 + 576 * (23082 + 65536 * k) = 37748736 * k + 13295314 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13295314) = 18874368 * k + 6647657 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6647657) = 28311552 * k + 9971486 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9971486) = 14155776 * k + 4985743 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4985743) = 21233664 * k + 7478615 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7478615) = 31850496 * k + 11217923 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11217923) = 47775744 * k + 16826885 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16826885) = 71663616 * k + 25240328 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25240328) = 35831808 * k + 12620164 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12620164) = 17915904 * k + 6310082 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6310082) = 8957952 * k + 3155041 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3155041) = 13436928 * k + 4732562 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4732562) = 6718464 * k + 2366281 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2366281) = 10077696 * k + 3549422 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3549422) = 5038848 * k + 1774711 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1774711) = 7558272 * k + 2662067 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2662067) = 11337408 * k + 3993101 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3993101) = 17006112 * k + 5989652 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5989652) = 8503056 * k + 2994826 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2994826) = 4251528 * k + 1497413 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1497413) = 6377292 * k + 2246120 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2246120) = 3188646 * k + 1123060 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1123060) = 1594323 * k + 561530 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23082 + 65536 * k)) - 1 = 339738624 * k + 119657825 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 119657825) = 509607936 * k + 179486738 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 179486738) = 254803968 * k + 89743369 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 89743369) = 382205952 * k + 134615054 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 134615054) = 191102976 * k + 67307527 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 67307527) = 286654464 * k + 100961291 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 100961291) = 429981696 * k + 151441937 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 151441937) = 644972544 * k + 227162906 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 227162906) = 322486272 * k + 113581453 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 113581453) = 483729408 * k + 170372180 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 170372180) = 241864704 * k + 85186090 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 85186090) = 120932352 * k + 42593045 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 42593045) = 181398528 * k + 63889568 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 63889568) = 90699264 * k + 31944784 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 31944784) = 45349632 * k + 15972392 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 15972392) = 22674816 * k + 7986196 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7986196) = 11337408 * k + 3993098 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3993098) = 5668704 * k + 1996549 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1996549) = 8503056 * k + 2994824 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2994824) = 4251528 * k + 1497412 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1497412) = 2125764 * k + 748706 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 748706) = 1062882 * k + 374353 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 374353) = 1594323 * k + 561530 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23161 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23161 + 65536 * k)) = 4782969 * k + 1690355 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23161 + 65536 * k)) - 1) = 4782969 * k + 1690355 := by
  constructor
  · have arg_eq : 82 + 576 * (23161 + 65536 * k) = 37748736 * k + 13340818 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13340818) = 18874368 * k + 6670409 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6670409) = 28311552 * k + 10005614 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10005614) = 14155776 * k + 5002807 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5002807) = 21233664 * k + 7504211 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7504211) = 31850496 * k + 11256317 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11256317) = 47775744 * k + 16884476 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16884476) = 23887872 * k + 8442238 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8442238) = 11943936 * k + 4221119 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4221119) = 17915904 * k + 6331679 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6331679) = 26873856 * k + 9497519 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9497519) = 40310784 * k + 14246279 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14246279) = 60466176 * k + 21369419 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21369419) = 90699264 * k + 32054129 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 32054129) = 136048896 * k + 48081194 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 48081194) = 68024448 * k + 24040597 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 24040597) = 102036672 * k + 36060896 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 36060896) = 51018336 * k + 18030448 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 18030448) = 25509168 * k + 9015224 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 9015224) = 12754584 * k + 4507612 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4507612) = 6377292 * k + 2253806 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2253806) = 3188646 * k + 1126903 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1126903) = 4782969 * k + 1690355 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23161 + 65536 * k)) - 1 = 339738624 * k + 120067361 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 120067361) = 509607936 * k + 180101042 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 180101042) = 254803968 * k + 90050521 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 90050521) = 382205952 * k + 135075782 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 135075782) = 191102976 * k + 67537891 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 67537891) = 286654464 * k + 101306837 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 101306837) = 429981696 * k + 151960256 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 151960256) = 214990848 * k + 75980128 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 75980128) = 107495424 * k + 37990064 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 37990064) = 53747712 * k + 18995032 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 18995032) = 26873856 * k + 9497516 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9497516) = 13436928 * k + 4748758 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4748758) = 6718464 * k + 2374379 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2374379) = 10077696 * k + 3561569 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3561569) = 15116544 * k + 5342354 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5342354) = 7558272 * k + 2671177 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2671177) = 11337408 * k + 4006766 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4006766) = 5668704 * k + 2003383 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2003383) = 8503056 * k + 3005075 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3005075) = 12754584 * k + 4507613 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4507613) = 19131876 * k + 6761420 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6761420) = 9565938 * k + 3380710 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3380710) = 4782969 * k + 1690355 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23183 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23183 + 65536 * k)) = 1594323 * k + 563987 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23183 + 65536 * k)) - 1) = 1594323 * k + 563987 := by
  constructor
  · have arg_eq : 82 + 576 * (23183 + 65536 * k) = 37748736 * k + 13353490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13353490) = 18874368 * k + 6676745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6676745) = 28311552 * k + 10015118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10015118) = 14155776 * k + 5007559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5007559) = 21233664 * k + 7511339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7511339) = 31850496 * k + 11267009 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11267009) = 47775744 * k + 16900514 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16900514) = 23887872 * k + 8450257 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8450257) = 35831808 * k + 12675386 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12675386) = 17915904 * k + 6337693 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6337693) = 26873856 * k + 9506540 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9506540) = 13436928 * k + 4753270 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4753270) = 6718464 * k + 2376635 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2376635) = 10077696 * k + 3564953 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3564953) = 15116544 * k + 5347430 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5347430) = 7558272 * k + 2673715 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2673715) = 11337408 * k + 4010573 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4010573) = 17006112 * k + 6015860 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6015860) = 8503056 * k + 3007930 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3007930) = 4251528 * k + 1503965 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1503965) = 6377292 * k + 2255948 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2255948) = 3188646 * k + 1127974 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1127974) = 1594323 * k + 563987 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23183 + 65536 * k)) - 1 = 339738624 * k + 120181409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 120181409) = 509607936 * k + 180272114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 180272114) = 254803968 * k + 90136057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 90136057) = 382205952 * k + 135204086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 135204086) = 191102976 * k + 67602043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 67602043) = 286654464 * k + 101403065 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 101403065) = 429981696 * k + 152104598 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 152104598) = 214990848 * k + 76052299 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 76052299) = 322486272 * k + 114078449 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 114078449) = 483729408 * k + 171117674 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 171117674) = 241864704 * k + 85558837 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 85558837) = 362797056 * k + 128338256 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 128338256) = 181398528 * k + 64169128 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 64169128) = 90699264 * k + 32084564 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 32084564) = 45349632 * k + 16042282 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16042282) = 22674816 * k + 8021141 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8021141) = 34012224 * k + 12031712 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12031712) = 17006112 * k + 6015856 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6015856) = 8503056 * k + 3007928 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3007928) = 4251528 * k + 1503964 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1503964) = 2125764 * k + 751982 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 751982) = 1062882 * k + 375991 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 375991) = 1594323 * k + 563987 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23262 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23262 + 65536 * k)) = 4782969 * k + 1697726 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23262 + 65536 * k)) - 1) = 4782969 * k + 1697726 := by
  constructor
  · have arg_eq : 82 + 576 * (23262 + 65536 * k) = 37748736 * k + 13398994 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13398994) = 18874368 * k + 6699497 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6699497) = 28311552 * k + 10049246 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10049246) = 14155776 * k + 5024623 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5024623) = 21233664 * k + 7536935 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7536935) = 31850496 * k + 11305403 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11305403) = 47775744 * k + 16958105 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16958105) = 71663616 * k + 25437158 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25437158) = 35831808 * k + 12718579 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12718579) = 53747712 * k + 19077869 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19077869) = 80621568 * k + 28616804 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 28616804) = 40310784 * k + 14308402 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14308402) = 20155392 * k + 7154201 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7154201) = 30233088 * k + 10731302 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10731302) = 15116544 * k + 5365651 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5365651) = 22674816 * k + 8048477 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8048477) = 34012224 * k + 12072716 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12072716) = 17006112 * k + 6036358 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6036358) = 8503056 * k + 3018179 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3018179) = 12754584 * k + 4527269 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4527269) = 19131876 * k + 6790904 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6790904) = 9565938 * k + 3395452 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3395452) = 4782969 * k + 1697726 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23262 + 65536 * k)) - 1 = 339738624 * k + 120590945 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 120590945) = 509607936 * k + 180886418 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 180886418) = 254803968 * k + 90443209 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 90443209) = 382205952 * k + 135664814 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 135664814) = 191102976 * k + 67832407 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 67832407) = 286654464 * k + 101748611 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 101748611) = 429981696 * k + 152622917 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 152622917) = 644972544 * k + 228934376 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 228934376) = 322486272 * k + 114467188 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 114467188) = 161243136 * k + 57233594 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 57233594) = 80621568 * k + 28616797 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 28616797) = 120932352 * k + 42925196 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 42925196) = 60466176 * k + 21462598 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21462598) = 30233088 * k + 10731299 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10731299) = 45349632 * k + 16096949 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16096949) = 68024448 * k + 24145424 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 24145424) = 34012224 * k + 12072712 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12072712) = 17006112 * k + 6036356 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6036356) = 8503056 * k + 3018178 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3018178) = 4251528 * k + 1509089 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1509089) = 6377292 * k + 2263634 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2263634) = 3188646 * k + 1131817 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1131817) = 4782969 * k + 1697726 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23353 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23353 + 65536 * k)) = 4782969 * k + 1704368 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23353 + 65536 * k)) - 1) = 4782969 * k + 1704368 := by
  constructor
  · have arg_eq : 82 + 576 * (23353 + 65536 * k) = 37748736 * k + 13451410 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13451410) = 18874368 * k + 6725705 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6725705) = 28311552 * k + 10088558 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10088558) = 14155776 * k + 5044279 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5044279) = 21233664 * k + 7566419 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7566419) = 31850496 * k + 11349629 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11349629) = 47775744 * k + 17024444 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17024444) = 23887872 * k + 8512222 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8512222) = 11943936 * k + 4256111 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4256111) = 17915904 * k + 6384167 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6384167) = 26873856 * k + 9576251 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9576251) = 40310784 * k + 14364377 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14364377) = 60466176 * k + 21546566 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21546566) = 30233088 * k + 10773283 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10773283) = 45349632 * k + 16159925 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16159925) = 68024448 * k + 24239888 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 24239888) = 34012224 * k + 12119944 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12119944) = 17006112 * k + 6059972 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6059972) = 8503056 * k + 3029986 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3029986) = 4251528 * k + 1514993 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1514993) = 6377292 * k + 2272490 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2272490) = 3188646 * k + 1136245 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1136245) = 4782969 * k + 1704368 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23353 + 65536 * k)) - 1 = 339738624 * k + 121062689 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 121062689) = 509607936 * k + 181594034 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 181594034) = 254803968 * k + 90797017 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 90797017) = 382205952 * k + 136195526 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 136195526) = 191102976 * k + 68097763 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 68097763) = 286654464 * k + 102146645 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 102146645) = 429981696 * k + 153219968 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 153219968) = 214990848 * k + 76609984 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 76609984) = 107495424 * k + 38304992 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 38304992) = 53747712 * k + 19152496 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19152496) = 26873856 * k + 9576248 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9576248) = 13436928 * k + 4788124 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4788124) = 6718464 * k + 2394062 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2394062) = 3359232 * k + 1197031 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1197031) = 5038848 * k + 1795547 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1795547) = 7558272 * k + 2693321 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2693321) = 11337408 * k + 4039982 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4039982) = 5668704 * k + 2019991 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2019991) = 8503056 * k + 3029987 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3029987) = 12754584 * k + 4544981 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4544981) = 19131876 * k + 6817472 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6817472) = 9565938 * k + 3408736 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3408736) = 4782969 * k + 1704368 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23518 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23518 + 65536 * k)) = 4782969 * k + 1716410 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23518 + 65536 * k)) - 1) = 4782969 * k + 1716410 := by
  constructor
  · have arg_eq : 82 + 576 * (23518 + 65536 * k) = 37748736 * k + 13546450 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13546450) = 18874368 * k + 6773225 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6773225) = 28311552 * k + 10159838 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10159838) = 14155776 * k + 5079919 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5079919) = 21233664 * k + 7619879 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7619879) = 31850496 * k + 11429819 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11429819) = 47775744 * k + 17144729 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17144729) = 71663616 * k + 25717094 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25717094) = 35831808 * k + 12858547 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12858547) = 53747712 * k + 19287821 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19287821) = 80621568 * k + 28931732 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 28931732) = 40310784 * k + 14465866 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14465866) = 20155392 * k + 7232933 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7232933) = 30233088 * k + 10849400 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10849400) = 15116544 * k + 5424700 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5424700) = 7558272 * k + 2712350 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2712350) = 3779136 * k + 1356175 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1356175) = 5668704 * k + 2034263 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2034263) = 8503056 * k + 3051395 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3051395) = 12754584 * k + 4577093 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4577093) = 19131876 * k + 6865640 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6865640) = 9565938 * k + 3432820 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3432820) = 4782969 * k + 1716410 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23518 + 65536 * k)) - 1 = 339738624 * k + 121918049 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 121918049) = 509607936 * k + 182877074 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 182877074) = 254803968 * k + 91438537 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 91438537) = 382205952 * k + 137157806 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 137157806) = 191102976 * k + 68578903 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 68578903) = 286654464 * k + 102868355 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 102868355) = 429981696 * k + 154302533 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 154302533) = 644972544 * k + 231453800 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 231453800) = 322486272 * k + 115726900 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 115726900) = 161243136 * k + 57863450 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 57863450) = 80621568 * k + 28931725 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 28931725) = 120932352 * k + 43397588 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 43397588) = 60466176 * k + 21698794 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21698794) = 30233088 * k + 10849397 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10849397) = 45349632 * k + 16274096 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16274096) = 22674816 * k + 8137048 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8137048) = 11337408 * k + 4068524 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4068524) = 5668704 * k + 2034262 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2034262) = 2834352 * k + 1017131 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1017131) = 4251528 * k + 1525697 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1525697) = 6377292 * k + 2288546 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2288546) = 3188646 * k + 1144273 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1144273) = 4782969 * k + 1716410 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23555 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23555 + 65536 * k)) = 4782969 * k + 1719110 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23555 + 65536 * k)) - 1) = 4782969 * k + 1719110 := by
  constructor
  · have arg_eq : 82 + 576 * (23555 + 65536 * k) = 37748736 * k + 13567762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13567762) = 18874368 * k + 6783881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6783881) = 28311552 * k + 10175822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10175822) = 14155776 * k + 5087911 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5087911) = 21233664 * k + 7631867 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7631867) = 31850496 * k + 11447801 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11447801) = 47775744 * k + 17171702 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17171702) = 23887872 * k + 8585851 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8585851) = 35831808 * k + 12878777 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12878777) = 53747712 * k + 19318166 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19318166) = 26873856 * k + 9659083 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9659083) = 40310784 * k + 14488625 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14488625) = 60466176 * k + 21732938 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21732938) = 30233088 * k + 10866469 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10866469) = 45349632 * k + 16299704 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16299704) = 22674816 * k + 8149852 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8149852) = 11337408 * k + 4074926 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4074926) = 5668704 * k + 2037463 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2037463) = 8503056 * k + 3056195 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3056195) = 12754584 * k + 4584293 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4584293) = 19131876 * k + 6876440 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6876440) = 9565938 * k + 3438220 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3438220) = 4782969 * k + 1719110 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23555 + 65536 * k)) - 1 = 339738624 * k + 122109857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 122109857) = 509607936 * k + 183164786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 183164786) = 254803968 * k + 91582393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 91582393) = 382205952 * k + 137373590 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 137373590) = 191102976 * k + 68686795 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 68686795) = 286654464 * k + 103030193 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 103030193) = 429981696 * k + 154545290 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 154545290) = 214990848 * k + 77272645 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 77272645) = 322486272 * k + 115908968 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 115908968) = 161243136 * k + 57954484 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 57954484) = 80621568 * k + 28977242 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 28977242) = 40310784 * k + 14488621 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14488621) = 60466176 * k + 21732932 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21732932) = 30233088 * k + 10866466 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10866466) = 15116544 * k + 5433233 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5433233) = 22674816 * k + 8149850 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8149850) = 11337408 * k + 4074925 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4074925) = 17006112 * k + 6112388 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6112388) = 8503056 * k + 3056194 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3056194) = 4251528 * k + 1528097 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1528097) = 6377292 * k + 2292146 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2292146) = 3188646 * k + 1146073 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1146073) = 4782969 * k + 1719110 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23609 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23609 + 65536 * k)) = 4782969 * k + 1723052 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23609 + 65536 * k)) - 1) = 4782969 * k + 1723052 := by
  constructor
  · have arg_eq : 82 + 576 * (23609 + 65536 * k) = 37748736 * k + 13598866 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13598866) = 18874368 * k + 6799433 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6799433) = 28311552 * k + 10199150 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10199150) = 14155776 * k + 5099575 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5099575) = 21233664 * k + 7649363 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7649363) = 31850496 * k + 11474045 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11474045) = 47775744 * k + 17211068 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17211068) = 23887872 * k + 8605534 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8605534) = 11943936 * k + 4302767 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4302767) = 17915904 * k + 6454151 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6454151) = 26873856 * k + 9681227 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9681227) = 40310784 * k + 14521841 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14521841) = 60466176 * k + 21782762 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21782762) = 30233088 * k + 10891381 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10891381) = 45349632 * k + 16337072 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16337072) = 22674816 * k + 8168536 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8168536) = 11337408 * k + 4084268 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4084268) = 5668704 * k + 2042134 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2042134) = 2834352 * k + 1021067 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1021067) = 4251528 * k + 1531601 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1531601) = 6377292 * k + 2297402 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2297402) = 3188646 * k + 1148701 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1148701) = 4782969 * k + 1723052 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23609 + 65536 * k)) - 1 = 339738624 * k + 122389793 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 122389793) = 509607936 * k + 183584690 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 183584690) = 254803968 * k + 91792345 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 91792345) = 382205952 * k + 137688518 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 137688518) = 191102976 * k + 68844259 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 68844259) = 286654464 * k + 103266389 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 103266389) = 429981696 * k + 154899584 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 154899584) = 214990848 * k + 77449792 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 77449792) = 107495424 * k + 38724896 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 38724896) = 53747712 * k + 19362448 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19362448) = 26873856 * k + 9681224 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9681224) = 13436928 * k + 4840612 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4840612) = 6718464 * k + 2420306 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2420306) = 3359232 * k + 1210153 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1210153) = 5038848 * k + 1815230 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1815230) = 2519424 * k + 907615 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 907615) = 3779136 * k + 1361423 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1361423) = 5668704 * k + 2042135 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2042135) = 8503056 * k + 3063203 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3063203) = 12754584 * k + 4594805 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4594805) = 19131876 * k + 6892208 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6892208) = 9565938 * k + 3446104 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3446104) = 4782969 * k + 1723052 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23695 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23695 + 65536 * k)) = 1594323 * k + 576443 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23695 + 65536 * k)) - 1) = 1594323 * k + 576443 := by
  constructor
  · have arg_eq : 82 + 576 * (23695 + 65536 * k) = 37748736 * k + 13648402 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13648402) = 18874368 * k + 6824201 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6824201) = 28311552 * k + 10236302 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10236302) = 14155776 * k + 5118151 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5118151) = 21233664 * k + 7677227 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7677227) = 31850496 * k + 11515841 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11515841) = 47775744 * k + 17273762 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17273762) = 23887872 * k + 8636881 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8636881) = 35831808 * k + 12955322 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 12955322) = 17915904 * k + 6477661 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6477661) = 26873856 * k + 9716492 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9716492) = 13436928 * k + 4858246 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4858246) = 6718464 * k + 2429123 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2429123) = 10077696 * k + 3643685 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3643685) = 15116544 * k + 5465528 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5465528) = 7558272 * k + 2732764 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2732764) = 3779136 * k + 1366382 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1366382) = 1889568 * k + 683191 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 683191) = 2834352 * k + 1024787 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1024787) = 4251528 * k + 1537181 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1537181) = 6377292 * k + 2305772 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2305772) = 3188646 * k + 1152886 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1152886) = 1594323 * k + 576443 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23695 + 65536 * k)) - 1 = 339738624 * k + 122835617 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 122835617) = 509607936 * k + 184253426 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 184253426) = 254803968 * k + 92126713 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 92126713) = 382205952 * k + 138190070 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 138190070) = 191102976 * k + 69095035 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 69095035) = 286654464 * k + 103642553 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 103642553) = 429981696 * k + 155463830 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 155463830) = 214990848 * k + 77731915 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 77731915) = 322486272 * k + 116597873 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 116597873) = 483729408 * k + 174896810 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 174896810) = 241864704 * k + 87448405 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 87448405) = 362797056 * k + 131172608 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 131172608) = 181398528 * k + 65586304 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 65586304) = 90699264 * k + 32793152 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 32793152) = 45349632 * k + 16396576 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16396576) = 22674816 * k + 8198288 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8198288) = 11337408 * k + 4099144 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4099144) = 5668704 * k + 2049572 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2049572) = 2834352 * k + 1024786 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1024786) = 1417176 * k + 512393 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 512393) = 2125764 * k + 768590 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 768590) = 1062882 * k + 384295 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 384295) = 1594323 * k + 576443 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23705 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23705 + 65536 * k)) = 1594323 * k + 576686 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23705 + 65536 * k)) - 1) = 1594323 * k + 576686 := by
  constructor
  · have arg_eq : 82 + 576 * (23705 + 65536 * k) = 37748736 * k + 13654162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13654162) = 18874368 * k + 6827081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6827081) = 28311552 * k + 10240622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10240622) = 14155776 * k + 5120311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5120311) = 21233664 * k + 7680467 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7680467) = 31850496 * k + 11520701 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11520701) = 47775744 * k + 17281052 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17281052) = 23887872 * k + 8640526 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8640526) = 11943936 * k + 4320263 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4320263) = 17915904 * k + 6480395 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6480395) = 26873856 * k + 9720593 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9720593) = 40310784 * k + 14580890 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14580890) = 20155392 * k + 7290445 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7290445) = 30233088 * k + 10935668 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10935668) = 15116544 * k + 5467834 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5467834) = 7558272 * k + 2733917 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2733917) = 11337408 * k + 4100876 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4100876) = 5668704 * k + 2050438 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2050438) = 2834352 * k + 1025219 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1025219) = 4251528 * k + 1537829 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1537829) = 6377292 * k + 2306744 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2306744) = 3188646 * k + 1153372 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1153372) = 1594323 * k + 576686 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23705 + 65536 * k)) - 1 = 339738624 * k + 122887457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 122887457) = 509607936 * k + 184331186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 184331186) = 254803968 * k + 92165593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 92165593) = 382205952 * k + 138248390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 138248390) = 191102976 * k + 69124195 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 69124195) = 286654464 * k + 103686293 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 103686293) = 429981696 * k + 155529440 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 155529440) = 214990848 * k + 77764720 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 77764720) = 107495424 * k + 38882360 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 38882360) = 53747712 * k + 19441180 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19441180) = 26873856 * k + 9720590 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9720590) = 13436928 * k + 4860295 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4860295) = 20155392 * k + 7290443 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7290443) = 30233088 * k + 10935665 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10935665) = 45349632 * k + 16403498 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16403498) = 22674816 * k + 8201749 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8201749) = 34012224 * k + 12302624 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12302624) = 17006112 * k + 6151312 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6151312) = 8503056 * k + 3075656 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3075656) = 4251528 * k + 1537828 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1537828) = 2125764 * k + 768914 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 768914) = 1062882 * k + 384457 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 384457) = 1594323 * k + 576686 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_23806 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (23806 + 65536 * k)) = 1594323 * k + 579143 ∧
    shortcutStep^[22] (9 * (82 + 576 * (23806 + 65536 * k)) - 1) = 1594323 * k + 579143 := by
  constructor
  · have arg_eq : 82 + 576 * (23806 + 65536 * k) = 37748736 * k + 13712338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13712338) = 18874368 * k + 6856169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6856169) = 28311552 * k + 10284254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10284254) = 14155776 * k + 5142127 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5142127) = 21233664 * k + 7713191 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7713191) = 31850496 * k + 11569787 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11569787) = 47775744 * k + 17354681 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17354681) = 71663616 * k + 26032022 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 26032022) = 35831808 * k + 13016011 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13016011) = 53747712 * k + 19524017 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19524017) = 80621568 * k + 29286026 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29286026) = 40310784 * k + 14643013 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14643013) = 60466176 * k + 21964520 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 21964520) = 30233088 * k + 10982260 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 10982260) = 15116544 * k + 5491130 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5491130) = 7558272 * k + 2745565 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2745565) = 11337408 * k + 4118348 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4118348) = 5668704 * k + 2059174 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2059174) = 2834352 * k + 1029587 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1029587) = 4251528 * k + 1544381 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1544381) = 6377292 * k + 2316572 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2316572) = 3188646 * k + 1158286 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1158286) = 1594323 * k + 579143 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (23806 + 65536 * k)) - 1 = 339738624 * k + 123411041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 123411041) = 509607936 * k + 185116562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 185116562) = 254803968 * k + 92558281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 92558281) = 382205952 * k + 138837422 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 138837422) = 191102976 * k + 69418711 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 69418711) = 286654464 * k + 104128067 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 104128067) = 429981696 * k + 156192101 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 156192101) = 644972544 * k + 234288152 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 234288152) = 322486272 * k + 117144076 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 117144076) = 161243136 * k + 58572038 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 58572038) = 80621568 * k + 29286019 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29286019) = 120932352 * k + 43929029 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 43929029) = 181398528 * k + 65893544 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 65893544) = 90699264 * k + 32946772 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 32946772) = 45349632 * k + 16473386 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16473386) = 22674816 * k + 8236693 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8236693) = 34012224 * k + 12355040 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12355040) = 17006112 * k + 6177520 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6177520) = 8503056 * k + 3088760 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3088760) = 4251528 * k + 1544380 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1544380) = 2125764 * k + 772190 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 772190) = 1062882 * k + 386095 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 386095) = 1594323 * k + 579143 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_24163 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (24163 + 65536 * k)) = 1594323 * k + 587828 ∧
    shortcutStep^[22] (9 * (82 + 576 * (24163 + 65536 * k)) - 1) = 1594323 * k + 587828 := by
  constructor
  · have arg_eq : 82 + 576 * (24163 + 65536 * k) = 37748736 * k + 13917970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13917970) = 18874368 * k + 6958985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6958985) = 28311552 * k + 10438478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10438478) = 14155776 * k + 5219239 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5219239) = 21233664 * k + 7828859 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7828859) = 31850496 * k + 11743289 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11743289) = 47775744 * k + 17614934 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17614934) = 23887872 * k + 8807467 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8807467) = 35831808 * k + 13211201 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13211201) = 53747712 * k + 19816802 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19816802) = 26873856 * k + 9908401 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9908401) = 40310784 * k + 14862602 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14862602) = 20155392 * k + 7431301 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7431301) = 30233088 * k + 11146952 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11146952) = 15116544 * k + 5573476 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5573476) = 7558272 * k + 2786738 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2786738) = 3779136 * k + 1393369 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1393369) = 5668704 * k + 2090054 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2090054) = 2834352 * k + 1045027 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1045027) = 4251528 * k + 1567541 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1567541) = 6377292 * k + 2351312 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2351312) = 3188646 * k + 1175656 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1175656) = 1594323 * k + 587828 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (24163 + 65536 * k)) - 1 = 339738624 * k + 125261729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 125261729) = 509607936 * k + 187892594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 187892594) = 254803968 * k + 93946297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 93946297) = 382205952 * k + 140919446 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 140919446) = 191102976 * k + 70459723 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 70459723) = 286654464 * k + 105689585 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 105689585) = 429981696 * k + 158534378 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 158534378) = 214990848 * k + 79267189 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 79267189) = 322486272 * k + 118900784 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 118900784) = 161243136 * k + 59450392 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 59450392) = 80621568 * k + 29725196 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29725196) = 40310784 * k + 14862598 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14862598) = 20155392 * k + 7431299 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7431299) = 30233088 * k + 11146949 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11146949) = 45349632 * k + 16720424 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16720424) = 22674816 * k + 8360212 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8360212) = 11337408 * k + 4180106 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4180106) = 5668704 * k + 2090053 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2090053) = 8503056 * k + 3135080 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3135080) = 4251528 * k + 1567540 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1567540) = 2125764 * k + 783770 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 783770) = 1062882 * k + 391885 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 391885) = 1594323 * k + 587828 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_24270 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (24270 + 65536 * k)) = 4782969 * k + 1771292 ∧
    shortcutStep^[22] (9 * (82 + 576 * (24270 + 65536 * k)) - 1) = 4782969 * k + 1771292 := by
  constructor
  · have arg_eq : 82 + 576 * (24270 + 65536 * k) = 37748736 * k + 13979602 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13979602) = 18874368 * k + 6989801 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6989801) = 28311552 * k + 10484702 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10484702) = 14155776 * k + 5242351 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5242351) = 21233664 * k + 7863527 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7863527) = 31850496 * k + 11795291 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11795291) = 47775744 * k + 17692937 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17692937) = 71663616 * k + 26539406 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 26539406) = 35831808 * k + 13269703 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13269703) = 53747712 * k + 19904555 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19904555) = 80621568 * k + 29856833 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29856833) = 120932352 * k + 44785250 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 44785250) = 60466176 * k + 22392625 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 22392625) = 90699264 * k + 33588938 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 33588938) = 45349632 * k + 16794469 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 16794469) = 68024448 * k + 25191704 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 25191704) = 34012224 * k + 12595852 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12595852) = 17006112 * k + 6297926 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6297926) = 8503056 * k + 3148963 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3148963) = 12754584 * k + 4723445 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4723445) = 19131876 * k + 7085168 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7085168) = 9565938 * k + 3542584 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3542584) = 4782969 * k + 1771292 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (24270 + 65536 * k)) - 1 = 339738624 * k + 125816417 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 125816417) = 509607936 * k + 188724626 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 188724626) = 254803968 * k + 94362313 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 94362313) = 382205952 * k + 141543470 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 141543470) = 191102976 * k + 70771735 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 70771735) = 286654464 * k + 106157603 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 106157603) = 429981696 * k + 159236405 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 159236405) = 644972544 * k + 238854608 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 238854608) = 322486272 * k + 119427304 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 119427304) = 161243136 * k + 59713652 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 59713652) = 80621568 * k + 29856826 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29856826) = 40310784 * k + 14928413 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14928413) = 60466176 * k + 22392620 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 22392620) = 30233088 * k + 11196310 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11196310) = 15116544 * k + 5598155 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5598155) = 22674816 * k + 8397233 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8397233) = 34012224 * k + 12595850 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 12595850) = 17006112 * k + 6297925 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6297925) = 25509168 * k + 9446888 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 9446888) = 12754584 * k + 4723444 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4723444) = 6377292 * k + 2361722 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2361722) = 3188646 * k + 1180861 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1180861) = 4782969 * k + 1771292 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_24281 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (24281 + 65536 * k)) = 1594323 * k + 590699 ∧
    shortcutStep^[22] (9 * (82 + 576 * (24281 + 65536 * k)) - 1) = 1594323 * k + 590699 := by
  constructor
  · have arg_eq : 82 + 576 * (24281 + 65536 * k) = 37748736 * k + 13985938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13985938) = 18874368 * k + 6992969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6992969) = 28311552 * k + 10489454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10489454) = 14155776 * k + 5244727 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5244727) = 21233664 * k + 7867091 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7867091) = 31850496 * k + 11800637 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11800637) = 47775744 * k + 17700956 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 17700956) = 23887872 * k + 8850478 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 8850478) = 11943936 * k + 4425239 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4425239) = 17915904 * k + 6637859 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6637859) = 26873856 * k + 9956789 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9956789) = 40310784 * k + 14935184 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14935184) = 20155392 * k + 7467592 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7467592) = 10077696 * k + 3733796 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3733796) = 5038848 * k + 1866898 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1866898) = 2519424 * k + 933449 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 933449) = 3779136 * k + 1400174 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1400174) = 1889568 * k + 700087 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 700087) = 2834352 * k + 1050131 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1050131) = 4251528 * k + 1575197 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1575197) = 6377292 * k + 2362796 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2362796) = 3188646 * k + 1181398 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1181398) = 1594323 * k + 590699 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (24281 + 65536 * k)) - 1 = 339738624 * k + 125873441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 125873441) = 509607936 * k + 188810162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 188810162) = 254803968 * k + 94405081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 94405081) = 382205952 * k + 141607622 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 141607622) = 191102976 * k + 70803811 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 70803811) = 286654464 * k + 106205717 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 106205717) = 429981696 * k + 159308576 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 159308576) = 214990848 * k + 79654288 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 79654288) = 107495424 * k + 39827144 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 39827144) = 53747712 * k + 19913572 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19913572) = 26873856 * k + 9956786 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9956786) = 13436928 * k + 4978393 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4978393) = 20155392 * k + 7467590 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7467590) = 10077696 * k + 3733795 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3733795) = 15116544 * k + 5600693 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5600693) = 22674816 * k + 8401040 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8401040) = 11337408 * k + 4200520 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4200520) = 5668704 * k + 2100260 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2100260) = 2834352 * k + 1050130 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1050130) = 1417176 * k + 525065 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 525065) = 2125764 * k + 787598 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 787598) = 1062882 * k + 393799 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 393799) = 1594323 * k + 590699 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22G
