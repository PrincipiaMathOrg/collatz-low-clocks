import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, A: new classes mod 65536

lean-e, 2026-12-16. Shard A of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22A

open CollatzConjecture.QBDirectMeeting

theorem meet22_284 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (284 + 65536 * k)) = 4782969 * k + 20738 ∧
    shortcutStep^[22] (9 * (82 + 576 * (284 + 65536 * k)) - 1) = 4782969 * k + 20738 := by
  constructor
  · have arg_eq : 82 + 576 * (284 + 65536 * k) = 37748736 * k + 163666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 163666) = 18874368 * k + 81833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 81833) = 28311552 * k + 122750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 122750) = 14155776 * k + 61375 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 61375) = 21233664 * k + 92063 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 92063) = 31850496 * k + 138095 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 138095) = 47775744 * k + 207143 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 207143) = 71663616 * k + 310715 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 310715) = 107495424 * k + 466073 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 466073) = 161243136 * k + 699110 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 699110) = 80621568 * k + 349555 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 349555) = 120932352 * k + 524333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 524333) = 181398528 * k + 786500 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 786500) = 90699264 * k + 393250 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 393250) = 45349632 * k + 196625 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 196625) = 68024448 * k + 294938 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 294938) = 34012224 * k + 147469 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 147469) = 51018336 * k + 221204 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 221204) = 25509168 * k + 110602 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 110602) = 12754584 * k + 55301 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 55301) = 19131876 * k + 82952 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 82952) = 9565938 * k + 41476 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 41476) = 4782969 * k + 20738 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (284 + 65536 * k)) - 1 = 339738624 * k + 1472993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 1472993) = 509607936 * k + 2209490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 2209490) = 254803968 * k + 1104745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 1104745) = 382205952 * k + 1657118 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 1657118) = 191102976 * k + 828559 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 828559) = 286654464 * k + 1242839 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 1242839) = 429981696 * k + 1864259 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 1864259) = 644972544 * k + 2796389 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 2796389) = 967458816 * k + 4194584 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 4194584) = 483729408 * k + 2097292 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 2097292) = 241864704 * k + 1048646 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 1048646) = 120932352 * k + 524323 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 524323) = 181398528 * k + 786485 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 786485) = 272097792 * k + 1179728 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 1179728) = 136048896 * k + 589864 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 589864) = 68024448 * k + 294932 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 294932) = 34012224 * k + 147466 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 147466) = 17006112 * k + 73733 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 73733) = 25509168 * k + 110600 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 110600) = 12754584 * k + 55300 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 55300) = 6377292 * k + 27650 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 27650) = 3188646 * k + 13825 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 13825) = 4782969 * k + 20738 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_494 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (494 + 65536 * k)) = 4782969 * k + 36065 ∧
    shortcutStep^[22] (9 * (82 + 576 * (494 + 65536 * k)) - 1) = 4782969 * k + 36065 := by
  constructor
  · have arg_eq : 82 + 576 * (494 + 65536 * k) = 37748736 * k + 284626 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 284626) = 18874368 * k + 142313 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 142313) = 28311552 * k + 213470 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 213470) = 14155776 * k + 106735 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 106735) = 21233664 * k + 160103 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 160103) = 31850496 * k + 240155 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 240155) = 47775744 * k + 360233 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 360233) = 71663616 * k + 540350 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 540350) = 35831808 * k + 270175 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 270175) = 53747712 * k + 405263 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 405263) = 80621568 * k + 607895 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 607895) = 120932352 * k + 911843 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 911843) = 181398528 * k + 1367765 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 1367765) = 272097792 * k + 2051648 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 2051648) = 136048896 * k + 1025824 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 1025824) = 68024448 * k + 512912 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 512912) = 34012224 * k + 256456 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 256456) = 17006112 * k + 128228 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 128228) = 8503056 * k + 64114 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 64114) = 4251528 * k + 32057 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 32057) = 6377292 * k + 48086 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 48086) = 3188646 * k + 24043 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 24043) = 4782969 * k + 36065 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (494 + 65536 * k)) - 1 = 339738624 * k + 2561633 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 2561633) = 509607936 * k + 3842450 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 3842450) = 254803968 * k + 1921225 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 1921225) = 382205952 * k + 2881838 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 2881838) = 191102976 * k + 1440919 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 1440919) = 286654464 * k + 2161379 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 2161379) = 429981696 * k + 3242069 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 3242069) = 644972544 * k + 4863104 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 4863104) = 322486272 * k + 2431552 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 2431552) = 161243136 * k + 1215776 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 1215776) = 80621568 * k + 607888 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 607888) = 40310784 * k + 303944 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 303944) = 20155392 * k + 151972 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 151972) = 10077696 * k + 75986 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 75986) = 5038848 * k + 37993 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 37993) = 7558272 * k + 56990 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 56990) = 3779136 * k + 28495 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 28495) = 5668704 * k + 42743 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 42743) = 8503056 * k + 64115 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 64115) = 12754584 * k + 96173 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 96173) = 19131876 * k + 144260 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 144260) = 9565938 * k + 72130 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 72130) = 4782969 * k + 36065 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_525 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (525 + 65536 * k)) = 531441 * k + 4259 ∧
    shortcutStep^[22] (9 * (82 + 576 * (525 + 65536 * k)) - 1) = 531441 * k + 4259 := by
  constructor
  · have arg_eq : 82 + 576 * (525 + 65536 * k) = 37748736 * k + 302482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 302482) = 18874368 * k + 151241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 151241) = 28311552 * k + 226862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 226862) = 14155776 * k + 113431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 113431) = 21233664 * k + 170147 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 170147) = 31850496 * k + 255221 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 255221) = 47775744 * k + 382832 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 382832) = 23887872 * k + 191416 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 191416) = 11943936 * k + 95708 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 95708) = 5971968 * k + 47854 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 47854) = 2985984 * k + 23927 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 23927) = 4478976 * k + 35891 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 35891) = 6718464 * k + 53837 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 53837) = 10077696 * k + 80756 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 80756) = 5038848 * k + 40378 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 40378) = 2519424 * k + 20189 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 20189) = 3779136 * k + 30284 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 30284) = 1889568 * k + 15142 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 15142) = 944784 * k + 7571 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 7571) = 1417176 * k + 11357 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 11357) = 2125764 * k + 17036 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 17036) = 1062882 * k + 8518 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 8518) = 531441 * k + 4259 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (525 + 65536 * k)) - 1 = 339738624 * k + 2722337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 2722337) = 509607936 * k + 4083506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 4083506) = 254803968 * k + 2041753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 2041753) = 382205952 * k + 3062630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 3062630) = 191102976 * k + 1531315 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 1531315) = 286654464 * k + 2296973 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 2296973) = 429981696 * k + 3445460 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 3445460) = 214990848 * k + 1722730 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 1722730) = 107495424 * k + 861365 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 861365) = 161243136 * k + 1292048 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 1292048) = 80621568 * k + 646024 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 646024) = 40310784 * k + 323012 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 323012) = 20155392 * k + 161506 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 161506) = 10077696 * k + 80753 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 80753) = 15116544 * k + 121130 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 121130) = 7558272 * k + 60565 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 60565) = 11337408 * k + 90848 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 90848) = 5668704 * k + 45424 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 45424) = 2834352 * k + 22712 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 22712) = 1417176 * k + 11356 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 11356) = 708588 * k + 5678 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 5678) = 354294 * k + 2839 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 2839) = 531441 * k + 4259 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_620 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (620 + 65536 * k)) = 4782969 * k + 45260 ∧
    shortcutStep^[22] (9 * (82 + 576 * (620 + 65536 * k)) - 1) = 4782969 * k + 45260 := by
  constructor
  · have arg_eq : 82 + 576 * (620 + 65536 * k) = 37748736 * k + 357202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 357202) = 18874368 * k + 178601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 178601) = 28311552 * k + 267902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 267902) = 14155776 * k + 133951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 133951) = 21233664 * k + 200927 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 200927) = 31850496 * k + 301391 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 301391) = 47775744 * k + 452087 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 452087) = 71663616 * k + 678131 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 678131) = 107495424 * k + 1017197 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 1017197) = 161243136 * k + 1525796 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 1525796) = 80621568 * k + 762898 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 762898) = 40310784 * k + 381449 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 381449) = 60466176 * k + 572174 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 572174) = 30233088 * k + 286087 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 286087) = 45349632 * k + 429131 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 429131) = 68024448 * k + 643697 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 643697) = 102036672 * k + 965546 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 965546) = 51018336 * k + 482773 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 482773) = 76527504 * k + 724160 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 724160) = 38263752 * k + 362080 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 362080) = 19131876 * k + 181040 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 181040) = 9565938 * k + 90520 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 90520) = 4782969 * k + 45260 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (620 + 65536 * k)) - 1 = 339738624 * k + 3214817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 3214817) = 509607936 * k + 4822226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 4822226) = 254803968 * k + 2411113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 2411113) = 382205952 * k + 3616670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 3616670) = 191102976 * k + 1808335 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 1808335) = 286654464 * k + 2712503 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 2712503) = 429981696 * k + 4068755 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 4068755) = 644972544 * k + 6103133 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 6103133) = 967458816 * k + 9154700 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 9154700) = 483729408 * k + 4577350 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 4577350) = 241864704 * k + 2288675 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 2288675) = 362797056 * k + 3433013 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 3433013) = 544195584 * k + 5149520 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 5149520) = 272097792 * k + 2574760 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 2574760) = 136048896 * k + 1287380 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 1287380) = 68024448 * k + 643690 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 643690) = 34012224 * k + 321845 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 321845) = 51018336 * k + 482768 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 482768) = 25509168 * k + 241384 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 241384) = 12754584 * k + 120692 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 120692) = 6377292 * k + 60346 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 60346) = 3188646 * k + 30173 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 30173) = 4782969 * k + 45260 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_745 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (745 + 65536 * k)) = 1594323 * k + 18128 ∧
    shortcutStep^[22] (9 * (82 + 576 * (745 + 65536 * k)) - 1) = 1594323 * k + 18128 := by
  constructor
  · have arg_eq : 82 + 576 * (745 + 65536 * k) = 37748736 * k + 429202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 429202) = 18874368 * k + 214601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 214601) = 28311552 * k + 321902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 321902) = 14155776 * k + 160951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 160951) = 21233664 * k + 241427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 241427) = 31850496 * k + 362141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 362141) = 47775744 * k + 543212 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 543212) = 23887872 * k + 271606 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 271606) = 11943936 * k + 135803 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 135803) = 17915904 * k + 203705 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 203705) = 26873856 * k + 305558 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 305558) = 13436928 * k + 152779 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 152779) = 20155392 * k + 229169 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 229169) = 30233088 * k + 343754 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 343754) = 15116544 * k + 171877 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 171877) = 22674816 * k + 257816 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 257816) = 11337408 * k + 128908 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 128908) = 5668704 * k + 64454 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 64454) = 2834352 * k + 32227 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 32227) = 4251528 * k + 48341 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 48341) = 6377292 * k + 72512 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 72512) = 3188646 * k + 36256 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 36256) = 1594323 * k + 18128 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (745 + 65536 * k)) - 1 = 339738624 * k + 3862817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 3862817) = 509607936 * k + 5794226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 5794226) = 254803968 * k + 2897113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 2897113) = 382205952 * k + 4345670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 4345670) = 191102976 * k + 2172835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 2172835) = 286654464 * k + 3259253 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 3259253) = 429981696 * k + 4888880 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 4888880) = 214990848 * k + 2444440 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 2444440) = 107495424 * k + 1222220 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 1222220) = 53747712 * k + 611110 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 611110) = 26873856 * k + 305555 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 305555) = 40310784 * k + 458333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 458333) = 60466176 * k + 687500 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 687500) = 30233088 * k + 343750 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 343750) = 15116544 * k + 171875 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 171875) = 22674816 * k + 257813 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 257813) = 34012224 * k + 386720 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 386720) = 17006112 * k + 193360 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 193360) = 8503056 * k + 96680 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 96680) = 4251528 * k + 48340 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 48340) = 2125764 * k + 24170 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 24170) = 1062882 * k + 12085 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 12085) = 1594323 * k + 18128 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_787 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (787 + 65536 * k)) = 4782969 * k + 57449 ∧
    shortcutStep^[22] (9 * (82 + 576 * (787 + 65536 * k)) - 1) = 4782969 * k + 57449 := by
  constructor
  · have arg_eq : 82 + 576 * (787 + 65536 * k) = 37748736 * k + 453394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 453394) = 18874368 * k + 226697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 226697) = 28311552 * k + 340046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 340046) = 14155776 * k + 170023 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 170023) = 21233664 * k + 255035 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 255035) = 31850496 * k + 382553 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 382553) = 47775744 * k + 573830 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 573830) = 23887872 * k + 286915 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 286915) = 35831808 * k + 430373 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 430373) = 53747712 * k + 645560 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 645560) = 26873856 * k + 322780 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 322780) = 13436928 * k + 161390 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 161390) = 6718464 * k + 80695 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 80695) = 10077696 * k + 121043 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 121043) = 15116544 * k + 181565 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 181565) = 22674816 * k + 272348 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 272348) = 11337408 * k + 136174 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 136174) = 5668704 * k + 68087 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 68087) = 8503056 * k + 102131 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 102131) = 12754584 * k + 153197 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 153197) = 19131876 * k + 229796 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 229796) = 9565938 * k + 114898 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 114898) = 4782969 * k + 57449 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (787 + 65536 * k)) - 1 = 339738624 * k + 4080545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 4080545) = 509607936 * k + 6120818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 6120818) = 254803968 * k + 3060409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 3060409) = 382205952 * k + 4590614 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 4590614) = 191102976 * k + 2295307 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 2295307) = 286654464 * k + 3442961 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 3442961) = 429981696 * k + 5164442 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 5164442) = 214990848 * k + 2582221 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 2582221) = 322486272 * k + 3873332 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 3873332) = 161243136 * k + 1936666 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 1936666) = 80621568 * k + 968333 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 968333) = 120932352 * k + 1452500 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 1452500) = 60466176 * k + 726250 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 726250) = 30233088 * k + 363125 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 363125) = 45349632 * k + 544688 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 544688) = 22674816 * k + 272344 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 272344) = 11337408 * k + 136172 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 136172) = 5668704 * k + 68086 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 68086) = 2834352 * k + 34043 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 34043) = 4251528 * k + 51065 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 51065) = 6377292 * k + 76598 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 76598) = 3188646 * k + 38299 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 38299) = 4782969 * k + 57449 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_860 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (860 + 65536 * k)) = 14348907 * k + 188327 ∧
    shortcutStep^[22] (9 * (82 + 576 * (860 + 65536 * k)) - 1) = 14348907 * k + 188327 := by
  constructor
  · have arg_eq : 82 + 576 * (860 + 65536 * k) = 37748736 * k + 495442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 495442) = 18874368 * k + 247721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 247721) = 28311552 * k + 371582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 371582) = 14155776 * k + 185791 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 185791) = 21233664 * k + 278687 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 278687) = 31850496 * k + 418031 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 418031) = 47775744 * k + 627047 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 627047) = 71663616 * k + 940571 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 940571) = 107495424 * k + 1410857 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 1410857) = 161243136 * k + 2116286 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 2116286) = 80621568 * k + 1058143 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1058143) = 120932352 * k + 1587215 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 1587215) = 181398528 * k + 2380823 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 2380823) = 272097792 * k + 3571235 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 3571235) = 408146688 * k + 5356853 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 5356853) = 612220032 * k + 8035280 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (612220032 * k + 8035280) = 306110016 * k + 4017640 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (306110016 * k + 4017640) = 153055008 * k + 2008820 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 2008820) = 76527504 * k + 1004410 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 1004410) = 38263752 * k + 502205 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 502205) = 57395628 * k + 753308 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 753308) = 28697814 * k + 376654 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 376654) = 14348907 * k + 188327 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (860 + 65536 * k)) - 1 = 339738624 * k + 4458977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 4458977) = 509607936 * k + 6688466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 6688466) = 254803968 * k + 3344233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 3344233) = 382205952 * k + 5016350 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 5016350) = 191102976 * k + 2508175 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 2508175) = 286654464 * k + 3762263 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 3762263) = 429981696 * k + 5643395 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 5643395) = 644972544 * k + 8465093 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 8465093) = 967458816 * k + 12697640 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 12697640) = 483729408 * k + 6348820 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 6348820) = 241864704 * k + 3174410 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 3174410) = 120932352 * k + 1587205 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 1587205) = 181398528 * k + 2380808 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 2380808) = 90699264 * k + 1190404 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 1190404) = 45349632 * k + 595202 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 595202) = 22674816 * k + 297601 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 297601) = 34012224 * k + 446402 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 446402) = 17006112 * k + 223201 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 223201) = 25509168 * k + 334802 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 334802) = 12754584 * k + 167401 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 167401) = 19131876 * k + 251102 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 251102) = 9565938 * k + 125551 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 125551) = 14348907 * k + 188327 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1075 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1075 + 65536 * k)) = 1594323 * k + 26156 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1075 + 65536 * k)) - 1) = 1594323 * k + 26156 := by
  constructor
  · have arg_eq : 82 + 576 * (1075 + 65536 * k) = 37748736 * k + 619282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 619282) = 18874368 * k + 309641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 309641) = 28311552 * k + 464462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 464462) = 14155776 * k + 232231 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 232231) = 21233664 * k + 348347 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 348347) = 31850496 * k + 522521 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 522521) = 47775744 * k + 783782 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 783782) = 23887872 * k + 391891 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 391891) = 35831808 * k + 587837 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 587837) = 53747712 * k + 881756 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 881756) = 26873856 * k + 440878 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 440878) = 13436928 * k + 220439 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 220439) = 20155392 * k + 330659 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 330659) = 30233088 * k + 495989 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 495989) = 45349632 * k + 743984 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 743984) = 22674816 * k + 371992 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 371992) = 11337408 * k + 185996 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 185996) = 5668704 * k + 92998 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 92998) = 2834352 * k + 46499 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 46499) = 4251528 * k + 69749 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 69749) = 6377292 * k + 104624 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 104624) = 3188646 * k + 52312 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 52312) = 1594323 * k + 26156 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1075 + 65536 * k)) - 1 = 339738624 * k + 5573537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 5573537) = 509607936 * k + 8360306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 8360306) = 254803968 * k + 4180153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 4180153) = 382205952 * k + 6270230 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 6270230) = 191102976 * k + 3135115 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 3135115) = 286654464 * k + 4702673 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 4702673) = 429981696 * k + 7054010 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 7054010) = 214990848 * k + 3527005 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 3527005) = 322486272 * k + 5290508 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 5290508) = 161243136 * k + 2645254 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 2645254) = 80621568 * k + 1322627 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1322627) = 120932352 * k + 1983941 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 1983941) = 181398528 * k + 2975912 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 2975912) = 90699264 * k + 1487956 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 1487956) = 45349632 * k + 743978 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 743978) = 22674816 * k + 371989 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 371989) = 34012224 * k + 557984 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 557984) = 17006112 * k + 278992 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 278992) = 8503056 * k + 139496 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 139496) = 4251528 * k + 69748 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 69748) = 2125764 * k + 34874 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 34874) = 1062882 * k + 17437 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 17437) = 1594323 * k + 26156 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1171 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1171 + 65536 * k)) = 4782969 * k + 85475 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1171 + 65536 * k)) - 1) = 4782969 * k + 85475 := by
  constructor
  · have arg_eq : 82 + 576 * (1171 + 65536 * k) = 37748736 * k + 674578 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 674578) = 18874368 * k + 337289 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 337289) = 28311552 * k + 505934 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 505934) = 14155776 * k + 252967 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 252967) = 21233664 * k + 379451 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 379451) = 31850496 * k + 569177 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 569177) = 47775744 * k + 853766 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 853766) = 23887872 * k + 426883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 426883) = 35831808 * k + 640325 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 640325) = 53747712 * k + 960488 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 960488) = 26873856 * k + 480244 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 480244) = 13436928 * k + 240122 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 240122) = 6718464 * k + 120061 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 120061) = 10077696 * k + 180092 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 180092) = 5038848 * k + 90046 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 90046) = 2519424 * k + 45023 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 45023) = 3779136 * k + 67535 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 67535) = 5668704 * k + 101303 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 101303) = 8503056 * k + 151955 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 151955) = 12754584 * k + 227933 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 227933) = 19131876 * k + 341900 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 341900) = 9565938 * k + 170950 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 170950) = 4782969 * k + 85475 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1171 + 65536 * k)) - 1 = 339738624 * k + 6071201 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 6071201) = 509607936 * k + 9106802 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 9106802) = 254803968 * k + 4553401 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 4553401) = 382205952 * k + 6830102 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 6830102) = 191102976 * k + 3415051 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 3415051) = 286654464 * k + 5122577 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 5122577) = 429981696 * k + 7683866 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 7683866) = 214990848 * k + 3841933 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 3841933) = 322486272 * k + 5762900 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 5762900) = 161243136 * k + 2881450 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 2881450) = 80621568 * k + 1440725 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1440725) = 120932352 * k + 2161088 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 2161088) = 60466176 * k + 1080544 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1080544) = 30233088 * k + 540272 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 540272) = 15116544 * k + 270136 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 270136) = 7558272 * k + 135068 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 135068) = 3779136 * k + 67534 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 67534) = 1889568 * k + 33767 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 33767) = 2834352 * k + 50651 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 50651) = 4251528 * k + 75977 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 75977) = 6377292 * k + 113966 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 113966) = 3188646 * k + 56983 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 56983) = 4782969 * k + 85475 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1313 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1313 + 65536 * k)) = 531441 * k + 10649 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1313 + 65536 * k)) - 1) = 531441 * k + 10649 := by
  constructor
  · have arg_eq : 82 + 576 * (1313 + 65536 * k) = 37748736 * k + 756370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 756370) = 18874368 * k + 378185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 378185) = 28311552 * k + 567278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 567278) = 14155776 * k + 283639 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 283639) = 21233664 * k + 425459 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 425459) = 31850496 * k + 638189 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 638189) = 47775744 * k + 957284 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 957284) = 23887872 * k + 478642 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 478642) = 11943936 * k + 239321 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 239321) = 17915904 * k + 358982 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 358982) = 8957952 * k + 179491 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 179491) = 13436928 * k + 269237 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 269237) = 20155392 * k + 403856 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 403856) = 10077696 * k + 201928 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 201928) = 5038848 * k + 100964 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 100964) = 2519424 * k + 50482 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 50482) = 1259712 * k + 25241 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 25241) = 1889568 * k + 37862 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 37862) = 944784 * k + 18931 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 18931) = 1417176 * k + 28397 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 28397) = 2125764 * k + 42596 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 42596) = 1062882 * k + 21298 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 21298) = 531441 * k + 10649 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1313 + 65536 * k)) - 1 = 339738624 * k + 6807329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 6807329) = 509607936 * k + 10210994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 10210994) = 254803968 * k + 5105497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 5105497) = 382205952 * k + 7658246 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 7658246) = 191102976 * k + 3829123 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 3829123) = 286654464 * k + 5743685 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 5743685) = 429981696 * k + 8615528 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 8615528) = 214990848 * k + 4307764 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 4307764) = 107495424 * k + 2153882 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 2153882) = 53747712 * k + 1076941 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 1076941) = 80621568 * k + 1615412 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1615412) = 40310784 * k + 807706 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 807706) = 20155392 * k + 403853 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 403853) = 30233088 * k + 605780 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 605780) = 15116544 * k + 302890 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 302890) = 7558272 * k + 151445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 151445) = 11337408 * k + 227168 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 227168) = 5668704 * k + 113584 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 113584) = 2834352 * k + 56792 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 56792) = 1417176 * k + 28396 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 28396) = 708588 * k + 14198 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 14198) = 354294 * k + 7099 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 7099) = 531441 * k + 10649 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1539 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1539 + 65536 * k)) = 4782969 * k + 112331 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1539 + 65536 * k)) - 1) = 4782969 * k + 112331 := by
  constructor
  · have arg_eq : 82 + 576 * (1539 + 65536 * k) = 37748736 * k + 886546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 886546) = 18874368 * k + 443273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 443273) = 28311552 * k + 664910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 664910) = 14155776 * k + 332455 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 332455) = 21233664 * k + 498683 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 498683) = 31850496 * k + 748025 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 748025) = 47775744 * k + 1122038 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 1122038) = 23887872 * k + 561019 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 561019) = 35831808 * k + 841529 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 841529) = 53747712 * k + 1262294 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 1262294) = 26873856 * k + 631147 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 631147) = 40310784 * k + 946721 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 946721) = 60466176 * k + 1420082 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1420082) = 30233088 * k + 710041 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 710041) = 45349632 * k + 1065062 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 1065062) = 22674816 * k + 532531 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 532531) = 34012224 * k + 798797 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 798797) = 51018336 * k + 1198196 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 1198196) = 25509168 * k + 599098 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 599098) = 12754584 * k + 299549 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 299549) = 19131876 * k + 449324 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 449324) = 9565938 * k + 224662 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 224662) = 4782969 * k + 112331 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1539 + 65536 * k)) - 1 = 339738624 * k + 7978913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 7978913) = 509607936 * k + 11968370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 11968370) = 254803968 * k + 5984185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 5984185) = 382205952 * k + 8976278 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 8976278) = 191102976 * k + 4488139 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 4488139) = 286654464 * k + 6732209 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 6732209) = 429981696 * k + 10098314 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 10098314) = 214990848 * k + 5049157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 5049157) = 322486272 * k + 7573736 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 7573736) = 161243136 * k + 3786868 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 3786868) = 80621568 * k + 1893434 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 1893434) = 40310784 * k + 946717 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 946717) = 60466176 * k + 1420076 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1420076) = 30233088 * k + 710038 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 710038) = 15116544 * k + 355019 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 355019) = 22674816 * k + 532529 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 532529) = 34012224 * k + 798794 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 798794) = 17006112 * k + 399397 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 399397) = 25509168 * k + 599096 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 599096) = 12754584 * k + 299548 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 299548) = 6377292 * k + 149774 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 149774) = 3188646 * k + 74887 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 74887) = 4782969 * k + 112331 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1575 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1575 + 65536 * k)) = 4782969 * k + 114959 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1575 + 65536 * k)) - 1) = 4782969 * k + 114959 := by
  constructor
  · have arg_eq : 82 + 576 * (1575 + 65536 * k) = 37748736 * k + 907282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 907282) = 18874368 * k + 453641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 453641) = 28311552 * k + 680462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 680462) = 14155776 * k + 340231 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 340231) = 21233664 * k + 510347 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 510347) = 31850496 * k + 765521 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 765521) = 47775744 * k + 1148282 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 1148282) = 23887872 * k + 574141 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 574141) = 35831808 * k + 861212 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 861212) = 17915904 * k + 430606 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 430606) = 8957952 * k + 215303 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 215303) = 13436928 * k + 322955 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 322955) = 20155392 * k + 484433 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 484433) = 30233088 * k + 726650 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 726650) = 15116544 * k + 363325 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 363325) = 22674816 * k + 544988 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 544988) = 11337408 * k + 272494 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 272494) = 5668704 * k + 136247 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 136247) = 8503056 * k + 204371 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 204371) = 12754584 * k + 306557 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 306557) = 19131876 * k + 459836 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 459836) = 9565938 * k + 229918 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 229918) = 4782969 * k + 114959 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1575 + 65536 * k)) - 1 = 339738624 * k + 8165537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 8165537) = 509607936 * k + 12248306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 12248306) = 254803968 * k + 6124153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 6124153) = 382205952 * k + 9186230 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 9186230) = 191102976 * k + 4593115 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 4593115) = 286654464 * k + 6889673 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 6889673) = 429981696 * k + 10334510 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 10334510) = 214990848 * k + 5167255 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 5167255) = 322486272 * k + 7750883 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 7750883) = 483729408 * k + 11626325 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 11626325) = 725594112 * k + 17439488 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 17439488) = 362797056 * k + 8719744 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 8719744) = 181398528 * k + 4359872 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 4359872) = 90699264 * k + 2179936 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 2179936) = 45349632 * k + 1089968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 1089968) = 22674816 * k + 544984 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 544984) = 11337408 * k + 272492 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 272492) = 5668704 * k + 136246 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 136246) = 2834352 * k + 68123 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 68123) = 4251528 * k + 102185 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 102185) = 6377292 * k + 153278 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 153278) = 3188646 * k + 76639 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 76639) = 4782969 * k + 114959 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_1994 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (1994 + 65536 * k)) = 4782969 * k + 145538 ∧
    shortcutStep^[22] (9 * (82 + 576 * (1994 + 65536 * k)) - 1) = 4782969 * k + 145538 := by
  constructor
  · have arg_eq : 82 + 576 * (1994 + 65536 * k) = 37748736 * k + 1148626 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 1148626) = 18874368 * k + 574313 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 574313) = 28311552 * k + 861470 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 861470) = 14155776 * k + 430735 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 430735) = 21233664 * k + 646103 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 646103) = 31850496 * k + 969155 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 969155) = 47775744 * k + 1453733 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 1453733) = 71663616 * k + 2180600 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 2180600) = 35831808 * k + 1090300 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 1090300) = 17915904 * k + 545150 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 545150) = 8957952 * k + 272575 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 272575) = 13436928 * k + 408863 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 408863) = 20155392 * k + 613295 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 613295) = 30233088 * k + 919943 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 919943) = 45349632 * k + 1379915 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 1379915) = 68024448 * k + 2069873 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 2069873) = 102036672 * k + 3104810 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 3104810) = 51018336 * k + 1552405 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 1552405) = 76527504 * k + 2328608 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 2328608) = 38263752 * k + 1164304 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 1164304) = 19131876 * k + 582152 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 582152) = 9565938 * k + 291076 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 291076) = 4782969 * k + 145538 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (1994 + 65536 * k)) - 1 = 339738624 * k + 10337633 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 10337633) = 509607936 * k + 15506450 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 15506450) = 254803968 * k + 7753225 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 7753225) = 382205952 * k + 11629838 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 11629838) = 191102976 * k + 5814919 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 5814919) = 286654464 * k + 8722379 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 8722379) = 429981696 * k + 13083569 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 13083569) = 644972544 * k + 19625354 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 19625354) = 322486272 * k + 9812677 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 9812677) = 483729408 * k + 14719016 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 14719016) = 241864704 * k + 7359508 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 7359508) = 120932352 * k + 3679754 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 3679754) = 60466176 * k + 1839877 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 1839877) = 90699264 * k + 2759816 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 2759816) = 45349632 * k + 1379908 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 1379908) = 22674816 * k + 689954 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 689954) = 11337408 * k + 344977 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 344977) = 17006112 * k + 517466 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 517466) = 8503056 * k + 258733 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 258733) = 12754584 * k + 388100 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 388100) = 6377292 * k + 194050 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 194050) = 3188646 * k + 97025 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 97025) = 4782969 * k + 145538 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3025 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3025 + 65536 * k)) = 1594323 * k + 73595 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3025 + 65536 * k)) - 1) = 1594323 * k + 73595 := by
  constructor
  · have arg_eq : 82 + 576 * (3025 + 65536 * k) = 37748736 * k + 1742482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 1742482) = 18874368 * k + 871241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 871241) = 28311552 * k + 1306862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1306862) = 14155776 * k + 653431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 653431) = 21233664 * k + 980147 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 980147) = 31850496 * k + 1470221 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1470221) = 47775744 * k + 2205332 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2205332) = 23887872 * k + 1102666 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1102666) = 11943936 * k + 551333 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 551333) = 17915904 * k + 827000 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 827000) = 8957952 * k + 413500 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 413500) = 4478976 * k + 206750 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 206750) = 2239488 * k + 103375 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 103375) = 3359232 * k + 155063 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 155063) = 5038848 * k + 232595 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 232595) = 7558272 * k + 348893 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 348893) = 11337408 * k + 523340 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 523340) = 5668704 * k + 261670 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 261670) = 2834352 * k + 130835 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 130835) = 4251528 * k + 196253 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 196253) = 6377292 * k + 294380 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 294380) = 3188646 * k + 147190 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 147190) = 1594323 * k + 73595 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3025 + 65536 * k)) - 1 = 339738624 * k + 15682337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 15682337) = 509607936 * k + 23523506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 23523506) = 254803968 * k + 11761753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 11761753) = 382205952 * k + 17642630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 17642630) = 191102976 * k + 8821315 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 8821315) = 286654464 * k + 13231973 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 13231973) = 429981696 * k + 19847960 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 19847960) = 214990848 * k + 9923980 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 9923980) = 107495424 * k + 4961990 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 4961990) = 53747712 * k + 2480995 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2480995) = 80621568 * k + 3721493 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 3721493) = 120932352 * k + 5582240 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 5582240) = 60466176 * k + 2791120 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 2791120) = 30233088 * k + 1395560 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 1395560) = 15116544 * k + 697780 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 697780) = 7558272 * k + 348890 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 348890) = 3779136 * k + 174445 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 174445) = 5668704 * k + 261668 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 261668) = 2834352 * k + 130834 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 130834) = 1417176 * k + 65417 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 65417) = 2125764 * k + 98126 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 98126) = 1062882 * k + 49063 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 49063) = 1594323 * k + 73595 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_3081 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (3081 + 65536 * k)) = 531441 * k + 24986 ∧
    shortcutStep^[22] (9 * (82 + 576 * (3081 + 65536 * k)) - 1) = 531441 * k + 24986 := by
  constructor
  · have arg_eq : 82 + 576 * (3081 + 65536 * k) = 37748736 * k + 1774738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 1774738) = 18874368 * k + 887369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 887369) = 28311552 * k + 1331054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 1331054) = 14155776 * k + 665527 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 665527) = 21233664 * k + 998291 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 998291) = 31850496 * k + 1497437 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 1497437) = 47775744 * k + 2246156 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 2246156) = 23887872 * k + 1123078 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 1123078) = 11943936 * k + 561539 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 561539) = 17915904 * k + 842309 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 842309) = 26873856 * k + 1263464 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1263464) = 13436928 * k + 631732 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 631732) = 6718464 * k + 315866 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 315866) = 3359232 * k + 157933 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 157933) = 5038848 * k + 236900 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 236900) = 2519424 * k + 118450 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 118450) = 1259712 * k + 59225 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 59225) = 1889568 * k + 88838 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 88838) = 944784 * k + 44419 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 44419) = 1417176 * k + 66629 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 66629) = 2125764 * k + 99944 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 99944) = 1062882 * k + 49972 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 49972) = 531441 * k + 24986 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (3081 + 65536 * k)) - 1 = 339738624 * k + 15972641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 15972641) = 509607936 * k + 23958962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 23958962) = 254803968 * k + 11979481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 11979481) = 382205952 * k + 17969222 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 17969222) = 191102976 * k + 8984611 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 8984611) = 286654464 * k + 13476917 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 13476917) = 429981696 * k + 20215376 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 20215376) = 214990848 * k + 10107688 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 10107688) = 107495424 * k + 5053844 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 5053844) = 53747712 * k + 2526922 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 2526922) = 26873856 * k + 1263461 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 1263461) = 40310784 * k + 1895192 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 1895192) = 20155392 * k + 947596 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 947596) = 10077696 * k + 473798 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 473798) = 5038848 * k + 236899 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 236899) = 7558272 * k + 355349 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 355349) = 11337408 * k + 533024 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 533024) = 5668704 * k + 266512 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 266512) = 2834352 * k + 133256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 133256) = 1417176 * k + 66628 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 66628) = 708588 * k + 33314 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 33314) = 354294 * k + 16657 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 16657) = 531441 * k + 24986 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22A
