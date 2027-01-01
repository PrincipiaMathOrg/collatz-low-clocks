import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, E: new classes mod 65536

lean-e, 2026-12-16. Shard E of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22E

open CollatzConjecture.QBDirectMeeting

theorem meet22_14363 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (14363 + 65536 * k)) = 4782969 * k + 1048256 ∧
    shortcutStep^[22] (9 * (82 + 576 * (14363 + 65536 * k)) - 1) = 4782969 * k + 1048256 := by
  constructor
  · have arg_eq : 82 + 576 * (14363 + 65536 * k) = 37748736 * k + 8273170 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8273170) = 18874368 * k + 4136585 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4136585) = 28311552 * k + 6204878 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6204878) = 14155776 * k + 3102439 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3102439) = 21233664 * k + 4653659 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4653659) = 31850496 * k + 6980489 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6980489) = 47775744 * k + 10470734 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 10470734) = 23887872 * k + 5235367 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 5235367) = 35831808 * k + 7853051 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 7853051) = 53747712 * k + 11779577 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 11779577) = 80621568 * k + 17669366 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 17669366) = 40310784 * k + 8834683 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8834683) = 60466176 * k + 13252025 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 13252025) = 90699264 * k + 19878038 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 19878038) = 45349632 * k + 9939019 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 9939019) = 68024448 * k + 14908529 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 14908529) = 102036672 * k + 22362794 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 22362794) = 51018336 * k + 11181397 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 11181397) = 76527504 * k + 16772096 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 16772096) = 38263752 * k + 8386048 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 8386048) = 19131876 * k + 4193024 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4193024) = 9565938 * k + 2096512 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2096512) = 4782969 * k + 1048256 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (14363 + 65536 * k)) - 1 = 339738624 * k + 74458529 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 74458529) = 509607936 * k + 111687794 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 111687794) = 254803968 * k + 55843897 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 55843897) = 382205952 * k + 83765846 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 83765846) = 191102976 * k + 41882923 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 41882923) = 286654464 * k + 62824385 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 62824385) = 429981696 * k + 94236578 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 94236578) = 214990848 * k + 47118289 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 47118289) = 322486272 * k + 70677434 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 70677434) = 161243136 * k + 35338717 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 35338717) = 241864704 * k + 53008076 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 53008076) = 120932352 * k + 26504038 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 26504038) = 60466176 * k + 13252019 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 13252019) = 90699264 * k + 19878029 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 19878029) = 136048896 * k + 29817044 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 29817044) = 68024448 * k + 14908522 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 14908522) = 34012224 * k + 7454261 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 7454261) = 51018336 * k + 11181392 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 11181392) = 25509168 * k + 5590696 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5590696) = 12754584 * k + 2795348 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2795348) = 6377292 * k + 1397674 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1397674) = 3188646 * k + 698837 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 698837) = 4782969 * k + 1048256 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14430 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (14430 + 65536 * k)) = 4782969 * k + 1053146 ∧
    shortcutStep^[22] (9 * (82 + 576 * (14430 + 65536 * k)) - 1) = 4782969 * k + 1053146 := by
  constructor
  · have arg_eq : 82 + 576 * (14430 + 65536 * k) = 37748736 * k + 8311762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8311762) = 18874368 * k + 4155881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4155881) = 28311552 * k + 6233822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6233822) = 14155776 * k + 3116911 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3116911) = 21233664 * k + 4675367 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4675367) = 31850496 * k + 7013051 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7013051) = 47775744 * k + 10519577 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 10519577) = 71663616 * k + 15779366 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 15779366) = 35831808 * k + 7889683 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 7889683) = 53747712 * k + 11834525 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 11834525) = 80621568 * k + 17751788 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 17751788) = 40310784 * k + 8875894 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8875894) = 20155392 * k + 4437947 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4437947) = 30233088 * k + 6656921 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6656921) = 45349632 * k + 9985382 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 9985382) = 22674816 * k + 4992691 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4992691) = 34012224 * k + 7489037 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 7489037) = 51018336 * k + 11233556 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 11233556) = 25509168 * k + 5616778 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5616778) = 12754584 * k + 2808389 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2808389) = 19131876 * k + 4212584 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4212584) = 9565938 * k + 2106292 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2106292) = 4782969 * k + 1053146 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (14430 + 65536 * k)) - 1 = 339738624 * k + 74805857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 74805857) = 509607936 * k + 112208786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 112208786) = 254803968 * k + 56104393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 56104393) = 382205952 * k + 84156590 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 84156590) = 191102976 * k + 42078295 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 42078295) = 286654464 * k + 63117443 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 63117443) = 429981696 * k + 94676165 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 94676165) = 644972544 * k + 142014248 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 142014248) = 322486272 * k + 71007124 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 71007124) = 161243136 * k + 35503562 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 35503562) = 80621568 * k + 17751781 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 17751781) = 120932352 * k + 26627672 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 26627672) = 60466176 * k + 13313836 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 13313836) = 30233088 * k + 6656918 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6656918) = 15116544 * k + 3328459 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3328459) = 22674816 * k + 4992689 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4992689) = 34012224 * k + 7489034 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 7489034) = 17006112 * k + 3744517 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3744517) = 25509168 * k + 5616776 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5616776) = 12754584 * k + 2808388 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2808388) = 6377292 * k + 1404194 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1404194) = 3188646 * k + 702097 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 702097) = 4782969 * k + 1053146 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_14689 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (14689 + 65536 * k)) = 531441 * k + 119117 ∧
    shortcutStep^[22] (9 * (82 + 576 * (14689 + 65536 * k)) - 1) = 531441 * k + 119117 := by
  constructor
  · have arg_eq : 82 + 576 * (14689 + 65536 * k) = 37748736 * k + 8460946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8460946) = 18874368 * k + 4230473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4230473) = 28311552 * k + 6345710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6345710) = 14155776 * k + 3172855 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3172855) = 21233664 * k + 4759283 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4759283) = 31850496 * k + 7138925 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7138925) = 47775744 * k + 10708388 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 10708388) = 23887872 * k + 5354194 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 5354194) = 11943936 * k + 2677097 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2677097) = 17915904 * k + 4015646 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 4015646) = 8957952 * k + 2007823 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2007823) = 13436928 * k + 3011735 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3011735) = 20155392 * k + 4517603 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4517603) = 30233088 * k + 6776405 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6776405) = 45349632 * k + 10164608 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 10164608) = 22674816 * k + 5082304 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5082304) = 11337408 * k + 2541152 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2541152) = 5668704 * k + 1270576 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1270576) = 2834352 * k + 635288 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 635288) = 1417176 * k + 317644 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 317644) = 708588 * k + 158822 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 158822) = 354294 * k + 79411 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 79411) = 531441 * k + 119117 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (14689 + 65536 * k)) - 1 = 339738624 * k + 76148513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 76148513) = 509607936 * k + 114222770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 114222770) = 254803968 * k + 57111385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 57111385) = 382205952 * k + 85667078 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 85667078) = 191102976 * k + 42833539 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 42833539) = 286654464 * k + 64250309 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 64250309) = 429981696 * k + 96375464 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 96375464) = 214990848 * k + 48187732 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 48187732) = 107495424 * k + 24093866 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 24093866) = 53747712 * k + 12046933 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 12046933) = 80621568 * k + 18070400 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 18070400) = 40310784 * k + 9035200 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 9035200) = 20155392 * k + 4517600 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4517600) = 10077696 * k + 2258800 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2258800) = 5038848 * k + 1129400 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1129400) = 2519424 * k + 564700 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 564700) = 1259712 * k + 282350 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 282350) = 629856 * k + 141175 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 141175) = 944784 * k + 211763 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 211763) = 1417176 * k + 317645 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 317645) = 2125764 * k + 476468 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 476468) = 1062882 * k + 238234 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 238234) = 531441 * k + 119117 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15452 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (15452 + 65536 * k)) = 14348907 * k + 3383201 ∧
    shortcutStep^[22] (9 * (82 + 576 * (15452 + 65536 * k)) - 1) = 14348907 * k + 3383201 := by
  constructor
  · have arg_eq : 82 + 576 * (15452 + 65536 * k) = 37748736 * k + 8900434 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8900434) = 18874368 * k + 4450217 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4450217) = 28311552 * k + 6675326 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6675326) = 14155776 * k + 3337663 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3337663) = 21233664 * k + 5006495 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5006495) = 31850496 * k + 7509743 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7509743) = 47775744 * k + 11264615 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 11264615) = 71663616 * k + 16896923 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 16896923) = 107495424 * k + 25345385 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 25345385) = 161243136 * k + 38018078 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 38018078) = 80621568 * k + 19009039 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 19009039) = 120932352 * k + 28513559 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 28513559) = 181398528 * k + 42770339 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 42770339) = 272097792 * k + 64155509 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 64155509) = 408146688 * k + 96233264 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 96233264) = 204073344 * k + 48116632 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 48116632) = 102036672 * k + 24058316 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 24058316) = 51018336 * k + 12029158 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 12029158) = 25509168 * k + 6014579 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6014579) = 38263752 * k + 9021869 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 9021869) = 57395628 * k + 13532804 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 13532804) = 28697814 * k + 6766402 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 6766402) = 14348907 * k + 3383201 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (15452 + 65536 * k)) - 1 = 339738624 * k + 80103905 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 80103905) = 509607936 * k + 120155858 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 120155858) = 254803968 * k + 60077929 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 60077929) = 382205952 * k + 90116894 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 90116894) = 191102976 * k + 45058447 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 45058447) = 286654464 * k + 67587671 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 67587671) = 429981696 * k + 101381507 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 101381507) = 644972544 * k + 152072261 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 152072261) = 967458816 * k + 228108392 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 228108392) = 483729408 * k + 114054196 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 114054196) = 241864704 * k + 57027098 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 57027098) = 120932352 * k + 28513549 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 28513549) = 181398528 * k + 42770324 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 42770324) = 90699264 * k + 21385162 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 21385162) = 45349632 * k + 10692581 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 10692581) = 68024448 * k + 16038872 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 16038872) = 34012224 * k + 8019436 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8019436) = 17006112 * k + 4009718 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4009718) = 8503056 * k + 2004859 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2004859) = 12754584 * k + 3007289 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3007289) = 19131876 * k + 4510934 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4510934) = 9565938 * k + 2255467 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2255467) = 14348907 * k + 3383201 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15612 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (15612 + 65536 * k)) = 4782969 * k + 1139411 ∧
    shortcutStep^[22] (9 * (82 + 576 * (15612 + 65536 * k)) - 1) = 4782969 * k + 1139411 := by
  constructor
  · have arg_eq : 82 + 576 * (15612 + 65536 * k) = 37748736 * k + 8992594 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8992594) = 18874368 * k + 4496297 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4496297) = 28311552 * k + 6744446 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6744446) = 14155776 * k + 3372223 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3372223) = 21233664 * k + 5058335 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5058335) = 31850496 * k + 7587503 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7587503) = 47775744 * k + 11381255 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 11381255) = 71663616 * k + 17071883 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 17071883) = 107495424 * k + 25607825 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 25607825) = 161243136 * k + 38411738 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 38411738) = 80621568 * k + 19205869 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 19205869) = 120932352 * k + 28808804 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 28808804) = 60466176 * k + 14404402 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 14404402) = 30233088 * k + 7202201 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7202201) = 45349632 * k + 10803302 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 10803302) = 22674816 * k + 5401651 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5401651) = 34012224 * k + 8102477 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8102477) = 51018336 * k + 12153716 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 12153716) = 25509168 * k + 6076858 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6076858) = 12754584 * k + 3038429 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3038429) = 19131876 * k + 4557644 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4557644) = 9565938 * k + 2278822 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2278822) = 4782969 * k + 1139411 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (15612 + 65536 * k)) - 1 = 339738624 * k + 80933345 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 80933345) = 509607936 * k + 121400018 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 121400018) = 254803968 * k + 60700009 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 60700009) = 382205952 * k + 91050014 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 91050014) = 191102976 * k + 45525007 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 45525007) = 286654464 * k + 68287511 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 68287511) = 429981696 * k + 102431267 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 102431267) = 644972544 * k + 153646901 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 153646901) = 967458816 * k + 230470352 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 230470352) = 483729408 * k + 115235176 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 115235176) = 241864704 * k + 57617588 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 57617588) = 120932352 * k + 28808794 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 28808794) = 60466176 * k + 14404397 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 14404397) = 90699264 * k + 21606596 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 21606596) = 45349632 * k + 10803298 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 10803298) = 22674816 * k + 5401649 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5401649) = 34012224 * k + 8102474 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8102474) = 17006112 * k + 4051237 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4051237) = 25509168 * k + 6076856 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6076856) = 12754584 * k + 3038428 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3038428) = 6377292 * k + 1519214 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1519214) = 3188646 * k + 759607 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 759607) = 4782969 * k + 1139411 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_15835 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (15835 + 65536 * k)) = 1594323 * k + 385229 ∧
    shortcutStep^[22] (9 * (82 + 576 * (15835 + 65536 * k)) - 1) = 1594323 * k + 385229 := by
  constructor
  · have arg_eq : 82 + 576 * (15835 + 65536 * k) = 37748736 * k + 9121042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9121042) = 18874368 * k + 4560521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4560521) = 28311552 * k + 6840782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6840782) = 14155776 * k + 3420391 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3420391) = 21233664 * k + 5130587 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5130587) = 31850496 * k + 7695881 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7695881) = 47775744 * k + 11543822 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 11543822) = 23887872 * k + 5771911 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 5771911) = 35831808 * k + 8657867 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 8657867) = 53747712 * k + 12986801 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 12986801) = 80621568 * k + 19480202 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 19480202) = 40310784 * k + 9740101 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 9740101) = 60466176 * k + 14610152 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 14610152) = 30233088 * k + 7305076 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7305076) = 15116544 * k + 3652538 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3652538) = 7558272 * k + 1826269 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1826269) = 11337408 * k + 2739404 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2739404) = 5668704 * k + 1369702 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1369702) = 2834352 * k + 684851 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 684851) = 4251528 * k + 1027277 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1027277) = 6377292 * k + 1540916 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1540916) = 3188646 * k + 770458 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 770458) = 1594323 * k + 385229 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (15835 + 65536 * k)) - 1 = 339738624 * k + 82089377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 82089377) = 509607936 * k + 123134066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 123134066) = 254803968 * k + 61567033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 61567033) = 382205952 * k + 92350550 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 92350550) = 191102976 * k + 46175275 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 46175275) = 286654464 * k + 69262913 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 69262913) = 429981696 * k + 103894370 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 103894370) = 214990848 * k + 51947185 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 51947185) = 322486272 * k + 77920778 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 77920778) = 161243136 * k + 38960389 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 38960389) = 241864704 * k + 58440584 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 58440584) = 120932352 * k + 29220292 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 29220292) = 60466176 * k + 14610146 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 14610146) = 30233088 * k + 7305073 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7305073) = 45349632 * k + 10957610 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 10957610) = 22674816 * k + 5478805 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5478805) = 34012224 * k + 8218208 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8218208) = 17006112 * k + 4109104 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4109104) = 8503056 * k + 2054552 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2054552) = 4251528 * k + 1027276 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1027276) = 2125764 * k + 513638 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 513638) = 1062882 * k + 256819 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 256819) = 1594323 * k + 385229 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_16073 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (16073 + 65536 * k)) = 531441 * k + 130340 ∧
    shortcutStep^[22] (9 * (82 + 576 * (16073 + 65536 * k)) - 1) = 531441 * k + 130340 := by
  constructor
  · have arg_eq : 82 + 576 * (16073 + 65536 * k) = 37748736 * k + 9258130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9258130) = 18874368 * k + 4629065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4629065) = 28311552 * k + 6943598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6943598) = 14155776 * k + 3471799 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3471799) = 21233664 * k + 5207699 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5207699) = 31850496 * k + 7811549 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 7811549) = 47775744 * k + 11717324 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 11717324) = 23887872 * k + 5858662 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 5858662) = 11943936 * k + 2929331 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2929331) = 17915904 * k + 4393997 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 4393997) = 26873856 * k + 6590996 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6590996) = 13436928 * k + 3295498 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3295498) = 6718464 * k + 1647749 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1647749) = 10077696 * k + 2471624 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2471624) = 5038848 * k + 1235812 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1235812) = 2519424 * k + 617906 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 617906) = 1259712 * k + 308953 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 308953) = 1889568 * k + 463430 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 463430) = 944784 * k + 231715 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 231715) = 1417176 * k + 347573 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 347573) = 2125764 * k + 521360 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 521360) = 1062882 * k + 260680 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 260680) = 531441 * k + 130340 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (16073 + 65536 * k)) - 1 = 339738624 * k + 83323169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 83323169) = 509607936 * k + 124984754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 124984754) = 254803968 * k + 62492377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 62492377) = 382205952 * k + 93738566 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 93738566) = 191102976 * k + 46869283 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 46869283) = 286654464 * k + 70303925 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 70303925) = 429981696 * k + 105455888 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 105455888) = 214990848 * k + 52727944 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 52727944) = 107495424 * k + 26363972 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 26363972) = 53747712 * k + 13181986 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 13181986) = 26873856 * k + 6590993 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6590993) = 40310784 * k + 9886490 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 9886490) = 20155392 * k + 4943245 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4943245) = 30233088 * k + 7414868 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7414868) = 15116544 * k + 3707434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3707434) = 7558272 * k + 1853717 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1853717) = 11337408 * k + 2780576 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2780576) = 5668704 * k + 1390288 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1390288) = 2834352 * k + 695144 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 695144) = 1417176 * k + 347572 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 347572) = 708588 * k + 173786 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 173786) = 354294 * k + 86893 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 86893) = 531441 * k + 130340 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_16665 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (16665 + 65536 * k)) = 4782969 * k + 1216262 ∧
    shortcutStep^[22] (9 * (82 + 576 * (16665 + 65536 * k)) - 1) = 4782969 * k + 1216262 := by
  constructor
  · have arg_eq : 82 + 576 * (16665 + 65536 * k) = 37748736 * k + 9599122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9599122) = 18874368 * k + 4799561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4799561) = 28311552 * k + 7199342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7199342) = 14155776 * k + 3599671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3599671) = 21233664 * k + 5399507 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5399507) = 31850496 * k + 8099261 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8099261) = 47775744 * k + 12148892 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12148892) = 23887872 * k + 6074446 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6074446) = 11943936 * k + 3037223 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3037223) = 17915904 * k + 4555835 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 4555835) = 26873856 * k + 6833753 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6833753) = 40310784 * k + 10250630 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10250630) = 20155392 * k + 5125315 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5125315) = 30233088 * k + 7687973 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7687973) = 45349632 * k + 11531960 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 11531960) = 22674816 * k + 5765980 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5765980) = 11337408 * k + 2882990 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2882990) = 5668704 * k + 1441495 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1441495) = 8503056 * k + 2162243 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2162243) = 12754584 * k + 3243365 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3243365) = 19131876 * k + 4865048 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4865048) = 9565938 * k + 2432524 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2432524) = 4782969 * k + 1216262 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (16665 + 65536 * k)) - 1 = 339738624 * k + 86392097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 86392097) = 509607936 * k + 129588146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 129588146) = 254803968 * k + 64794073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 64794073) = 382205952 * k + 97191110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 97191110) = 191102976 * k + 48595555 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 48595555) = 286654464 * k + 72893333 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 72893333) = 429981696 * k + 109340000 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 109340000) = 214990848 * k + 54670000 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 54670000) = 107495424 * k + 27335000 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 27335000) = 53747712 * k + 13667500 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 13667500) = 26873856 * k + 6833750 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 6833750) = 13436928 * k + 3416875 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3416875) = 20155392 * k + 5125313 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5125313) = 30233088 * k + 7687970 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7687970) = 15116544 * k + 3843985 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3843985) = 22674816 * k + 5765978 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5765978) = 11337408 * k + 2882989 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2882989) = 17006112 * k + 4324484 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4324484) = 8503056 * k + 2162242 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2162242) = 4251528 * k + 1081121 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1081121) = 6377292 * k + 1621682 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1621682) = 3188646 * k + 810841 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 810841) = 4782969 * k + 1216262 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17087 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17087 + 65536 * k)) = 4782969 * k + 1247060 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17087 + 65536 * k)) - 1) = 4782969 * k + 1247060 := by
  constructor
  · have arg_eq : 82 + 576 * (17087 + 65536 * k) = 37748736 * k + 9842194 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9842194) = 18874368 * k + 4921097 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4921097) = 28311552 * k + 7381646 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7381646) = 14155776 * k + 3690823 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3690823) = 21233664 * k + 5536235 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5536235) = 31850496 * k + 8304353 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8304353) = 47775744 * k + 12456530 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12456530) = 23887872 * k + 6228265 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6228265) = 35831808 * k + 9342398 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 9342398) = 17915904 * k + 4671199 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 4671199) = 26873856 * k + 7006799 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7006799) = 40310784 * k + 10510199 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10510199) = 60466176 * k + 15765299 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 15765299) = 90699264 * k + 23647949 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 23647949) = 136048896 * k + 35471924 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 35471924) = 68024448 * k + 17735962 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 17735962) = 34012224 * k + 8867981 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8867981) = 51018336 * k + 13301972 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 13301972) = 25509168 * k + 6650986 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6650986) = 12754584 * k + 3325493 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3325493) = 19131876 * k + 4988240 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 4988240) = 9565938 * k + 2494120 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2494120) = 4782969 * k + 1247060 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17087 + 65536 * k)) - 1 = 339738624 * k + 88579745 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 88579745) = 509607936 * k + 132869618 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 132869618) = 254803968 * k + 66434809 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 66434809) = 382205952 * k + 99652214 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 99652214) = 191102976 * k + 49826107 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 49826107) = 286654464 * k + 74739161 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 74739161) = 429981696 * k + 112108742 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 112108742) = 214990848 * k + 56054371 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 56054371) = 322486272 * k + 84081557 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 84081557) = 483729408 * k + 126122336 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 126122336) = 241864704 * k + 63061168 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 63061168) = 120932352 * k + 31530584 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 31530584) = 60466176 * k + 15765292 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 15765292) = 30233088 * k + 7882646 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 7882646) = 15116544 * k + 3941323 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3941323) = 22674816 * k + 5911985 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 5911985) = 34012224 * k + 8867978 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8867978) = 17006112 * k + 4433989 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4433989) = 25509168 * k + 6650984 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6650984) = 12754584 * k + 3325492 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3325492) = 6377292 * k + 1662746 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1662746) = 3188646 * k + 831373 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 831373) = 4782969 * k + 1247060 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17307 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17307 + 65536 * k)) = 4782969 * k + 1263116 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17307 + 65536 * k)) - 1) = 4782969 * k + 1263116 := by
  constructor
  · have arg_eq : 82 + 576 * (17307 + 65536 * k) = 37748736 * k + 9968914 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9968914) = 18874368 * k + 4984457 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4984457) = 28311552 * k + 7476686 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7476686) = 14155776 * k + 3738343 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3738343) = 21233664 * k + 5607515 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5607515) = 31850496 * k + 8411273 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8411273) = 47775744 * k + 12616910 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12616910) = 23887872 * k + 6308455 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6308455) = 35831808 * k + 9462683 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 9462683) = 53747712 * k + 14194025 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 14194025) = 80621568 * k + 21291038 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21291038) = 40310784 * k + 10645519 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10645519) = 60466176 * k + 15968279 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 15968279) = 90699264 * k + 23952419 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 23952419) = 136048896 * k + 35928629 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 35928629) = 204073344 * k + 53892944 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 53892944) = 102036672 * k + 26946472 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 26946472) = 51018336 * k + 13473236 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 13473236) = 25509168 * k + 6736618 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6736618) = 12754584 * k + 3368309 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3368309) = 19131876 * k + 5052464 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5052464) = 9565938 * k + 2526232 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2526232) = 4782969 * k + 1263116 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17307 + 65536 * k)) - 1 = 339738624 * k + 89720225 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 89720225) = 509607936 * k + 134580338 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 134580338) = 254803968 * k + 67290169 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 67290169) = 382205952 * k + 100935254 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 100935254) = 191102976 * k + 50467627 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 50467627) = 286654464 * k + 75701441 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 75701441) = 429981696 * k + 113552162 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 113552162) = 214990848 * k + 56776081 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 56776081) = 322486272 * k + 85164122 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 85164122) = 161243136 * k + 42582061 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 42582061) = 241864704 * k + 63873092 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 63873092) = 120932352 * k + 31936546 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 31936546) = 60466176 * k + 15968273 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 15968273) = 90699264 * k + 23952410 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 23952410) = 45349632 * k + 11976205 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 11976205) = 68024448 * k + 17964308 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 17964308) = 34012224 * k + 8982154 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 8982154) = 17006112 * k + 4491077 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4491077) = 25509168 * k + 6736616 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6736616) = 12754584 * k + 3368308 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3368308) = 6377292 * k + 1684154 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1684154) = 3188646 * k + 842077 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 842077) = 4782969 * k + 1263116 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17315 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17315 + 65536 * k)) = 4782969 * k + 1263701 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17315 + 65536 * k)) - 1) = 4782969 * k + 1263701 := by
  constructor
  · have arg_eq : 82 + 576 * (17315 + 65536 * k) = 37748736 * k + 9973522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 9973522) = 18874368 * k + 4986761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4986761) = 28311552 * k + 7480142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7480142) = 14155776 * k + 3740071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3740071) = 21233664 * k + 5610107 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5610107) = 31850496 * k + 8415161 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8415161) = 47775744 * k + 12622742 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12622742) = 23887872 * k + 6311371 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6311371) = 35831808 * k + 9467057 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 9467057) = 53747712 * k + 14200586 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 14200586) = 26873856 * k + 7100293 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7100293) = 40310784 * k + 10650440 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10650440) = 20155392 * k + 5325220 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5325220) = 10077696 * k + 2662610 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2662610) = 5038848 * k + 1331305 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1331305) = 7558272 * k + 1996958 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1996958) = 3779136 * k + 998479 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 998479) = 5668704 * k + 1497719 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1497719) = 8503056 * k + 2246579 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2246579) = 12754584 * k + 3369869 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3369869) = 19131876 * k + 5054804 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5054804) = 9565938 * k + 2527402 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2527402) = 4782969 * k + 1263701 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17315 + 65536 * k)) - 1 = 339738624 * k + 89761697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 89761697) = 509607936 * k + 134642546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 134642546) = 254803968 * k + 67321273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 67321273) = 382205952 * k + 100981910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 100981910) = 191102976 * k + 50490955 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 50490955) = 286654464 * k + 75736433 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 75736433) = 429981696 * k + 113604650 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 113604650) = 214990848 * k + 56802325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 56802325) = 322486272 * k + 85203488 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 85203488) = 161243136 * k + 42601744 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 42601744) = 80621568 * k + 21300872 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21300872) = 40310784 * k + 10650436 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10650436) = 20155392 * k + 5325218 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5325218) = 10077696 * k + 2662609 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2662609) = 15116544 * k + 3993914 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3993914) = 7558272 * k + 1996957 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1996957) = 11337408 * k + 2995436 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2995436) = 5668704 * k + 1497718 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1497718) = 2834352 * k + 748859 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 748859) = 4251528 * k + 1123289 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1123289) = 6377292 * k + 1684934 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1684934) = 3188646 * k + 842467 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 842467) = 4782969 * k + 1263701 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17374 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17374 + 65536 * k)) = 1594323 * k + 422669 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17374 + 65536 * k)) - 1) = 1594323 * k + 422669 := by
  constructor
  · have arg_eq : 82 + 576 * (17374 + 65536 * k) = 37748736 * k + 10007506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10007506) = 18874368 * k + 5003753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5003753) = 28311552 * k + 7505630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7505630) = 14155776 * k + 3752815 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3752815) = 21233664 * k + 5629223 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5629223) = 31850496 * k + 8443835 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8443835) = 47775744 * k + 12665753 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12665753) = 71663616 * k + 18998630 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 18998630) = 35831808 * k + 9499315 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 9499315) = 53747712 * k + 14248973 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 14248973) = 80621568 * k + 21373460 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21373460) = 40310784 * k + 10686730 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10686730) = 20155392 * k + 5343365 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5343365) = 30233088 * k + 8015048 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8015048) = 15116544 * k + 4007524 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4007524) = 7558272 * k + 2003762 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2003762) = 3779136 * k + 1001881 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1001881) = 5668704 * k + 1502822 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1502822) = 2834352 * k + 751411 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 751411) = 4251528 * k + 1127117 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1127117) = 6377292 * k + 1690676 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1690676) = 3188646 * k + 845338 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 845338) = 1594323 * k + 422669 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17374 + 65536 * k)) - 1 = 339738624 * k + 90067553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 90067553) = 509607936 * k + 135101330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 135101330) = 254803968 * k + 67550665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 67550665) = 382205952 * k + 101325998 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 101325998) = 191102976 * k + 50662999 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 50662999) = 286654464 * k + 75994499 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 75994499) = 429981696 * k + 113991749 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 113991749) = 644972544 * k + 170987624 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 170987624) = 322486272 * k + 85493812 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 85493812) = 161243136 * k + 42746906 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 42746906) = 80621568 * k + 21373453 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21373453) = 120932352 * k + 32060180 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 32060180) = 60466176 * k + 16030090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 16030090) = 30233088 * k + 8015045 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8015045) = 45349632 * k + 12022568 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12022568) = 22674816 * k + 6011284 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6011284) = 11337408 * k + 3005642 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3005642) = 5668704 * k + 1502821 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1502821) = 8503056 * k + 2254232 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2254232) = 4251528 * k + 1127116 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1127116) = 2125764 * k + 563558 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 563558) = 1062882 * k + 281779 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 281779) = 1594323 * k + 422669 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17465 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17465 + 65536 * k)) = 1594323 * k + 424883 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17465 + 65536 * k)) - 1) = 1594323 * k + 424883 := by
  constructor
  · have arg_eq : 82 + 576 * (17465 + 65536 * k) = 37748736 * k + 10059922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10059922) = 18874368 * k + 5029961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5029961) = 28311552 * k + 7544942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7544942) = 14155776 * k + 3772471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3772471) = 21233664 * k + 5658707 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5658707) = 31850496 * k + 8488061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8488061) = 47775744 * k + 12732092 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12732092) = 23887872 * k + 6366046 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6366046) = 11943936 * k + 3183023 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3183023) = 17915904 * k + 4774535 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 4774535) = 26873856 * k + 7161803 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7161803) = 40310784 * k + 10742705 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10742705) = 60466176 * k + 16114058 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 16114058) = 30233088 * k + 8057029 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8057029) = 45349632 * k + 12085544 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12085544) = 22674816 * k + 6042772 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6042772) = 11337408 * k + 3021386 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3021386) = 5668704 * k + 1510693 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1510693) = 8503056 * k + 2266040 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2266040) = 4251528 * k + 1133020 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1133020) = 2125764 * k + 566510 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 566510) = 1062882 * k + 283255 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 283255) = 1594323 * k + 424883 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17465 + 65536 * k)) - 1 = 339738624 * k + 90539297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 90539297) = 509607936 * k + 135808946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 135808946) = 254803968 * k + 67904473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 67904473) = 382205952 * k + 101856710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 101856710) = 191102976 * k + 50928355 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 50928355) = 286654464 * k + 76392533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 76392533) = 429981696 * k + 114588800 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 114588800) = 214990848 * k + 57294400 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 57294400) = 107495424 * k + 28647200 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 28647200) = 53747712 * k + 14323600 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 14323600) = 26873856 * k + 7161800 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7161800) = 13436928 * k + 3580900 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3580900) = 6718464 * k + 1790450 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1790450) = 3359232 * k + 895225 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 895225) = 5038848 * k + 1342838 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1342838) = 2519424 * k + 671419 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 671419) = 3779136 * k + 1007129 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1007129) = 5668704 * k + 1510694 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1510694) = 2834352 * k + 755347 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 755347) = 4251528 * k + 1133021 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1133021) = 6377292 * k + 1699532 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1699532) = 3188646 * k + 849766 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 849766) = 1594323 * k + 424883 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_17710 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (17710 + 65536 * k)) = 4782969 * k + 1292528 ∧
    shortcutStep^[22] (9 * (82 + 576 * (17710 + 65536 * k)) - 1) = 4782969 * k + 1292528 := by
  constructor
  · have arg_eq : 82 + 576 * (17710 + 65536 * k) = 37748736 * k + 10201042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10201042) = 18874368 * k + 5100521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5100521) = 28311552 * k + 7650782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7650782) = 14155776 * k + 3825391 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3825391) = 21233664 * k + 5738087 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5738087) = 31850496 * k + 8607131 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8607131) = 47775744 * k + 12910697 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 12910697) = 71663616 * k + 19366046 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 19366046) = 35831808 * k + 9683023 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 9683023) = 53747712 * k + 14524535 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 14524535) = 80621568 * k + 21786803 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21786803) = 120932352 * k + 32680205 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 32680205) = 181398528 * k + 49020308 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 49020308) = 90699264 * k + 24510154 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 24510154) = 45349632 * k + 12255077 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12255077) = 68024448 * k + 18382616 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 18382616) = 34012224 * k + 9191308 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 9191308) = 17006112 * k + 4595654 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4595654) = 8503056 * k + 2297827 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2297827) = 12754584 * k + 3446741 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3446741) = 19131876 * k + 5170112 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5170112) = 9565938 * k + 2585056 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2585056) = 4782969 * k + 1292528 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (17710 + 65536 * k)) - 1 = 339738624 * k + 91809377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 91809377) = 509607936 * k + 137714066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 137714066) = 254803968 * k + 68857033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 68857033) = 382205952 * k + 103285550 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 103285550) = 191102976 * k + 51642775 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 51642775) = 286654464 * k + 77464163 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 77464163) = 429981696 * k + 116196245 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 116196245) = 644972544 * k + 174294368 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 174294368) = 322486272 * k + 87147184 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 87147184) = 161243136 * k + 43573592 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 43573592) = 80621568 * k + 21786796 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 21786796) = 40310784 * k + 10893398 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 10893398) = 20155392 * k + 5446699 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5446699) = 30233088 * k + 8170049 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8170049) = 45349632 * k + 12255074 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12255074) = 22674816 * k + 6127537 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6127537) = 34012224 * k + 9191306 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 9191306) = 17006112 * k + 4595653 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4595653) = 25509168 * k + 6893480 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 6893480) = 12754584 * k + 3446740 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3446740) = 6377292 * k + 1723370 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1723370) = 3188646 * k + 861685 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 861685) = 4782969 * k + 1292528 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_18342 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18342 + 65536 * k)) = 4782969 * k + 1338653 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18342 + 65536 * k)) - 1) = 4782969 * k + 1338653 := by
  constructor
  · have arg_eq : 82 + 576 * (18342 + 65536 * k) = 37748736 * k + 10565074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10565074) = 18874368 * k + 5282537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5282537) = 28311552 * k + 7923806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7923806) = 14155776 * k + 3961903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3961903) = 21233664 * k + 5942855 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5942855) = 31850496 * k + 8914283 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8914283) = 47775744 * k + 13371425 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13371425) = 71663616 * k + 20057138 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 20057138) = 35831808 * k + 10028569 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10028569) = 53747712 * k + 15042854 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 15042854) = 26873856 * k + 7521427 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7521427) = 40310784 * k + 11282141 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 11282141) = 60466176 * k + 16923212 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 16923212) = 30233088 * k + 8461606 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8461606) = 15116544 * k + 4230803 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4230803) = 22674816 * k + 6346205 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6346205) = 34012224 * k + 9519308 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 9519308) = 17006112 * k + 4759654 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4759654) = 8503056 * k + 2379827 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2379827) = 12754584 * k + 3569741 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3569741) = 19131876 * k + 5354612 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5354612) = 9565938 * k + 2677306 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2677306) = 4782969 * k + 1338653 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18342 + 65536 * k)) - 1 = 339738624 * k + 95085665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 95085665) = 509607936 * k + 142628498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 142628498) = 254803968 * k + 71314249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 71314249) = 382205952 * k + 106971374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 106971374) = 191102976 * k + 53485687 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 53485687) = 286654464 * k + 80228531 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 80228531) = 429981696 * k + 120342797 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 120342797) = 644972544 * k + 180514196 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 180514196) = 322486272 * k + 90257098 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 90257098) = 161243136 * k + 45128549 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 45128549) = 241864704 * k + 67692824 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 67692824) = 120932352 * k + 33846412 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 33846412) = 60466176 * k + 16923206 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 16923206) = 30233088 * k + 8461603 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8461603) = 45349632 * k + 12692405 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12692405) = 68024448 * k + 19038608 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 19038608) = 34012224 * k + 9519304 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 9519304) = 17006112 * k + 4759652 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 4759652) = 8503056 * k + 2379826 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2379826) = 4251528 * k + 1189913 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1189913) = 6377292 * k + 1784870 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1784870) = 3188646 * k + 892435 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 892435) = 4782969 * k + 1338653 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22E
