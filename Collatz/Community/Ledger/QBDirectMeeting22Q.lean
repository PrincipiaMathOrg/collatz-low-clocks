import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, Q: new classes mod 65536

lean-e, 2026-12-16. Shard Q of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22Q

open CollatzConjecture.QBDirectMeeting

theorem meet22_62691 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (62691 + 65536 * k)) = 14348907 * k + 13726037 ∧
    shortcutStep^[22] (9 * (82 + 576 * (62691 + 65536 * k)) - 1) = 14348907 * k + 13726037 := by
  constructor
  · have arg_eq : 82 + 576 * (62691 + 65536 * k) = 37748736 * k + 36110098 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36110098) = 18874368 * k + 18055049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18055049) = 28311552 * k + 27082574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27082574) = 14155776 * k + 13541287 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13541287) = 21233664 * k + 20311931 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20311931) = 31850496 * k + 30467897 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30467897) = 47775744 * k + 45701846 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 45701846) = 23887872 * k + 22850923 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22850923) = 35831808 * k + 34276385 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34276385) = 53747712 * k + 51414578 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51414578) = 26873856 * k + 25707289 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25707289) = 40310784 * k + 38560934 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38560934) = 20155392 * k + 19280467 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19280467) = 30233088 * k + 28920701 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28920701) = 45349632 * k + 43381052 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43381052) = 22674816 * k + 21690526 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21690526) = 11337408 * k + 10845263 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10845263) = 17006112 * k + 16267895 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16267895) = 25509168 * k + 24401843 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24401843) = 38263752 * k + 36602765 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 36602765) = 57395628 * k + 54904148 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 54904148) = 28697814 * k + 27452074 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 27452074) = 14348907 * k + 13726037 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (62691 + 65536 * k)) - 1 = 339738624 * k + 324990881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 324990881) = 509607936 * k + 487486322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 487486322) = 254803968 * k + 243743161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 243743161) = 382205952 * k + 365614742 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 365614742) = 191102976 * k + 182807371 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 182807371) = 286654464 * k + 274211057 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 274211057) = 429981696 * k + 411316586 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 411316586) = 214990848 * k + 205658293 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 205658293) = 322486272 * k + 308487440 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 308487440) = 161243136 * k + 154243720 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 154243720) = 80621568 * k + 77121860 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77121860) = 40310784 * k + 38560930 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38560930) = 20155392 * k + 19280465 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19280465) = 30233088 * k + 28920698 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28920698) = 15116544 * k + 14460349 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14460349) = 22674816 * k + 21690524 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21690524) = 11337408 * k + 10845262 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10845262) = 5668704 * k + 5422631 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5422631) = 8503056 * k + 8133947 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8133947) = 12754584 * k + 12200921 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12200921) = 19131876 * k + 18301382 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18301382) = 9565938 * k + 9150691 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9150691) = 14348907 * k + 13726037 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_62717 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (62717 + 65536 * k)) = 531441 * k + 508583 ∧
    shortcutStep^[22] (9 * (82 + 576 * (62717 + 65536 * k)) - 1) = 531441 * k + 508583 := by
  constructor
  · have arg_eq : 82 + 576 * (62717 + 65536 * k) = 37748736 * k + 36125074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36125074) = 18874368 * k + 18062537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18062537) = 28311552 * k + 27093806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27093806) = 14155776 * k + 13546903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13546903) = 21233664 * k + 20320355 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20320355) = 31850496 * k + 30480533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30480533) = 47775744 * k + 45720800 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 45720800) = 23887872 * k + 22860400 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22860400) = 11943936 * k + 11430200 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11430200) = 5971968 * k + 5715100 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5715100) = 2985984 * k + 2857550 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2857550) = 1492992 * k + 1428775 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1492992 * k + 1428775) = 2239488 * k + 2143163 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2143163) = 3359232 * k + 3214745 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3214745) = 5038848 * k + 4822118 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4822118) = 2519424 * k + 2411059 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2411059) = 3779136 * k + 3616589 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3616589) = 5668704 * k + 5424884 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5424884) = 2834352 * k + 2712442 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2712442) = 1417176 * k + 1356221 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1356221) = 2125764 * k + 2034332 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2034332) = 1062882 * k + 1017166 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1017166) = 531441 * k + 508583 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (62717 + 65536 * k)) - 1 = 339738624 * k + 325125665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 325125665) = 509607936 * k + 487688498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 487688498) = 254803968 * k + 243844249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 243844249) = 382205952 * k + 365766374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 365766374) = 191102976 * k + 182883187 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 182883187) = 286654464 * k + 274324781 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 274324781) = 429981696 * k + 411487172 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 411487172) = 214990848 * k + 205743586 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 205743586) = 107495424 * k + 102871793 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 102871793) = 161243136 * k + 154307690 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 154307690) = 80621568 * k + 77153845 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77153845) = 120932352 * k + 115730768 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 115730768) = 60466176 * k + 57865384 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 57865384) = 30233088 * k + 28932692 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 28932692) = 15116544 * k + 14466346 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14466346) = 7558272 * k + 7233173 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7233173) = 11337408 * k + 10849760 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10849760) = 5668704 * k + 5424880 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5424880) = 2834352 * k + 2712440 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2712440) = 1417176 * k + 1356220 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1356220) = 708588 * k + 678110 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 678110) = 354294 * k + 339055 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 339055) = 531441 * k + 508583 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_62883 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (62883 + 65536 * k)) = 14348907 * k + 13768076 ∧
    shortcutStep^[22] (9 * (82 + 576 * (62883 + 65536 * k)) - 1) = 14348907 * k + 13768076 := by
  constructor
  · have arg_eq : 82 + 576 * (62883 + 65536 * k) = 37748736 * k + 36220690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36220690) = 18874368 * k + 18110345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18110345) = 28311552 * k + 27165518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27165518) = 14155776 * k + 13582759 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13582759) = 21233664 * k + 20374139 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20374139) = 31850496 * k + 30561209 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30561209) = 47775744 * k + 45841814 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 45841814) = 23887872 * k + 22920907 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 22920907) = 35831808 * k + 34381361 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34381361) = 53747712 * k + 51572042 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51572042) = 26873856 * k + 25786021 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25786021) = 40310784 * k + 38679032 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38679032) = 20155392 * k + 19339516 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19339516) = 10077696 * k + 9669758 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9669758) = 5038848 * k + 4834879 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4834879) = 7558272 * k + 7252319 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7252319) = 11337408 * k + 10878479 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10878479) = 17006112 * k + 16317719 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16317719) = 25509168 * k + 24476579 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24476579) = 38263752 * k + 36714869 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 36714869) = 57395628 * k + 55072304 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 55072304) = 28697814 * k + 27536152 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 27536152) = 14348907 * k + 13768076 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (62883 + 65536 * k)) - 1 = 339738624 * k + 325986209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 325986209) = 509607936 * k + 488979314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 488979314) = 254803968 * k + 244489657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 244489657) = 382205952 * k + 366734486 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 366734486) = 191102976 * k + 183367243 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 183367243) = 286654464 * k + 275050865 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 275050865) = 429981696 * k + 412576298 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 412576298) = 214990848 * k + 206288149 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 206288149) = 322486272 * k + 309432224 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 309432224) = 161243136 * k + 154716112 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 154716112) = 80621568 * k + 77358056 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77358056) = 40310784 * k + 38679028 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38679028) = 20155392 * k + 19339514 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19339514) = 10077696 * k + 9669757 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9669757) = 15116544 * k + 14504636 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14504636) = 7558272 * k + 7252318 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7252318) = 3779136 * k + 3626159 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3626159) = 5668704 * k + 5439239 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5439239) = 8503056 * k + 8158859 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8158859) = 12754584 * k + 12238289 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12238289) = 19131876 * k + 18357434 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18357434) = 9565938 * k + 9178717 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9178717) = 14348907 * k + 13768076 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_63129 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (63129 + 65536 * k)) = 1594323 * k + 1535771 ∧
    shortcutStep^[22] (9 * (82 + 576 * (63129 + 65536 * k)) - 1) = 1594323 * k + 1535771 := by
  constructor
  · have arg_eq : 82 + 576 * (63129 + 65536 * k) = 37748736 * k + 36362386 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36362386) = 18874368 * k + 18181193 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18181193) = 28311552 * k + 27271790 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27271790) = 14155776 * k + 13635895 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13635895) = 21233664 * k + 20453843 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20453843) = 31850496 * k + 30680765 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30680765) = 47775744 * k + 46021148 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 46021148) = 23887872 * k + 23010574 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23010574) = 11943936 * k + 11505287 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11505287) = 17915904 * k + 17257931 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 17257931) = 26873856 * k + 25886897 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25886897) = 40310784 * k + 38830346 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38830346) = 20155392 * k + 19415173 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19415173) = 30233088 * k + 29122760 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29122760) = 15116544 * k + 14561380 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14561380) = 7558272 * k + 7280690 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7280690) = 3779136 * k + 3640345 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3640345) = 5668704 * k + 5460518 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5460518) = 2834352 * k + 2730259 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2730259) = 4251528 * k + 4095389 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4095389) = 6377292 * k + 6143084 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6143084) = 3188646 * k + 3071542 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3071542) = 1594323 * k + 1535771 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (63129 + 65536 * k)) - 1 = 339738624 * k + 327261473 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 327261473) = 509607936 * k + 490892210 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 490892210) = 254803968 * k + 245446105 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 245446105) = 382205952 * k + 368169158 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 368169158) = 191102976 * k + 184084579 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 184084579) = 286654464 * k + 276126869 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 276126869) = 429981696 * k + 414190304 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 414190304) = 214990848 * k + 207095152 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 207095152) = 107495424 * k + 103547576 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 103547576) = 53747712 * k + 51773788 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51773788) = 26873856 * k + 25886894 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 25886894) = 13436928 * k + 12943447 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 12943447) = 20155392 * k + 19415171 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19415171) = 30233088 * k + 29122757 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29122757) = 45349632 * k + 43684136 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43684136) = 22674816 * k + 21842068 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21842068) = 11337408 * k + 10921034 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10921034) = 5668704 * k + 5460517 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5460517) = 8503056 * k + 8190776 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8190776) = 4251528 * k + 4095388 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4095388) = 2125764 * k + 2047694 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2047694) = 1062882 * k + 1023847 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1023847) = 1594323 * k + 1535771 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_63230 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (63230 + 65536 * k)) = 1594323 * k + 1538228 ∧
    shortcutStep^[22] (9 * (82 + 576 * (63230 + 65536 * k)) - 1) = 1594323 * k + 1538228 := by
  constructor
  · have arg_eq : 82 + 576 * (63230 + 65536 * k) = 37748736 * k + 36420562 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36420562) = 18874368 * k + 18210281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18210281) = 28311552 * k + 27315422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27315422) = 14155776 * k + 13657711 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13657711) = 21233664 * k + 20486567 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20486567) = 31850496 * k + 30729851 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30729851) = 47775744 * k + 46094777 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 46094777) = 71663616 * k + 69142166 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 69142166) = 35831808 * k + 34571083 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34571083) = 53747712 * k + 51856625 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 51856625) = 80621568 * k + 77784938 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77784938) = 40310784 * k + 38892469 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 38892469) = 60466176 * k + 58338704 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 58338704) = 30233088 * k + 29169352 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29169352) = 15116544 * k + 14584676 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14584676) = 7558272 * k + 7292338 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7292338) = 3779136 * k + 3646169 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3646169) = 5668704 * k + 5469254 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5469254) = 2834352 * k + 2734627 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2734627) = 4251528 * k + 4101941 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4101941) = 6377292 * k + 6152912 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6152912) = 3188646 * k + 3076456 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3076456) = 1594323 * k + 1538228 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (63230 + 65536 * k)) - 1 = 339738624 * k + 327785057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 327785057) = 509607936 * k + 491677586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 491677586) = 254803968 * k + 245838793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 245838793) = 382205952 * k + 368758190 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 368758190) = 191102976 * k + 184379095 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 184379095) = 286654464 * k + 276568643 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 276568643) = 429981696 * k + 414852965 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 414852965) = 644972544 * k + 622279448 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 622279448) = 322486272 * k + 311139724 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 311139724) = 161243136 * k + 155569862 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 155569862) = 80621568 * k + 77784931 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 77784931) = 120932352 * k + 116677397 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 116677397) = 181398528 * k + 175016096 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 175016096) = 90699264 * k + 87508048 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 87508048) = 45349632 * k + 43754024 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43754024) = 22674816 * k + 21877012 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21877012) = 11337408 * k + 10938506 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10938506) = 5668704 * k + 5469253 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5469253) = 8503056 * k + 8203880 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8203880) = 4251528 * k + 4101940 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4101940) = 2125764 * k + 2050970 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2050970) = 1062882 * k + 1025485 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1025485) = 1594323 * k + 1538228 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_63406 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (63406 + 65536 * k)) = 14348907 * k + 13882583 ∧
    shortcutStep^[22] (9 * (82 + 576 * (63406 + 65536 * k)) - 1) = 14348907 * k + 13882583 := by
  constructor
  · have arg_eq : 82 + 576 * (63406 + 65536 * k) = 37748736 * k + 36521938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36521938) = 18874368 * k + 18260969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18260969) = 28311552 * k + 27391454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27391454) = 14155776 * k + 13695727 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13695727) = 21233664 * k + 20543591 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20543591) = 31850496 * k + 30815387 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30815387) = 47775744 * k + 46223081 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 46223081) = 71663616 * k + 69334622 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 69334622) = 35831808 * k + 34667311 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34667311) = 53747712 * k + 52000967 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 52000967) = 80621568 * k + 78001451 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 78001451) = 120932352 * k + 117002177 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 117002177) = 181398528 * k + 175503266 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 175503266) = 90699264 * k + 87751633 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 87751633) = 136048896 * k + 131627450 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 131627450) = 68024448 * k + 65813725 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 65813725) = 102036672 * k + 98720588 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 98720588) = 51018336 * k + 49360294 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 49360294) = 25509168 * k + 24680147 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24680147) = 38263752 * k + 37020221 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 37020221) = 57395628 * k + 55530332 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 55530332) = 28697814 * k + 27765166 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 27765166) = 14348907 * k + 13882583 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (63406 + 65536 * k)) - 1 = 339738624 * k + 328697441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 328697441) = 509607936 * k + 493046162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 493046162) = 254803968 * k + 246523081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 246523081) = 382205952 * k + 369784622 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 369784622) = 191102976 * k + 184892311 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 184892311) = 286654464 * k + 277338467 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 277338467) = 429981696 * k + 416007701 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 416007701) = 644972544 * k + 624011552 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 624011552) = 322486272 * k + 312005776 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 312005776) = 161243136 * k + 156002888 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 156002888) = 80621568 * k + 78001444 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 78001444) = 40310784 * k + 39000722 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39000722) = 20155392 * k + 19500361 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19500361) = 30233088 * k + 29250542 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29250542) = 15116544 * k + 14625271 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14625271) = 22674816 * k + 21937907 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 21937907) = 34012224 * k + 32906861 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 32906861) = 51018336 * k + 49360292 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 49360292) = 25509168 * k + 24680146 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24680146) = 12754584 * k + 12340073 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12340073) = 19131876 * k + 18510110 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18510110) = 9565938 * k + 9255055 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9255055) = 14348907 * k + 13882583 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_63499 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (63499 + 65536 * k)) = 4782969 * k + 4634315 ∧
    shortcutStep^[22] (9 * (82 + 576 * (63499 + 65536 * k)) - 1) = 4782969 * k + 4634315 := by
  constructor
  · have arg_eq : 82 + 576 * (63499 + 65536 * k) = 37748736 * k + 36575506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 36575506) = 18874368 * k + 18287753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18287753) = 28311552 * k + 27431630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27431630) = 14155776 * k + 13715815 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13715815) = 21233664 * k + 20573723 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20573723) = 31850496 * k + 30860585 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 30860585) = 47775744 * k + 46290878 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 46290878) = 23887872 * k + 23145439 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23145439) = 35831808 * k + 34718159 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 34718159) = 53747712 * k + 52077239 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 52077239) = 80621568 * k + 78115859 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 78115859) = 120932352 * k + 117173789 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 117173789) = 181398528 * k + 175760684 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 175760684) = 90699264 * k + 87880342 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 87880342) = 45349632 * k + 43940171 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 43940171) = 68024448 * k + 65910257 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 65910257) = 102036672 * k + 98865386 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 98865386) = 51018336 * k + 49432693 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 49432693) = 76527504 * k + 74149040 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 74149040) = 38263752 * k + 37074520 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 37074520) = 19131876 * k + 18537260 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18537260) = 9565938 * k + 9268630 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9268630) = 4782969 * k + 4634315 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (63499 + 65536 * k)) - 1 = 339738624 * k + 329179553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 329179553) = 509607936 * k + 493769330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 493769330) = 254803968 * k + 246884665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 246884665) = 382205952 * k + 370326998 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 370326998) = 191102976 * k + 185163499 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 185163499) = 286654464 * k + 277745249 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 277745249) = 429981696 * k + 416617874 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 416617874) = 214990848 * k + 208308937 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 208308937) = 322486272 * k + 312463406 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 312463406) = 161243136 * k + 156231703 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 156231703) = 241864704 * k + 234347555 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 234347555) = 362797056 * k + 351521333 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 351521333) = 544195584 * k + 527282000 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 527282000) = 272097792 * k + 263641000 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 263641000) = 136048896 * k + 131820500 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 131820500) = 68024448 * k + 65910250 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 65910250) = 34012224 * k + 32955125 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 32955125) = 51018336 * k + 49432688 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 49432688) = 25509168 * k + 24716344 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 24716344) = 12754584 * k + 12358172 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12358172) = 6377292 * k + 6179086 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6179086) = 3188646 * k + 3089543 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3089543) = 4782969 * k + 4634315 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_64253 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (64253 + 65536 * k)) = 531441 * k + 521039 ∧
    shortcutStep^[22] (9 * (82 + 576 * (64253 + 65536 * k)) - 1) = 531441 * k + 521039 := by
  constructor
  · have arg_eq : 82 + 576 * (64253 + 65536 * k) = 37748736 * k + 37009810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37009810) = 18874368 * k + 18504905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18504905) = 28311552 * k + 27757358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27757358) = 14155776 * k + 13878679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13878679) = 21233664 * k + 20818019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20818019) = 31850496 * k + 31227029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31227029) = 47775744 * k + 46840544 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 46840544) = 23887872 * k + 23420272 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23420272) = 11943936 * k + 11710136 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11710136) = 5971968 * k + 5855068 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5855068) = 2985984 * k + 2927534 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2927534) = 1492992 * k + 1463767 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1492992 * k + 1463767) = 2239488 * k + 2195651 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 2195651) = 3359232 * k + 3293477 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 3293477) = 5038848 * k + 4940216 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4940216) = 2519424 * k + 2470108 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2470108) = 1259712 * k + 1235054 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 1235054) = 629856 * k + 617527 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 617527) = 944784 * k + 926291 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 926291) = 1417176 * k + 1389437 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1389437) = 2125764 * k + 2084156 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2084156) = 1062882 * k + 1042078 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1042078) = 531441 * k + 521039 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (64253 + 65536 * k)) - 1 = 339738624 * k + 333088289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 333088289) = 509607936 * k + 499632434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 499632434) = 254803968 * k + 249816217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 249816217) = 382205952 * k + 374724326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 374724326) = 191102976 * k + 187362163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 187362163) = 286654464 * k + 281043245 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 281043245) = 429981696 * k + 421564868 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 421564868) = 214990848 * k + 210782434 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 210782434) = 107495424 * k + 105391217 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 105391217) = 161243136 * k + 158086826 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 158086826) = 80621568 * k + 79043413 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 79043413) = 120932352 * k + 118565120 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 118565120) = 60466176 * k + 59282560 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 59282560) = 30233088 * k + 29641280 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29641280) = 15116544 * k + 14820640 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 14820640) = 7558272 * k + 7410320 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7410320) = 3779136 * k + 3705160 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3705160) = 1889568 * k + 1852580 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1852580) = 944784 * k + 926290 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 926290) = 472392 * k + 463145 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 463145) = 708588 * k + 694718 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 694718) = 354294 * k + 347359 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 347359) = 531441 * k + 521039 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_64705 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (64705 + 65536 * k)) = 1594323 * k + 1574111 ∧
    shortcutStep^[22] (9 * (82 + 576 * (64705 + 65536 * k)) - 1) = 1594323 * k + 1574111 := by
  constructor
  · have arg_eq : 82 + 576 * (64705 + 65536 * k) = 37748736 * k + 37270162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37270162) = 18874368 * k + 18635081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18635081) = 28311552 * k + 27952622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 27952622) = 14155776 * k + 13976311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 13976311) = 21233664 * k + 20964467 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 20964467) = 31850496 * k + 31446701 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31446701) = 47775744 * k + 47170052 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 47170052) = 23887872 * k + 23585026 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23585026) = 11943936 * k + 11792513 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11792513) = 17915904 * k + 17688770 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 17688770) = 8957952 * k + 8844385 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 8844385) = 13436928 * k + 13266578 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 13266578) = 6718464 * k + 6633289 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 6633289) = 10077696 * k + 9949934 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 9949934) = 5038848 * k + 4974967 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4974967) = 7558272 * k + 7462451 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 7462451) = 11337408 * k + 11193677 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 11193677) = 17006112 * k + 16790516 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16790516) = 8503056 * k + 8395258 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8395258) = 4251528 * k + 4197629 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4197629) = 6377292 * k + 6296444 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6296444) = 3188646 * k + 3148222 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3148222) = 1594323 * k + 1574111 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (64705 + 65536 * k)) - 1 = 339738624 * k + 335431457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 335431457) = 509607936 * k + 503147186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 503147186) = 254803968 * k + 251573593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 251573593) = 382205952 * k + 377360390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 377360390) = 191102976 * k + 188680195 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 188680195) = 286654464 * k + 283020293 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 283020293) = 429981696 * k + 424530440 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 424530440) = 214990848 * k + 212265220 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 212265220) = 107495424 * k + 106132610 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 106132610) = 53747712 * k + 53066305 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 53066305) = 80621568 * k + 79599458 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 79599458) = 40310784 * k + 39799729 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39799729) = 60466176 * k + 59699594 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 59699594) = 30233088 * k + 29849797 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29849797) = 45349632 * k + 44774696 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 44774696) = 22674816 * k + 22387348 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 22387348) = 11337408 * k + 11193674 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 11193674) = 5668704 * k + 5596837 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5596837) = 8503056 * k + 8395256 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8395256) = 4251528 * k + 4197628 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4197628) = 2125764 * k + 2098814 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 2098814) = 1062882 * k + 1049407 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 1049407) = 1594323 * k + 1574111 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_64873 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (64873 + 65536 * k)) = 4782969 * k + 4734593 ∧
    shortcutStep^[22] (9 * (82 + 576 * (64873 + 65536 * k)) - 1) = 4782969 * k + 4734593 := by
  constructor
  · have arg_eq : 82 + 576 * (64873 + 65536 * k) = 37748736 * k + 37366930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37366930) = 18874368 * k + 18683465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18683465) = 28311552 * k + 28025198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 28025198) = 14155776 * k + 14012599 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 14012599) = 21233664 * k + 21018899 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 21018899) = 31850496 * k + 31528349 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31528349) = 47775744 * k + 47292524 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 47292524) = 23887872 * k + 23646262 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23646262) = 11943936 * k + 11823131 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 11823131) = 17915904 * k + 17734697 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 17734697) = 26873856 * k + 26602046 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 26602046) = 13436928 * k + 13301023 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 13301023) = 20155392 * k + 19951535 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 19951535) = 30233088 * k + 29927303 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29927303) = 45349632 * k + 44890955 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 44890955) = 68024448 * k + 67336433 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 67336433) = 102036672 * k + 101004650 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 101004650) = 51018336 * k + 50502325 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 50502325) = 76527504 * k + 75753488 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 75753488) = 38263752 * k + 37876744 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 37876744) = 19131876 * k + 18938372 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 18938372) = 9565938 * k + 9469186 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9469186) = 4782969 * k + 4734593 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (64873 + 65536 * k)) - 1 = 339738624 * k + 336302369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 336302369) = 509607936 * k + 504453554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 504453554) = 254803968 * k + 252226777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 252226777) = 382205952 * k + 378340166 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 378340166) = 191102976 * k + 189170083 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 189170083) = 286654464 * k + 283755125 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 283755125) = 429981696 * k + 425632688 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 425632688) = 214990848 * k + 212816344 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 212816344) = 107495424 * k + 106408172 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 106408172) = 53747712 * k + 53204086 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 53204086) = 26873856 * k + 26602043 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 26602043) = 40310784 * k + 39903065 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 39903065) = 60466176 * k + 59854598 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 59854598) = 30233088 * k + 29927299 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 29927299) = 45349632 * k + 44890949 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 44890949) = 68024448 * k + 67336424 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 67336424) = 34012224 * k + 33668212 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 33668212) = 17006112 * k + 16834106 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16834106) = 8503056 * k + 8417053 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8417053) = 12754584 * k + 12625580 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12625580) = 6377292 * k + 6312790 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6312790) = 3188646 * k + 3156395 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3156395) = 4782969 * k + 4734593 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_65279 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (65279 + 65536 * k)) = 4782969 * k + 4764224 ∧
    shortcutStep^[22] (9 * (82 + 576 * (65279 + 65536 * k)) - 1) = 4782969 * k + 4764224 := by
  constructor
  · have arg_eq : 82 + 576 * (65279 + 65536 * k) = 37748736 * k + 37600786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 37600786) = 18874368 * k + 18800393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 18800393) = 28311552 * k + 28200590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 28200590) = 14155776 * k + 14100295 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 14100295) = 21233664 * k + 21150443 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 21150443) = 31850496 * k + 31725665 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 31725665) = 47775744 * k + 47588498 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 47588498) = 23887872 * k + 23794249 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 23794249) = 35831808 * k + 35691374 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 35691374) = 17915904 * k + 17845687 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 17845687) = 26873856 * k + 26768531 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 26768531) = 40310784 * k + 40152797 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 40152797) = 60466176 * k + 60229196 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 60229196) = 30233088 * k + 30114598 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 30114598) = 15116544 * k + 15057299 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 15057299) = 22674816 * k + 22585949 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 22585949) = 34012224 * k + 33878924 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 33878924) = 17006112 * k + 16939462 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16939462) = 8503056 * k + 8469731 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8469731) = 12754584 * k + 12704597 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 12704597) = 19131876 * k + 19056896 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 19056896) = 9565938 * k + 9528448 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 9528448) = 4782969 * k + 4764224 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (65279 + 65536 * k)) - 1 = 339738624 * k + 338407073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 338407073) = 509607936 * k + 507610610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 507610610) = 254803968 * k + 253805305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 253805305) = 382205952 * k + 380707958 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 380707958) = 191102976 * k + 190353979 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 190353979) = 286654464 * k + 285530969 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 285530969) = 429981696 * k + 428296454 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 428296454) = 214990848 * k + 214148227 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 214148227) = 322486272 * k + 321222341 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 321222341) = 483729408 * k + 481833512 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 481833512) = 241864704 * k + 240916756 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 240916756) = 120932352 * k + 120458378 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 120458378) = 60466176 * k + 60229189 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 60229189) = 90699264 * k + 90343784 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 90343784) = 45349632 * k + 45171892 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 45171892) = 22674816 * k + 22585946 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 22585946) = 11337408 * k + 11292973 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 11292973) = 17006112 * k + 16939460 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 16939460) = 8503056 * k + 8469730 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 8469730) = 4251528 * k + 4234865 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 4234865) = 6377292 * k + 6352298 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 6352298) = 3188646 * k + 3176149 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 3176149) = 4782969 * k + 4764224 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22Q
