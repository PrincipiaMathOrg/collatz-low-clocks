import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, L: new classes mod 65536

lean-e, 2026-12-16. Shard L of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22L

open CollatzConjecture.QBDirectMeeting

theorem meet22_38566 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (38566 + 65536 * k)) = 1594323 * k + 938216 ∧
    shortcutStep^[22] (9 * (82 + 576 * (38566 + 65536 * k)) - 1) = 1594323 * k + 938216 := by
  constructor
  · have arg_eq : 82 + 576 * (38566 + 65536 * k) = 37748736 * k + 22214098 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 22214098) = 18874368 * k + 11107049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11107049) = 28311552 * k + 16660574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16660574) = 14155776 * k + 8330287 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8330287) = 21233664 * k + 12495431 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12495431) = 31850496 * k + 18743147 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18743147) = 47775744 * k + 28114721 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 28114721) = 71663616 * k + 42172082 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 42172082) = 35831808 * k + 21086041 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 21086041) = 53747712 * k + 31629062 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 31629062) = 26873856 * k + 15814531 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 15814531) = 40310784 * k + 23721797 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 23721797) = 60466176 * k + 35582696 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 35582696) = 30233088 * k + 17791348 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 17791348) = 15116544 * k + 8895674 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8895674) = 7558272 * k + 4447837 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4447837) = 11337408 * k + 6671756 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6671756) = 5668704 * k + 3335878 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3335878) = 2834352 * k + 1667939 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1667939) = 4251528 * k + 2501909 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2501909) = 6377292 * k + 3752864 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3752864) = 3188646 * k + 1876432 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1876432) = 1594323 * k + 938216 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (38566 + 65536 * k)) - 1 = 339738624 * k + 199926881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 199926881) = 509607936 * k + 299890322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 299890322) = 254803968 * k + 149945161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 149945161) = 382205952 * k + 224917742 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 224917742) = 191102976 * k + 112458871 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 112458871) = 286654464 * k + 168688307 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 168688307) = 429981696 * k + 253032461 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 253032461) = 644972544 * k + 379548692 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 379548692) = 322486272 * k + 189774346 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 189774346) = 161243136 * k + 94887173 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 94887173) = 241864704 * k + 142330760 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 142330760) = 120932352 * k + 71165380 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 71165380) = 60466176 * k + 35582690 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 35582690) = 30233088 * k + 17791345 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 17791345) = 45349632 * k + 26687018 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 26687018) = 22674816 * k + 13343509 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13343509) = 34012224 * k + 20015264 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20015264) = 17006112 * k + 10007632 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10007632) = 8503056 * k + 5003816 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5003816) = 4251528 * k + 2501908 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2501908) = 2125764 * k + 1250954 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1250954) = 1062882 * k + 625477 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 625477) = 1594323 * k + 938216 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_39342 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (39342 + 65536 * k)) = 43046721 * k + 25841531 ∧
    shortcutStep^[22] (9 * (82 + 576 * (39342 + 65536 * k)) - 1) = 43046721 * k + 25841531 := by
  constructor
  · have arg_eq : 82 + 576 * (39342 + 65536 * k) = 37748736 * k + 22661074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 22661074) = 18874368 * k + 11330537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11330537) = 28311552 * k + 16995806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16995806) = 14155776 * k + 8497903 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8497903) = 21233664 * k + 12746855 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12746855) = 31850496 * k + 19120283 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19120283) = 47775744 * k + 28680425 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 28680425) = 71663616 * k + 43020638 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 43020638) = 35831808 * k + 21510319 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 21510319) = 53747712 * k + 32265479 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 32265479) = 80621568 * k + 48398219 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 48398219) = 120932352 * k + 72597329 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 72597329) = 181398528 * k + 108895994 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 108895994) = 90699264 * k + 54447997 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 54447997) = 136048896 * k + 81671996 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 81671996) = 68024448 * k + 40835998 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 40835998) = 34012224 * k + 20417999 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20417999) = 51018336 * k + 30626999 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 30626999) = 76527504 * k + 45940499 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 45940499) = 114791256 * k + 68910749 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 68910749) = 172186884 * k + 103366124 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (172186884 * k + 103366124) = 86093442 * k + 51683062 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (86093442 * k + 51683062) = 43046721 * k + 25841531 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (39342 + 65536 * k)) - 1 = 339738624 * k + 203949665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 203949665) = 509607936 * k + 305924498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 305924498) = 254803968 * k + 152962249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 152962249) = 382205952 * k + 229443374 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 229443374) = 191102976 * k + 114721687 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 114721687) = 286654464 * k + 172082531 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 172082531) = 429981696 * k + 258123797 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 258123797) = 644972544 * k + 387185696 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 387185696) = 322486272 * k + 193592848 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 193592848) = 161243136 * k + 96796424 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 96796424) = 80621568 * k + 48398212 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 48398212) = 40310784 * k + 24199106 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24199106) = 20155392 * k + 12099553 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12099553) = 30233088 * k + 18149330 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18149330) = 15116544 * k + 9074665 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9074665) = 22674816 * k + 13611998 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13611998) = 11337408 * k + 6805999 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6805999) = 17006112 * k + 10208999 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10208999) = 25509168 * k + 15313499 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 15313499) = 38263752 * k + 22970249 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 22970249) = 57395628 * k + 34455374 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 34455374) = 28697814 * k + 17227687 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 17227687) = 43046721 * k + 25841531 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_39753 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (39753 + 65536 * k)) = 4782969 * k + 2901278 ∧
    shortcutStep^[22] (9 * (82 + 576 * (39753 + 65536 * k)) - 1) = 4782969 * k + 2901278 := by
  constructor
  · have arg_eq : 82 + 576 * (39753 + 65536 * k) = 37748736 * k + 22897810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 22897810) = 18874368 * k + 11448905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11448905) = 28311552 * k + 17173358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17173358) = 14155776 * k + 8586679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8586679) = 21233664 * k + 12880019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12880019) = 31850496 * k + 19320029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19320029) = 47775744 * k + 28980044 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 28980044) = 23887872 * k + 14490022 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 14490022) = 11943936 * k + 7245011 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7245011) = 17915904 * k + 10867517 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 10867517) = 26873856 * k + 16301276 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16301276) = 13436928 * k + 8150638 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8150638) = 6718464 * k + 4075319 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4075319) = 10077696 * k + 6112979 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6112979) = 15116544 * k + 9169469 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9169469) = 22674816 * k + 13754204 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13754204) = 11337408 * k + 6877102 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6877102) = 5668704 * k + 3438551 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3438551) = 8503056 * k + 5157827 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5157827) = 12754584 * k + 7736741 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7736741) = 19131876 * k + 11605112 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11605112) = 9565938 * k + 5802556 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5802556) = 4782969 * k + 2901278 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (39753 + 65536 * k)) - 1 = 339738624 * k + 206080289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 206080289) = 509607936 * k + 309120434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 309120434) = 254803968 * k + 154560217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 154560217) = 382205952 * k + 231840326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 231840326) = 191102976 * k + 115920163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 115920163) = 286654464 * k + 173880245 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 173880245) = 429981696 * k + 260820368 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 260820368) = 214990848 * k + 130410184 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 130410184) = 107495424 * k + 65205092 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 65205092) = 53747712 * k + 32602546 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 32602546) = 26873856 * k + 16301273 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16301273) = 40310784 * k + 24451910 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24451910) = 20155392 * k + 12225955 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12225955) = 30233088 * k + 18338933 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18338933) = 45349632 * k + 27508400 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27508400) = 22674816 * k + 13754200 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13754200) = 11337408 * k + 6877100 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6877100) = 5668704 * k + 3438550 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3438550) = 2834352 * k + 1719275 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1719275) = 4251528 * k + 2578913 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2578913) = 6377292 * k + 3868370 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3868370) = 3188646 * k + 1934185 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1934185) = 4782969 * k + 2901278 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_40038 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (40038 + 65536 * k)) = 4782969 * k + 2922077 ∧
    shortcutStep^[22] (9 * (82 + 576 * (40038 + 65536 * k)) - 1) = 4782969 * k + 2922077 := by
  constructor
  · have arg_eq : 82 + 576 * (40038 + 65536 * k) = 37748736 * k + 23061970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23061970) = 18874368 * k + 11530985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11530985) = 28311552 * k + 17296478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17296478) = 14155776 * k + 8648239 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8648239) = 21233664 * k + 12972359 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12972359) = 31850496 * k + 19458539 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19458539) = 47775744 * k + 29187809 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 29187809) = 71663616 * k + 43781714 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 43781714) = 35831808 * k + 21890857 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 21890857) = 53747712 * k + 32836286 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 32836286) = 26873856 * k + 16418143 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16418143) = 40310784 * k + 24627215 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24627215) = 60466176 * k + 36940823 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 36940823) = 90699264 * k + 55411235 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 55411235) = 136048896 * k + 83116853 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 83116853) = 204073344 * k + 124675280 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 124675280) = 102036672 * k + 62337640 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 62337640) = 51018336 * k + 31168820 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 31168820) = 25509168 * k + 15584410 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 15584410) = 12754584 * k + 7792205 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7792205) = 19131876 * k + 11688308 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11688308) = 9565938 * k + 5844154 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5844154) = 4782969 * k + 2922077 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (40038 + 65536 * k)) - 1 = 339738624 * k + 207557729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 207557729) = 509607936 * k + 311336594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 311336594) = 254803968 * k + 155668297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 155668297) = 382205952 * k + 233502446 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 233502446) = 191102976 * k + 116751223 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 116751223) = 286654464 * k + 175126835 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 175126835) = 429981696 * k + 262690253 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 262690253) = 644972544 * k + 394035380 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 394035380) = 322486272 * k + 197017690 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 197017690) = 161243136 * k + 98508845 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 98508845) = 241864704 * k + 147763268 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 147763268) = 120932352 * k + 73881634 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 73881634) = 60466176 * k + 36940817 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 36940817) = 90699264 * k + 55411226 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 55411226) = 45349632 * k + 27705613 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27705613) = 68024448 * k + 41558420 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 41558420) = 34012224 * k + 20779210 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20779210) = 17006112 * k + 10389605 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10389605) = 25509168 * k + 15584408 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 15584408) = 12754584 * k + 7792204 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7792204) = 6377292 * k + 3896102 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3896102) = 3188646 * k + 1948051 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1948051) = 4782969 * k + 2922077 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_40041 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (40041 + 65536 * k)) = 1594323 * k + 974099 ∧
    shortcutStep^[22] (9 * (82 + 576 * (40041 + 65536 * k)) - 1) = 1594323 * k + 974099 := by
  constructor
  · have arg_eq : 82 + 576 * (40041 + 65536 * k) = 37748736 * k + 23063698 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23063698) = 18874368 * k + 11531849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11531849) = 28311552 * k + 17297774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17297774) = 14155776 * k + 8648887 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8648887) = 21233664 * k + 12973331 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12973331) = 31850496 * k + 19459997 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19459997) = 47775744 * k + 29189996 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 29189996) = 23887872 * k + 14594998 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 14594998) = 11943936 * k + 7297499 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7297499) = 17915904 * k + 10946249 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 10946249) = 26873856 * k + 16419374 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16419374) = 13436928 * k + 8209687 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8209687) = 20155392 * k + 12314531 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12314531) = 30233088 * k + 18471797 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18471797) = 45349632 * k + 27707696 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27707696) = 22674816 * k + 13853848 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13853848) = 11337408 * k + 6926924 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6926924) = 5668704 * k + 3463462 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3463462) = 2834352 * k + 1731731 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1731731) = 4251528 * k + 2597597 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2597597) = 6377292 * k + 3896396 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3896396) = 3188646 * k + 1948198 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1948198) = 1594323 * k + 974099 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (40041 + 65536 * k)) - 1 = 339738624 * k + 207573281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 207573281) = 509607936 * k + 311359922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 311359922) = 254803968 * k + 155679961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 155679961) = 382205952 * k + 233519942 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 233519942) = 191102976 * k + 116759971 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 116759971) = 286654464 * k + 175139957 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 175139957) = 429981696 * k + 262709936 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 262709936) = 214990848 * k + 131354968 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 131354968) = 107495424 * k + 65677484 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 65677484) = 53747712 * k + 32838742 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 32838742) = 26873856 * k + 16419371 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16419371) = 40310784 * k + 24629057 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24629057) = 60466176 * k + 36943586 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 36943586) = 30233088 * k + 18471793 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18471793) = 45349632 * k + 27707690 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27707690) = 22674816 * k + 13853845 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13853845) = 34012224 * k + 20780768 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20780768) = 17006112 * k + 10390384 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10390384) = 8503056 * k + 5195192 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5195192) = 4251528 * k + 2597596 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2597596) = 2125764 * k + 1298798 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1298798) = 1062882 * k + 649399 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 649399) = 1594323 * k + 974099 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_40137 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (40137 + 65536 * k)) = 4782969 * k + 2929304 ∧
    shortcutStep^[22] (9 * (82 + 576 * (40137 + 65536 * k)) - 1) = 4782969 * k + 2929304 := by
  constructor
  · have arg_eq : 82 + 576 * (40137 + 65536 * k) = 37748736 * k + 23118994 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23118994) = 18874368 * k + 11559497 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11559497) = 28311552 * k + 17339246 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17339246) = 14155776 * k + 8669623 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8669623) = 21233664 * k + 13004435 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13004435) = 31850496 * k + 19506653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19506653) = 47775744 * k + 29259980 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 29259980) = 23887872 * k + 14629990 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 14629990) = 11943936 * k + 7314995 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7314995) = 17915904 * k + 10972493 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 10972493) = 26873856 * k + 16458740 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16458740) = 13436928 * k + 8229370 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8229370) = 6718464 * k + 4114685 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4114685) = 10077696 * k + 6172028 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6172028) = 5038848 * k + 3086014 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3086014) = 2519424 * k + 1543007 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1543007) = 3779136 * k + 2314511 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2314511) = 5668704 * k + 3471767 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3471767) = 8503056 * k + 5207651 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5207651) = 12754584 * k + 7811477 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7811477) = 19131876 * k + 11717216 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11717216) = 9565938 * k + 5858608 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5858608) = 4782969 * k + 2929304 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (40137 + 65536 * k)) - 1 = 339738624 * k + 208070945 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 208070945) = 509607936 * k + 312106418 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 312106418) = 254803968 * k + 156053209 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 156053209) = 382205952 * k + 234079814 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 234079814) = 191102976 * k + 117039907 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 117039907) = 286654464 * k + 175559861 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 175559861) = 429981696 * k + 263339792 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 263339792) = 214990848 * k + 131669896 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 131669896) = 107495424 * k + 65834948 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 65834948) = 53747712 * k + 32917474 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 32917474) = 26873856 * k + 16458737 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16458737) = 40310784 * k + 24688106 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24688106) = 20155392 * k + 12344053 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12344053) = 30233088 * k + 18516080 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18516080) = 15116544 * k + 9258040 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9258040) = 7558272 * k + 4629020 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4629020) = 3779136 * k + 2314510 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2314510) = 1889568 * k + 1157255 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1157255) = 2834352 * k + 1735883 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1735883) = 4251528 * k + 2603825 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2603825) = 6377292 * k + 3905738 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3905738) = 3188646 * k + 1952869 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1952869) = 4782969 * k + 2929304 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_40432 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (40432 + 65536 * k)) = 4782969 * k + 2950832 ∧
    shortcutStep^[22] (9 * (82 + 576 * (40432 + 65536 * k)) - 1) = 4782969 * k + 2950832 := by
  constructor
  · have arg_eq : 82 + 576 * (40432 + 65536 * k) = 37748736 * k + 23288914 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23288914) = 18874368 * k + 11644457 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11644457) = 28311552 * k + 17466686 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17466686) = 14155776 * k + 8733343 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8733343) = 21233664 * k + 13100015 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13100015) = 31850496 * k + 19650023 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19650023) = 47775744 * k + 29475035 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 29475035) = 71663616 * k + 44212553 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 44212553) = 107495424 * k + 66318830 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 66318830) = 53747712 * k + 33159415 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 33159415) = 80621568 * k + 49739123 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 49739123) = 120932352 * k + 74608685 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 74608685) = 181398528 * k + 111913028 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 111913028) = 90699264 * k + 55956514 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 55956514) = 45349632 * k + 27978257 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27978257) = 68024448 * k + 41967386 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 41967386) = 34012224 * k + 20983693 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20983693) = 51018336 * k + 31475540 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 31475540) = 25509168 * k + 15737770 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 15737770) = 12754584 * k + 7868885 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7868885) = 19131876 * k + 11803328 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11803328) = 9565938 * k + 5901664 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5901664) = 4782969 * k + 2950832 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (40432 + 65536 * k)) - 1 = 339738624 * k + 209600225 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 209600225) = 509607936 * k + 314400338 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 314400338) = 254803968 * k + 157200169 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 157200169) = 382205952 * k + 235800254 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 235800254) = 191102976 * k + 117900127 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 117900127) = 286654464 * k + 176850191 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 176850191) = 429981696 * k + 265275287 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 265275287) = 644972544 * k + 397912931 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 397912931) = 967458816 * k + 596869397 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 596869397) = 1451188224 * k + 895304096 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 895304096) = 725594112 * k + 447652048 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 447652048) = 362797056 * k + 223826024 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 223826024) = 181398528 * k + 111913012 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 111913012) = 90699264 * k + 55956506 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 55956506) = 45349632 * k + 27978253 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27978253) = 68024448 * k + 41967380 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 41967380) = 34012224 * k + 20983690 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20983690) = 17006112 * k + 10491845 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10491845) = 25509168 * k + 15737768 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 15737768) = 12754584 * k + 7868884 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7868884) = 6377292 * k + 3934442 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3934442) = 3188646 * k + 1967221 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1967221) = 4782969 * k + 2950832 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_41788 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (41788 + 65536 * k)) = 4782969 * k + 3049796 ∧
    shortcutStep^[22] (9 * (82 + 576 * (41788 + 65536 * k)) - 1) = 4782969 * k + 3049796 := by
  constructor
  · have arg_eq : 82 + 576 * (41788 + 65536 * k) = 37748736 * k + 24069970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24069970) = 18874368 * k + 12034985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12034985) = 28311552 * k + 18052478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18052478) = 14155776 * k + 9026239 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9026239) = 21233664 * k + 13539359 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13539359) = 31850496 * k + 20309039 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20309039) = 47775744 * k + 30463559 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 30463559) = 71663616 * k + 45695339 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 45695339) = 107495424 * k + 68543009 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 68543009) = 161243136 * k + 102814514 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 102814514) = 80621568 * k + 51407257 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 51407257) = 120932352 * k + 77110886 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 77110886) = 60466176 * k + 38555443 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 38555443) = 90699264 * k + 57833165 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 57833165) = 136048896 * k + 86749748 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 86749748) = 68024448 * k + 43374874 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 43374874) = 34012224 * k + 21687437 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 21687437) = 51018336 * k + 32531156 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 32531156) = 25509168 * k + 16265578 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 16265578) = 12754584 * k + 8132789 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8132789) = 19131876 * k + 12199184 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 12199184) = 9565938 * k + 6099592 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6099592) = 4782969 * k + 3049796 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (41788 + 65536 * k)) - 1 = 339738624 * k + 216629729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 216629729) = 509607936 * k + 324944594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 324944594) = 254803968 * k + 162472297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 162472297) = 382205952 * k + 243708446 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 243708446) = 191102976 * k + 121854223 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 121854223) = 286654464 * k + 182781335 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 182781335) = 429981696 * k + 274172003 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 274172003) = 644972544 * k + 411258005 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 411258005) = 967458816 * k + 616887008 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 616887008) = 483729408 * k + 308443504 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 308443504) = 241864704 * k + 154221752 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 154221752) = 120932352 * k + 77110876 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 77110876) = 60466176 * k + 38555438 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 38555438) = 30233088 * k + 19277719 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19277719) = 45349632 * k + 28916579 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 28916579) = 68024448 * k + 43374869 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 43374869) = 102036672 * k + 65062304 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 65062304) = 51018336 * k + 32531152 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 32531152) = 25509168 * k + 16265576 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 16265576) = 12754584 * k + 8132788 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8132788) = 6377292 * k + 4066394 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4066394) = 3188646 * k + 2033197 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2033197) = 4782969 * k + 3049796 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_42633 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (42633 + 65536 * k)) = 531441 * k + 345719 ∧
    shortcutStep^[22] (9 * (82 + 576 * (42633 + 65536 * k)) - 1) = 531441 * k + 345719 := by
  constructor
  · have arg_eq : 82 + 576 * (42633 + 65536 * k) = 37748736 * k + 24556690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24556690) = 18874368 * k + 12278345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12278345) = 28311552 * k + 18417518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18417518) = 14155776 * k + 9208759 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9208759) = 21233664 * k + 13813139 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13813139) = 31850496 * k + 20719709 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20719709) = 47775744 * k + 31079564 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31079564) = 23887872 * k + 15539782 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 15539782) = 11943936 * k + 7769891 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7769891) = 17915904 * k + 11654837 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 11654837) = 26873856 * k + 17482256 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17482256) = 13436928 * k + 8741128 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8741128) = 6718464 * k + 4370564 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4370564) = 3359232 * k + 2185282 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2185282) = 1679616 * k + 1092641 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1092641) = 2519424 * k + 1638962 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1638962) = 1259712 * k + 819481 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 819481) = 1889568 * k + 1229222 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1229222) = 944784 * k + 614611 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 614611) = 1417176 * k + 921917 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 921917) = 2125764 * k + 1382876 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1382876) = 1062882 * k + 691438 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 691438) = 531441 * k + 345719 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (42633 + 65536 * k)) - 1 = 339738624 * k + 221010209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 221010209) = 509607936 * k + 331515314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 331515314) = 254803968 * k + 165757657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 165757657) = 382205952 * k + 248636486 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 248636486) = 191102976 * k + 124318243 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 124318243) = 286654464 * k + 186477365 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 186477365) = 429981696 * k + 279716048 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 279716048) = 214990848 * k + 139858024 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 139858024) = 107495424 * k + 69929012 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 69929012) = 53747712 * k + 34964506 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 34964506) = 26873856 * k + 17482253 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17482253) = 40310784 * k + 26223380 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26223380) = 20155392 * k + 13111690 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13111690) = 10077696 * k + 6555845 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6555845) = 15116544 * k + 9833768 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9833768) = 7558272 * k + 4916884 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4916884) = 3779136 * k + 2458442 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2458442) = 1889568 * k + 1229221 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1229221) = 2834352 * k + 1843832 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1843832) = 1417176 * k + 921916 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 921916) = 708588 * k + 460958 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 460958) = 354294 * k + 230479 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 230479) = 531441 * k + 345719 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_42643 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (42643 + 65536 * k)) = 531441 * k + 345800 ∧
    shortcutStep^[22] (9 * (82 + 576 * (42643 + 65536 * k)) - 1) = 531441 * k + 345800 := by
  constructor
  · have arg_eq : 82 + 576 * (42643 + 65536 * k) = 37748736 * k + 24562450 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24562450) = 18874368 * k + 12281225 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12281225) = 28311552 * k + 18421838 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18421838) = 14155776 * k + 9210919 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9210919) = 21233664 * k + 13816379 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13816379) = 31850496 * k + 20724569 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20724569) = 47775744 * k + 31086854 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31086854) = 23887872 * k + 15543427 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 15543427) = 35831808 * k + 23315141 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 23315141) = 53747712 * k + 34972712 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 34972712) = 26873856 * k + 17486356 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17486356) = 13436928 * k + 8743178 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8743178) = 6718464 * k + 4371589 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4371589) = 10077696 * k + 6557384 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6557384) = 5038848 * k + 3278692 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3278692) = 2519424 * k + 1639346 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1639346) = 1259712 * k + 819673 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 819673) = 1889568 * k + 1229510 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1229510) = 944784 * k + 614755 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 614755) = 1417176 * k + 922133 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 922133) = 2125764 * k + 1383200 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1383200) = 1062882 * k + 691600 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 691600) = 531441 * k + 345800 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (42643 + 65536 * k)) - 1 = 339738624 * k + 221062049 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 221062049) = 509607936 * k + 331593074 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 331593074) = 254803968 * k + 165796537 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 165796537) = 382205952 * k + 248694806 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 248694806) = 191102976 * k + 124347403 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 124347403) = 286654464 * k + 186521105 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 186521105) = 429981696 * k + 279781658 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 279781658) = 214990848 * k + 139890829 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 139890829) = 322486272 * k + 209836244 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 209836244) = 161243136 * k + 104918122 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 104918122) = 80621568 * k + 52459061 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 52459061) = 120932352 * k + 78688592 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 78688592) = 60466176 * k + 39344296 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 39344296) = 30233088 * k + 19672148 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19672148) = 15116544 * k + 9836074 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9836074) = 7558272 * k + 4918037 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4918037) = 11337408 * k + 7377056 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7377056) = 5668704 * k + 3688528 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3688528) = 2834352 * k + 1844264 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1844264) = 1417176 * k + 922132 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 922132) = 708588 * k + 461066 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 461066) = 354294 * k + 230533 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 230533) = 531441 * k + 345800 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_42762 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (42762 + 65536 * k)) = 1594323 * k + 1040294 ∧
    shortcutStep^[22] (9 * (82 + 576 * (42762 + 65536 * k)) - 1) = 1594323 * k + 1040294 := by
  constructor
  · have arg_eq : 82 + 576 * (42762 + 65536 * k) = 37748736 * k + 24630994 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24630994) = 18874368 * k + 12315497 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12315497) = 28311552 * k + 18473246 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18473246) = 14155776 * k + 9236623 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9236623) = 21233664 * k + 13854935 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13854935) = 31850496 * k + 20782403 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20782403) = 47775744 * k + 31173605 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31173605) = 71663616 * k + 46760408 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 46760408) = 35831808 * k + 23380204 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 23380204) = 17915904 * k + 11690102 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 11690102) = 8957952 * k + 5845051 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5845051) = 13436928 * k + 8767577 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8767577) = 20155392 * k + 13151366 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13151366) = 10077696 * k + 6575683 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6575683) = 15116544 * k + 9863525 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9863525) = 22674816 * k + 14795288 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14795288) = 11337408 * k + 7397644 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7397644) = 5668704 * k + 3698822 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3698822) = 2834352 * k + 1849411 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1849411) = 4251528 * k + 2774117 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2774117) = 6377292 * k + 4161176 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4161176) = 3188646 * k + 2080588 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2080588) = 1594323 * k + 1040294 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (42762 + 65536 * k)) - 1 = 339738624 * k + 221678945 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 221678945) = 509607936 * k + 332518418 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 332518418) = 254803968 * k + 166259209 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 166259209) = 382205952 * k + 249388814 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 249388814) = 191102976 * k + 124694407 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 124694407) = 286654464 * k + 187041611 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 187041611) = 429981696 * k + 280562417 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 280562417) = 644972544 * k + 420843626 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 420843626) = 322486272 * k + 210421813 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 210421813) = 483729408 * k + 315632720 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 315632720) = 241864704 * k + 157816360 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 157816360) = 120932352 * k + 78908180 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 78908180) = 60466176 * k + 39454090 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 39454090) = 30233088 * k + 19727045 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19727045) = 45349632 * k + 29590568 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 29590568) = 22674816 * k + 14795284 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14795284) = 11337408 * k + 7397642 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7397642) = 5668704 * k + 3698821 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3698821) = 8503056 * k + 5548232 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5548232) = 4251528 * k + 2774116 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2774116) = 2125764 * k + 1387058 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1387058) = 1062882 * k + 693529 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 693529) = 1594323 * k + 1040294 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_43011 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (43011 + 65536 * k)) = 14348907 * k + 9417161 ∧
    shortcutStep^[22] (9 * (82 + 576 * (43011 + 65536 * k)) - 1) = 14348907 * k + 9417161 := by
  constructor
  · have arg_eq : 82 + 576 * (43011 + 65536 * k) = 37748736 * k + 24774418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24774418) = 18874368 * k + 12387209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12387209) = 28311552 * k + 18580814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18580814) = 14155776 * k + 9290407 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9290407) = 21233664 * k + 13935611 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13935611) = 31850496 * k + 20903417 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20903417) = 47775744 * k + 31355126 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31355126) = 23887872 * k + 15677563 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 15677563) = 35831808 * k + 23516345 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 23516345) = 53747712 * k + 35274518 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 35274518) = 26873856 * k + 17637259 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17637259) = 40310784 * k + 26455889 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26455889) = 60466176 * k + 39683834 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 39683834) = 30233088 * k + 19841917 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19841917) = 45349632 * k + 29762876 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 29762876) = 22674816 * k + 14881438 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14881438) = 11337408 * k + 7440719 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7440719) = 17006112 * k + 11161079 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11161079) = 25509168 * k + 16741619 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 16741619) = 38263752 * k + 25112429 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 25112429) = 57395628 * k + 37668644 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 37668644) = 28697814 * k + 18834322 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 18834322) = 14348907 * k + 9417161 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (43011 + 65536 * k)) - 1 = 339738624 * k + 222969761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 222969761) = 509607936 * k + 334454642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 334454642) = 254803968 * k + 167227321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 167227321) = 382205952 * k + 250840982 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 250840982) = 191102976 * k + 125420491 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 125420491) = 286654464 * k + 188130737 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 188130737) = 429981696 * k + 282196106 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 282196106) = 214990848 * k + 141098053 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 141098053) = 322486272 * k + 211647080 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 211647080) = 161243136 * k + 105823540 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 105823540) = 80621568 * k + 52911770 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 52911770) = 40310784 * k + 26455885 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26455885) = 60466176 * k + 39683828 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 39683828) = 30233088 * k + 19841914 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19841914) = 15116544 * k + 9920957 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9920957) = 22674816 * k + 14881436 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14881436) = 11337408 * k + 7440718 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7440718) = 5668704 * k + 3720359 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3720359) = 8503056 * k + 5580539 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5580539) = 12754584 * k + 8370809 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8370809) = 19131876 * k + 12556214 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 12556214) = 9565938 * k + 6278107 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6278107) = 14348907 * k + 9417161 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_43235 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (43235 + 65536 * k)) = 4782969 * k + 3155402 ∧
    shortcutStep^[22] (9 * (82 + 576 * (43235 + 65536 * k)) - 1) = 4782969 * k + 3155402 := by
  constructor
  · have arg_eq : 82 + 576 * (43235 + 65536 * k) = 37748736 * k + 24903442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24903442) = 18874368 * k + 12451721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12451721) = 28311552 * k + 18677582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18677582) = 14155776 * k + 9338791 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9338791) = 21233664 * k + 14008187 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14008187) = 31850496 * k + 21012281 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21012281) = 47775744 * k + 31518422 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31518422) = 23887872 * k + 15759211 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 15759211) = 35831808 * k + 23638817 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 23638817) = 53747712 * k + 35458226 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 35458226) = 26873856 * k + 17729113 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17729113) = 40310784 * k + 26593670 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26593670) = 20155392 * k + 13296835 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13296835) = 30233088 * k + 19945253 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19945253) = 45349632 * k + 29917880 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 29917880) = 22674816 * k + 14958940 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14958940) = 11337408 * k + 7479470 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7479470) = 5668704 * k + 3739735 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3739735) = 8503056 * k + 5609603 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5609603) = 12754584 * k + 8414405 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8414405) = 19131876 * k + 12621608 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 12621608) = 9565938 * k + 6310804 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6310804) = 4782969 * k + 3155402 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (43235 + 65536 * k)) - 1 = 339738624 * k + 224130977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 224130977) = 509607936 * k + 336196466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 336196466) = 254803968 * k + 168098233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 168098233) = 382205952 * k + 252147350 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 252147350) = 191102976 * k + 126073675 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 126073675) = 286654464 * k + 189110513 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 189110513) = 429981696 * k + 283665770 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 283665770) = 214990848 * k + 141832885 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 141832885) = 322486272 * k + 212749328 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 212749328) = 161243136 * k + 106374664 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 106374664) = 80621568 * k + 53187332 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 53187332) = 40310784 * k + 26593666 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26593666) = 20155392 * k + 13296833 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13296833) = 30233088 * k + 19945250 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19945250) = 15116544 * k + 9972625 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9972625) = 22674816 * k + 14958938 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14958938) = 11337408 * k + 7479469 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7479469) = 17006112 * k + 11219204 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11219204) = 8503056 * k + 5609602 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5609602) = 4251528 * k + 2804801 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2804801) = 6377292 * k + 4207202 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4207202) = 3188646 * k + 2103601 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2103601) = 4782969 * k + 3155402 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_43486 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (43486 + 65536 * k)) = 1594323 * k + 1057907 ∧
    shortcutStep^[22] (9 * (82 + 576 * (43486 + 65536 * k)) - 1) = 1594323 * k + 1057907 := by
  constructor
  · have arg_eq : 82 + 576 * (43486 + 65536 * k) = 37748736 * k + 25048018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25048018) = 18874368 * k + 12524009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12524009) = 28311552 * k + 18786014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18786014) = 14155776 * k + 9393007 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9393007) = 21233664 * k + 14089511 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14089511) = 31850496 * k + 21134267 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21134267) = 47775744 * k + 31701401 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 31701401) = 71663616 * k + 47552102 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 47552102) = 35831808 * k + 23776051 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 23776051) = 53747712 * k + 35664077 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 35664077) = 80621568 * k + 53496116 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 53496116) = 40310784 * k + 26748058 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26748058) = 20155392 * k + 13374029 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13374029) = 30233088 * k + 20061044 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20061044) = 15116544 * k + 10030522 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10030522) = 7558272 * k + 5015261 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5015261) = 11337408 * k + 7522892 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7522892) = 5668704 * k + 3761446 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3761446) = 2834352 * k + 1880723 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1880723) = 4251528 * k + 2821085 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2821085) = 6377292 * k + 4231628 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4231628) = 3188646 * k + 2115814 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2115814) = 1594323 * k + 1057907 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (43486 + 65536 * k)) - 1 = 339738624 * k + 225432161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 225432161) = 509607936 * k + 338148242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 338148242) = 254803968 * k + 169074121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 169074121) = 382205952 * k + 253611182 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 253611182) = 191102976 * k + 126805591 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 126805591) = 286654464 * k + 190208387 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 190208387) = 429981696 * k + 285312581 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 285312581) = 644972544 * k + 427968872 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 427968872) = 322486272 * k + 213984436 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 213984436) = 161243136 * k + 106992218 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 106992218) = 80621568 * k + 53496109 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 53496109) = 120932352 * k + 80244164 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 80244164) = 60466176 * k + 40122082 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 40122082) = 30233088 * k + 20061041 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20061041) = 45349632 * k + 30091562 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 30091562) = 22674816 * k + 15045781 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 15045781) = 34012224 * k + 22568672 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 22568672) = 17006112 * k + 11284336 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11284336) = 8503056 * k + 5642168 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5642168) = 4251528 * k + 2821084 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2821084) = 2125764 * k + 1410542 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1410542) = 1062882 * k + 705271 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 705271) = 1594323 * k + 1057907 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_44014 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (44014 + 65536 * k)) = 4782969 * k + 3212255 ∧
    shortcutStep^[22] (9 * (82 + 576 * (44014 + 65536 * k)) - 1) = 4782969 * k + 3212255 := by
  constructor
  · have arg_eq : 82 + 576 * (44014 + 65536 * k) = 37748736 * k + 25352146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25352146) = 18874368 * k + 12676073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12676073) = 28311552 * k + 19014110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19014110) = 14155776 * k + 9507055 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9507055) = 21233664 * k + 14260583 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14260583) = 31850496 * k + 21390875 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21390875) = 47775744 * k + 32086313 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 32086313) = 71663616 * k + 48129470 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 48129470) = 35831808 * k + 24064735 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 24064735) = 53747712 * k + 36097103 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 36097103) = 80621568 * k + 54145655 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 54145655) = 120932352 * k + 81218483 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 81218483) = 181398528 * k + 121827725 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 121827725) = 272097792 * k + 182741588 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 182741588) = 136048896 * k + 91370794 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 91370794) = 68024448 * k + 45685397 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 45685397) = 102036672 * k + 68528096 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 68528096) = 51018336 * k + 34264048 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 34264048) = 25509168 * k + 17132024 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 17132024) = 12754584 * k + 8566012 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8566012) = 6377292 * k + 4283006 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4283006) = 3188646 * k + 2141503 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2141503) = 4782969 * k + 3212255 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (44014 + 65536 * k)) - 1 = 339738624 * k + 228169313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 228169313) = 509607936 * k + 342253970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 342253970) = 254803968 * k + 171126985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 171126985) = 382205952 * k + 256690478 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 256690478) = 191102976 * k + 128345239 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 128345239) = 286654464 * k + 192517859 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 192517859) = 429981696 * k + 288776789 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 288776789) = 644972544 * k + 433165184 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 433165184) = 322486272 * k + 216582592 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 216582592) = 161243136 * k + 108291296 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 108291296) = 80621568 * k + 54145648 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 54145648) = 40310784 * k + 27072824 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27072824) = 20155392 * k + 13536412 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13536412) = 10077696 * k + 6768206 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6768206) = 5038848 * k + 3384103 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3384103) = 7558272 * k + 5076155 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5076155) = 11337408 * k + 7614233 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7614233) = 17006112 * k + 11421350 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11421350) = 8503056 * k + 5710675 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5710675) = 12754584 * k + 8566013 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8566013) = 19131876 * k + 12849020 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 12849020) = 9565938 * k + 6424510 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6424510) = 4782969 * k + 3212255 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22L
