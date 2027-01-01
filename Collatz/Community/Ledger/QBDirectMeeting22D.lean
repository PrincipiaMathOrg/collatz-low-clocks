import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, D: new classes mod 65536

lean-e, 2026-12-16. Shard D of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22D

open CollatzConjecture.QBDirectMeeting

theorem meet22_10371 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (10371 + 65536 * k)) = 4782969 * k + 756911 ∧
    shortcutStep^[22] (9 * (82 + 576 * (10371 + 65536 * k)) - 1) = 4782969 * k + 756911 := by
  constructor
  · have arg_eq : 82 + 576 * (10371 + 65536 * k) = 37748736 * k + 5973778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 5973778) = 18874368 * k + 2986889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 2986889) = 28311552 * k + 4480334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4480334) = 14155776 * k + 2240167 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2240167) = 21233664 * k + 3360251 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3360251) = 31850496 * k + 5040377 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5040377) = 47775744 * k + 7560566 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7560566) = 23887872 * k + 3780283 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3780283) = 35831808 * k + 5670425 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 5670425) = 53747712 * k + 8505638 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 8505638) = 26873856 * k + 4252819 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4252819) = 40310784 * k + 6379229 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6379229) = 60466176 * k + 9568844 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9568844) = 30233088 * k + 4784422 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4784422) = 15116544 * k + 2392211 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2392211) = 22674816 * k + 3588317 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3588317) = 34012224 * k + 5382476 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5382476) = 17006112 * k + 2691238 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2691238) = 8503056 * k + 1345619 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1345619) = 12754584 * k + 2018429 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2018429) = 19131876 * k + 3027644 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3027644) = 9565938 * k + 1513822 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1513822) = 4782969 * k + 756911 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (10371 + 65536 * k)) - 1 = 339738624 * k + 53764001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 53764001) = 509607936 * k + 80646002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 80646002) = 254803968 * k + 40323001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 40323001) = 382205952 * k + 60484502 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 60484502) = 191102976 * k + 30242251 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 30242251) = 286654464 * k + 45363377 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 45363377) = 429981696 * k + 68045066 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 68045066) = 214990848 * k + 34022533 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 34022533) = 322486272 * k + 51033800 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 51033800) = 161243136 * k + 25516900 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 25516900) = 80621568 * k + 12758450 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 12758450) = 40310784 * k + 6379225 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6379225) = 60466176 * k + 9568838 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9568838) = 30233088 * k + 4784419 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4784419) = 45349632 * k + 7176629 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 7176629) = 68024448 * k + 10764944 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10764944) = 34012224 * k + 5382472 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5382472) = 17006112 * k + 2691236 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2691236) = 8503056 * k + 1345618 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1345618) = 4251528 * k + 672809 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 672809) = 6377292 * k + 1009214 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1009214) = 3188646 * k + 504607 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 504607) = 4782969 * k + 756911 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10431 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (10431 + 65536 * k)) = 14348907 * k + 2283869 ∧
    shortcutStep^[22] (9 * (82 + 576 * (10431 + 65536 * k)) - 1) = 14348907 * k + 2283869 := by
  constructor
  · have arg_eq : 82 + 576 * (10431 + 65536 * k) = 37748736 * k + 6008338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6008338) = 18874368 * k + 3004169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3004169) = 28311552 * k + 4506254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4506254) = 14155776 * k + 2253127 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2253127) = 21233664 * k + 3379691 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3379691) = 31850496 * k + 5069537 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5069537) = 47775744 * k + 7604306 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7604306) = 23887872 * k + 3802153 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3802153) = 35831808 * k + 5703230 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 5703230) = 17915904 * k + 2851615 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 2851615) = 26873856 * k + 4277423 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4277423) = 40310784 * k + 6416135 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6416135) = 60466176 * k + 9624203 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9624203) = 90699264 * k + 14436305 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 14436305) = 136048896 * k + 21654458 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 21654458) = 68024448 * k + 10827229 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10827229) = 102036672 * k + 16240844 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 16240844) = 51018336 * k + 8120422 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 8120422) = 25509168 * k + 4060211 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 4060211) = 38263752 * k + 6090317 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 6090317) = 57395628 * k + 9135476 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 9135476) = 28697814 * k + 4567738 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 4567738) = 14348907 * k + 2283869 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (10431 + 65536 * k)) - 1 = 339738624 * k + 54075041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 54075041) = 509607936 * k + 81112562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 81112562) = 254803968 * k + 40556281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 40556281) = 382205952 * k + 60834422 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 60834422) = 191102976 * k + 30417211 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 30417211) = 286654464 * k + 45625817 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 45625817) = 429981696 * k + 68438726 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 68438726) = 214990848 * k + 34219363 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 34219363) = 322486272 * k + 51329045 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 51329045) = 483729408 * k + 76993568 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 76993568) = 241864704 * k + 38496784 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 38496784) = 120932352 * k + 19248392 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 19248392) = 60466176 * k + 9624196 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9624196) = 30233088 * k + 4812098 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4812098) = 15116544 * k + 2406049 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2406049) = 22674816 * k + 3609074 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3609074) = 11337408 * k + 1804537 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1804537) = 17006112 * k + 2706806 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2706806) = 8503056 * k + 1353403 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1353403) = 12754584 * k + 2030105 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2030105) = 19131876 * k + 3045158 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3045158) = 9565938 * k + 1522579 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1522579) = 14348907 * k + 2283869 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10532 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (10532 + 65536 * k)) = 14348907 * k + 2305982 ∧
    shortcutStep^[22] (9 * (82 + 576 * (10532 + 65536 * k)) - 1) = 14348907 * k + 2305982 := by
  constructor
  · have arg_eq : 82 + 576 * (10532 + 65536 * k) = 37748736 * k + 6066514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6066514) = 18874368 * k + 3033257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3033257) = 28311552 * k + 4549886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4549886) = 14155776 * k + 2274943 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2274943) = 21233664 * k + 3412415 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3412415) = 31850496 * k + 5118623 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5118623) = 47775744 * k + 7677935 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7677935) = 71663616 * k + 11516903 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 11516903) = 107495424 * k + 17275355 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 17275355) = 161243136 * k + 25913033 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 25913033) = 241864704 * k + 38869550 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 38869550) = 120932352 * k + 19434775 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 19434775) = 181398528 * k + 29152163 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 29152163) = 272097792 * k + 43728245 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 43728245) = 408146688 * k + 65592368 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 65592368) = 204073344 * k + 32796184 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 32796184) = 102036672 * k + 16398092 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 16398092) = 51018336 * k + 8199046 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 8199046) = 25509168 * k + 4099523 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 4099523) = 38263752 * k + 6149285 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 6149285) = 57395628 * k + 9223928 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 9223928) = 28697814 * k + 4611964 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 4611964) = 14348907 * k + 2305982 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (10532 + 65536 * k)) - 1 = 339738624 * k + 54598625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 54598625) = 509607936 * k + 81897938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 81897938) = 254803968 * k + 40948969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 40948969) = 382205952 * k + 61423454 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 61423454) = 191102976 * k + 30711727 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 30711727) = 286654464 * k + 46067591 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 46067591) = 429981696 * k + 69101387 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 69101387) = 644972544 * k + 103652081 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 103652081) = 967458816 * k + 155478122 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 155478122) = 483729408 * k + 77739061 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 77739061) = 725594112 * k + 116608592 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 116608592) = 362797056 * k + 58304296 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 58304296) = 181398528 * k + 29152148 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 29152148) = 90699264 * k + 14576074 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 14576074) = 45349632 * k + 7288037 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 7288037) = 68024448 * k + 10932056 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 10932056) = 34012224 * k + 5466028 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5466028) = 17006112 * k + 2733014 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 2733014) = 8503056 * k + 1366507 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1366507) = 12754584 * k + 2049761 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2049761) = 19131876 * k + 3074642 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3074642) = 9565938 * k + 1537321 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1537321) = 14348907 * k + 2305982 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10627 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (10627 + 65536 * k)) = 4782969 * k + 775595 ∧
    shortcutStep^[22] (9 * (82 + 576 * (10627 + 65536 * k)) - 1) = 4782969 * k + 775595 := by
  constructor
  · have arg_eq : 82 + 576 * (10627 + 65536 * k) = 37748736 * k + 6121234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6121234) = 18874368 * k + 3060617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3060617) = 28311552 * k + 4590926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4590926) = 14155776 * k + 2295463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2295463) = 21233664 * k + 3443195 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3443195) = 31850496 * k + 5164793 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5164793) = 47775744 * k + 7747190 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 7747190) = 23887872 * k + 3873595 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 3873595) = 35831808 * k + 5810393 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 5810393) = 53747712 * k + 8715590 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 8715590) = 26873856 * k + 4357795 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4357795) = 40310784 * k + 6536693 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6536693) = 60466176 * k + 9805040 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9805040) = 30233088 * k + 4902520 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4902520) = 15116544 * k + 2451260 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2451260) = 7558272 * k + 1225630 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1225630) = 3779136 * k + 612815 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 612815) = 5668704 * k + 919223 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 919223) = 8503056 * k + 1378835 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1378835) = 12754584 * k + 2068253 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2068253) = 19131876 * k + 3102380 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3102380) = 9565938 * k + 1551190 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1551190) = 4782969 * k + 775595 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (10627 + 65536 * k)) - 1 = 339738624 * k + 55091105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 55091105) = 509607936 * k + 82636658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 82636658) = 254803968 * k + 41318329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 41318329) = 382205952 * k + 61977494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 61977494) = 191102976 * k + 30988747 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 30988747) = 286654464 * k + 46483121 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 46483121) = 429981696 * k + 69724682 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 69724682) = 214990848 * k + 34862341 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 34862341) = 322486272 * k + 52293512 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 52293512) = 161243136 * k + 26146756 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 26146756) = 80621568 * k + 13073378 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 13073378) = 40310784 * k + 6536689 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6536689) = 60466176 * k + 9805034 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 9805034) = 30233088 * k + 4902517 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 4902517) = 45349632 * k + 7353776 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 7353776) = 22674816 * k + 3676888 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 3676888) = 11337408 * k + 1838444 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1838444) = 5668704 * k + 919222 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 919222) = 2834352 * k + 459611 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 459611) = 4251528 * k + 689417 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 689417) = 6377292 * k + 1034126 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1034126) = 3188646 * k + 517063 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 517063) = 4782969 * k + 775595 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11086 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (11086 + 65536 * k)) = 4782969 * k + 809093 ∧
    shortcutStep^[22] (9 * (82 + 576 * (11086 + 65536 * k)) - 1) = 4782969 * k + 809093 := by
  constructor
  · have arg_eq : 82 + 576 * (11086 + 65536 * k) = 37748736 * k + 6385618 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6385618) = 18874368 * k + 3192809 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3192809) = 28311552 * k + 4789214 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4789214) = 14155776 * k + 2394607 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2394607) = 21233664 * k + 3591911 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3591911) = 31850496 * k + 5387867 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5387867) = 47775744 * k + 8081801 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 8081801) = 71663616 * k + 12122702 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 12122702) = 35831808 * k + 6061351 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 6061351) = 53747712 * k + 9092027 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 9092027) = 80621568 * k + 13638041 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 13638041) = 120932352 * k + 20457062 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 20457062) = 60466176 * k + 10228531 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 10228531) = 90699264 * k + 15342797 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 15342797) = 136048896 * k + 23014196 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 23014196) = 68024448 * k + 11507098 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 11507098) = 34012224 * k + 5753549 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 5753549) = 51018336 * k + 8630324 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 8630324) = 25509168 * k + 4315162 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 4315162) = 12754584 * k + 2157581 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2157581) = 19131876 * k + 3236372 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3236372) = 9565938 * k + 1618186 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1618186) = 4782969 * k + 809093 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (11086 + 65536 * k)) - 1 = 339738624 * k + 57470561 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 57470561) = 509607936 * k + 86205842 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 86205842) = 254803968 * k + 43102921 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 43102921) = 382205952 * k + 64654382 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 64654382) = 191102976 * k + 32327191 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 32327191) = 286654464 * k + 48490787 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 48490787) = 429981696 * k + 72736181 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 72736181) = 644972544 * k + 109104272 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 109104272) = 322486272 * k + 54552136 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 54552136) = 161243136 * k + 27276068 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 27276068) = 80621568 * k + 13638034 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 13638034) = 40310784 * k + 6819017 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6819017) = 60466176 * k + 10228526 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 10228526) = 30233088 * k + 5114263 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5114263) = 45349632 * k + 7671395 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 7671395) = 68024448 * k + 11507093 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 11507093) = 102036672 * k + 17260640 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 17260640) = 51018336 * k + 8630320 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 8630320) = 25509168 * k + 4315160 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 4315160) = 12754584 * k + 2157580 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2157580) = 6377292 * k + 1078790 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1078790) = 3188646 * k + 539395 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 539395) = 4782969 * k + 809093 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11171 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (11171 + 65536 * k)) = 1594323 * k + 271766 ∧
    shortcutStep^[22] (9 * (82 + 576 * (11171 + 65536 * k)) - 1) = 1594323 * k + 271766 := by
  constructor
  · have arg_eq : 82 + 576 * (11171 + 65536 * k) = 37748736 * k + 6434578 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6434578) = 18874368 * k + 3217289 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3217289) = 28311552 * k + 4825934 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 4825934) = 14155776 * k + 2412967 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2412967) = 21233664 * k + 3619451 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3619451) = 31850496 * k + 5429177 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5429177) = 47775744 * k + 8143766 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 8143766) = 23887872 * k + 4071883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4071883) = 35831808 * k + 6107825 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 6107825) = 53747712 * k + 9161738 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 9161738) = 26873856 * k + 4580869 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 4580869) = 40310784 * k + 6871304 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6871304) = 20155392 * k + 3435652 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3435652) = 10077696 * k + 1717826 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1717826) = 5038848 * k + 858913 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 858913) = 7558272 * k + 1288370 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1288370) = 3779136 * k + 644185 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 644185) = 5668704 * k + 966278 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 966278) = 2834352 * k + 483139 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 483139) = 4251528 * k + 724709 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 724709) = 6377292 * k + 1087064 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1087064) = 3188646 * k + 543532 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 543532) = 1594323 * k + 271766 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (11171 + 65536 * k)) - 1 = 339738624 * k + 57911201 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 57911201) = 509607936 * k + 86866802 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 86866802) = 254803968 * k + 43433401 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 43433401) = 382205952 * k + 65150102 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 65150102) = 191102976 * k + 32575051 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 32575051) = 286654464 * k + 48862577 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 48862577) = 429981696 * k + 73293866 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 73293866) = 214990848 * k + 36646933 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 36646933) = 322486272 * k + 54970400 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 54970400) = 161243136 * k + 27485200 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 27485200) = 80621568 * k + 13742600 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 13742600) = 40310784 * k + 6871300 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 6871300) = 20155392 * k + 3435650 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3435650) = 10077696 * k + 1717825 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1717825) = 15116544 * k + 2576738 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2576738) = 7558272 * k + 1288369 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1288369) = 11337408 * k + 1932554 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 1932554) = 5668704 * k + 966277 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 966277) = 8503056 * k + 1449416 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1449416) = 4251528 * k + 724708 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 724708) = 2125764 * k + 362354 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 362354) = 1062882 * k + 181177 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 181177) = 1594323 * k + 271766 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11745 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (11745 + 65536 * k)) = 4782969 * k + 857189 ∧
    shortcutStep^[22] (9 * (82 + 576 * (11745 + 65536 * k)) - 1) = 4782969 * k + 857189 := by
  constructor
  · have arg_eq : 82 + 576 * (11745 + 65536 * k) = 37748736 * k + 6765202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6765202) = 18874368 * k + 3382601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3382601) = 28311552 * k + 5073902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5073902) = 14155776 * k + 2536951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2536951) = 21233664 * k + 3805427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3805427) = 31850496 * k + 5708141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5708141) = 47775744 * k + 8562212 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 8562212) = 23887872 * k + 4281106 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4281106) = 11943936 * k + 2140553 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2140553) = 17915904 * k + 3210830 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3210830) = 8957952 * k + 1605415 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1605415) = 13436928 * k + 2408123 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2408123) = 20155392 * k + 3612185 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3612185) = 30233088 * k + 5418278 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5418278) = 15116544 * k + 2709139 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2709139) = 22674816 * k + 4063709 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4063709) = 34012224 * k + 6095564 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 6095564) = 17006112 * k + 3047782 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3047782) = 8503056 * k + 1523891 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1523891) = 12754584 * k + 2285837 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2285837) = 19131876 * k + 3428756 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3428756) = 9565938 * k + 1714378 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1714378) = 4782969 * k + 857189 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (11745 + 65536 * k)) - 1 = 339738624 * k + 60886817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 60886817) = 509607936 * k + 91330226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 91330226) = 254803968 * k + 45665113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 45665113) = 382205952 * k + 68497670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 68497670) = 191102976 * k + 34248835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 34248835) = 286654464 * k + 51373253 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 51373253) = 429981696 * k + 77059880 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 77059880) = 214990848 * k + 38529940 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 38529940) = 107495424 * k + 19264970 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 19264970) = 53747712 * k + 9632485 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 9632485) = 80621568 * k + 14448728 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 14448728) = 40310784 * k + 7224364 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 7224364) = 20155392 * k + 3612182 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3612182) = 10077696 * k + 1806091 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1806091) = 15116544 * k + 2709137 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2709137) = 22674816 * k + 4063706 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4063706) = 11337408 * k + 2031853 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2031853) = 17006112 * k + 3047780 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3047780) = 8503056 * k + 1523890 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1523890) = 4251528 * k + 761945 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 761945) = 6377292 * k + 1142918 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1142918) = 3188646 * k + 571459 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 571459) = 4782969 * k + 857189 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12001 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (12001 + 65536 * k)) = 4782969 * k + 875873 ∧
    shortcutStep^[22] (9 * (82 + 576 * (12001 + 65536 * k)) - 1) = 4782969 * k + 875873 := by
  constructor
  · have arg_eq : 82 + 576 * (12001 + 65536 * k) = 37748736 * k + 6912658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6912658) = 18874368 * k + 3456329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3456329) = 28311552 * k + 5184494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5184494) = 14155776 * k + 2592247 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2592247) = 21233664 * k + 3888371 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3888371) = 31850496 * k + 5832557 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5832557) = 47775744 * k + 8748836 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 8748836) = 23887872 * k + 4374418 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4374418) = 11943936 * k + 2187209 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2187209) = 17915904 * k + 3280814 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3280814) = 8957952 * k + 1640407 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1640407) = 13436928 * k + 2460611 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2460611) = 20155392 * k + 3690917 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3690917) = 30233088 * k + 5536376 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5536376) = 15116544 * k + 2768188 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2768188) = 7558272 * k + 1384094 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1384094) = 3779136 * k + 692047 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 692047) = 5668704 * k + 1038071 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1038071) = 8503056 * k + 1557107 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1557107) = 12754584 * k + 2335661 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2335661) = 19131876 * k + 3503492 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3503492) = 9565938 * k + 1751746 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1751746) = 4782969 * k + 875873 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (12001 + 65536 * k)) - 1 = 339738624 * k + 62213921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 62213921) = 509607936 * k + 93320882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 93320882) = 254803968 * k + 46660441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 46660441) = 382205952 * k + 69990662 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 69990662) = 191102976 * k + 34995331 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 34995331) = 286654464 * k + 52492997 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 52492997) = 429981696 * k + 78739496 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 78739496) = 214990848 * k + 39369748 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 39369748) = 107495424 * k + 19684874 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 19684874) = 53747712 * k + 9842437 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 9842437) = 80621568 * k + 14763656 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 14763656) = 40310784 * k + 7381828 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 7381828) = 20155392 * k + 3690914 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 3690914) = 10077696 * k + 1845457 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1845457) = 15116544 * k + 2768186 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2768186) = 7558272 * k + 1384093 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1384093) = 11337408 * k + 2076140 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2076140) = 5668704 * k + 1038070 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1038070) = 2834352 * k + 519035 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 519035) = 4251528 * k + 778553 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 778553) = 6377292 * k + 1167830 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1167830) = 3188646 * k + 583915 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 583915) = 4782969 * k + 875873 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12016 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (12016 + 65536 * k)) = 14348907 * k + 2630900 ∧
    shortcutStep^[22] (9 * (82 + 576 * (12016 + 65536 * k)) - 1) = 14348907 * k + 2630900 := by
  constructor
  · have arg_eq : 82 + 576 * (12016 + 65536 * k) = 37748736 * k + 6921298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 6921298) = 18874368 * k + 3460649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3460649) = 28311552 * k + 5190974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5190974) = 14155776 * k + 2595487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2595487) = 21233664 * k + 3893231 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 3893231) = 31850496 * k + 5839847 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 5839847) = 47775744 * k + 8759771 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 8759771) = 71663616 * k + 13139657 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 13139657) = 107495424 * k + 19709486 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 19709486) = 53747712 * k + 9854743 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 9854743) = 80621568 * k + 14782115 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 14782115) = 120932352 * k + 22173173 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 22173173) = 181398528 * k + 33259760 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 33259760) = 90699264 * k + 16629880 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 16629880) = 45349632 * k + 8314940 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 8314940) = 22674816 * k + 4157470 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4157470) = 11337408 * k + 2078735 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2078735) = 17006112 * k + 3118103 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3118103) = 25509168 * k + 4677155 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 4677155) = 38263752 * k + 7015733 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 7015733) = 57395628 * k + 10523600 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 10523600) = 28697814 * k + 5261800 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 5261800) = 14348907 * k + 2630900 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (12016 + 65536 * k)) - 1 = 339738624 * k + 62291681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 62291681) = 509607936 * k + 93437522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 93437522) = 254803968 * k + 46718761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 46718761) = 382205952 * k + 70078142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 70078142) = 191102976 * k + 35039071 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 35039071) = 286654464 * k + 52558607 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 52558607) = 429981696 * k + 78837911 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 78837911) = 644972544 * k + 118256867 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 118256867) = 967458816 * k + 177385301 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 177385301) = 1451188224 * k + 266077952 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 266077952) = 725594112 * k + 133038976 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 133038976) = 362797056 * k + 66519488 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 66519488) = 181398528 * k + 33259744 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 33259744) = 90699264 * k + 16629872 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 16629872) = 45349632 * k + 8314936 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 8314936) = 22674816 * k + 4157468 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4157468) = 11337408 * k + 2078734 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2078734) = 5668704 * k + 1039367 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1039367) = 8503056 * k + 1559051 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1559051) = 12754584 * k + 2338577 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2338577) = 19131876 * k + 3507866 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3507866) = 9565938 * k + 1753933 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1753933) = 14348907 * k + 2630900 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12353 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (12353 + 65536 * k)) = 1594323 * k + 300521 ∧
    shortcutStep^[22] (9 * (82 + 576 * (12353 + 65536 * k)) - 1) = 1594323 * k + 300521 := by
  constructor
  · have arg_eq : 82 + 576 * (12353 + 65536 * k) = 37748736 * k + 7115410 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7115410) = 18874368 * k + 3557705 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3557705) = 28311552 * k + 5336558 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5336558) = 14155776 * k + 2668279 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2668279) = 21233664 * k + 4002419 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4002419) = 31850496 * k + 6003629 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6003629) = 47775744 * k + 9005444 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 9005444) = 23887872 * k + 4502722 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4502722) = 11943936 * k + 2251361 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2251361) = 17915904 * k + 3377042 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3377042) = 8957952 * k + 1688521 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 1688521) = 13436928 * k + 2532782 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2532782) = 6718464 * k + 1266391 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1266391) = 10077696 * k + 1899587 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 1899587) = 15116544 * k + 2849381 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2849381) = 22674816 * k + 4274072 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4274072) = 11337408 * k + 2137036 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2137036) = 5668704 * k + 1068518 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1068518) = 2834352 * k + 534259 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 534259) = 4251528 * k + 801389 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 801389) = 6377292 * k + 1202084 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1202084) = 3188646 * k + 601042 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 601042) = 1594323 * k + 300521 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (12353 + 65536 * k)) - 1 = 339738624 * k + 64038689 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 64038689) = 509607936 * k + 96058034 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 96058034) = 254803968 * k + 48029017 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 48029017) = 382205952 * k + 72043526 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 72043526) = 191102976 * k + 36021763 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 36021763) = 286654464 * k + 54032645 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 54032645) = 429981696 * k + 81048968 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 81048968) = 214990848 * k + 40524484 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 40524484) = 107495424 * k + 20262242 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 20262242) = 53747712 * k + 10131121 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 10131121) = 80621568 * k + 15196682 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 15196682) = 40310784 * k + 7598341 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 7598341) = 60466176 * k + 11397512 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 11397512) = 30233088 * k + 5698756 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5698756) = 15116544 * k + 2849378 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2849378) = 7558272 * k + 1424689 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1424689) = 11337408 * k + 2137034 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2137034) = 5668704 * k + 1068517 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1068517) = 8503056 * k + 1602776 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1602776) = 4251528 * k + 801388 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 801388) = 2125764 * k + 400694 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 400694) = 1062882 * k + 200347 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 200347) = 1594323 * k + 300521 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12454 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (12454 + 65536 * k)) = 1594323 * k + 302978 ∧
    shortcutStep^[22] (9 * (82 + 576 * (12454 + 65536 * k)) - 1) = 1594323 * k + 302978 := by
  constructor
  · have arg_eq : 82 + 576 * (12454 + 65536 * k) = 37748736 * k + 7173586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7173586) = 18874368 * k + 3586793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3586793) = 28311552 * k + 5380190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5380190) = 14155776 * k + 2690095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2690095) = 21233664 * k + 4035143 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4035143) = 31850496 * k + 6052715 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6052715) = 47775744 * k + 9079073 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 9079073) = 71663616 * k + 13618610 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 13618610) = 35831808 * k + 6809305 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 6809305) = 53747712 * k + 10213958 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 10213958) = 26873856 * k + 5106979 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 5106979) = 40310784 * k + 7660469 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 7660469) = 60466176 * k + 11490704 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 11490704) = 30233088 * k + 5745352 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5745352) = 15116544 * k + 2872676 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 2872676) = 7558272 * k + 1436338 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1436338) = 3779136 * k + 718169 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 718169) = 5668704 * k + 1077254 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1077254) = 2834352 * k + 538627 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 538627) = 4251528 * k + 807941 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 807941) = 6377292 * k + 1211912 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1211912) = 3188646 * k + 605956 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 605956) = 1594323 * k + 302978 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (12454 + 65536 * k)) - 1 = 339738624 * k + 64562273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 64562273) = 509607936 * k + 96843410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 96843410) = 254803968 * k + 48421705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 48421705) = 382205952 * k + 72632558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 72632558) = 191102976 * k + 36316279 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 36316279) = 286654464 * k + 54474419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 54474419) = 429981696 * k + 81711629 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 81711629) = 644972544 * k + 122567444 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 122567444) = 322486272 * k + 61283722 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 61283722) = 161243136 * k + 30641861 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 30641861) = 241864704 * k + 45962792 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 45962792) = 120932352 * k + 22981396 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 22981396) = 60466176 * k + 11490698 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 11490698) = 30233088 * k + 5745349 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 5745349) = 45349632 * k + 8618024 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 8618024) = 22674816 * k + 4309012 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4309012) = 11337408 * k + 2154506 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2154506) = 5668704 * k + 1077253 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1077253) = 8503056 * k + 1615880 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1615880) = 4251528 * k + 807940 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 807940) = 2125764 * k + 403970 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 403970) = 1062882 * k + 201985 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 201985) = 1594323 * k + 302978 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_12955 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (12955 + 65536 * k)) = 4782969 * k + 945497 ∧
    shortcutStep^[22] (9 * (82 + 576 * (12955 + 65536 * k)) - 1) = 4782969 * k + 945497 := by
  constructor
  · have arg_eq : 82 + 576 * (12955 + 65536 * k) = 37748736 * k + 7462162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7462162) = 18874368 * k + 3731081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3731081) = 28311552 * k + 5596622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5596622) = 14155776 * k + 2798311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2798311) = 21233664 * k + 4197467 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4197467) = 31850496 * k + 6296201 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6296201) = 47775744 * k + 9444302 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 9444302) = 23887872 * k + 4722151 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4722151) = 35831808 * k + 7083227 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 7083227) = 53747712 * k + 10624841 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 10624841) = 80621568 * k + 15937262 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 15937262) = 40310784 * k + 7968631 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 7968631) = 60466176 * k + 11952947 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 11952947) = 90699264 * k + 17929421 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 17929421) = 136048896 * k + 26894132 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 26894132) = 68024448 * k + 13447066 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 13447066) = 34012224 * k + 6723533 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 6723533) = 51018336 * k + 10085300 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 10085300) = 25509168 * k + 5042650 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5042650) = 12754584 * k + 2521325 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2521325) = 19131876 * k + 3781988 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3781988) = 9565938 * k + 1890994 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1890994) = 4782969 * k + 945497 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (12955 + 65536 * k)) - 1 = 339738624 * k + 67159457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 67159457) = 509607936 * k + 100739186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 100739186) = 254803968 * k + 50369593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 50369593) = 382205952 * k + 75554390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 75554390) = 191102976 * k + 37777195 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 37777195) = 286654464 * k + 56665793 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 56665793) = 429981696 * k + 84998690 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 84998690) = 214990848 * k + 42499345 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 42499345) = 322486272 * k + 63749018 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 63749018) = 161243136 * k + 31874509 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 31874509) = 241864704 * k + 47811764 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 47811764) = 120932352 * k + 23905882 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 23905882) = 60466176 * k + 11952941 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 11952941) = 90699264 * k + 17929412 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 17929412) = 45349632 * k + 8964706 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 8964706) = 22674816 * k + 4482353 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 4482353) = 34012224 * k + 6723530 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 6723530) = 17006112 * k + 3361765 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3361765) = 25509168 * k + 5042648 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5042648) = 12754584 * k + 2521324 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2521324) = 6377292 * k + 1260662 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1260662) = 3188646 * k + 630331 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 630331) = 4782969 * k + 945497 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13289 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (13289 + 65536 * k)) = 14348907 * k + 2909621 ∧
    shortcutStep^[22] (9 * (82 + 576 * (13289 + 65536 * k)) - 1) = 14348907 * k + 2909621 := by
  constructor
  · have arg_eq : 82 + 576 * (13289 + 65536 * k) = 37748736 * k + 7654546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7654546) = 18874368 * k + 3827273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3827273) = 28311552 * k + 5740910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5740910) = 14155776 * k + 2870455 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2870455) = 21233664 * k + 4305683 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4305683) = 31850496 * k + 6458525 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6458525) = 47775744 * k + 9687788 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 9687788) = 23887872 * k + 4843894 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 4843894) = 11943936 * k + 2421947 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 2421947) = 17915904 * k + 3632921 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 3632921) = 26873856 * k + 5449382 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 5449382) = 13436928 * k + 2724691 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 2724691) = 20155392 * k + 4087037 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4087037) = 30233088 * k + 6130556 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6130556) = 15116544 * k + 3065278 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3065278) = 7558272 * k + 1532639 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1532639) = 11337408 * k + 2298959 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2298959) = 17006112 * k + 3448439 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3448439) = 25509168 * k + 5172659 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5172659) = 38263752 * k + 7758989 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 7758989) = 57395628 * k + 11638484 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 11638484) = 28697814 * k + 5819242 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 5819242) = 14348907 * k + 2909621 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (13289 + 65536 * k)) - 1 = 339738624 * k + 68890913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 68890913) = 509607936 * k + 103336370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 103336370) = 254803968 * k + 51668185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 51668185) = 382205952 * k + 77502278 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 77502278) = 191102976 * k + 38751139 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 38751139) = 286654464 * k + 58126709 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 58126709) = 429981696 * k + 87190064 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 87190064) = 214990848 * k + 43595032 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 43595032) = 107495424 * k + 21797516 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 21797516) = 53747712 * k + 10898758 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 10898758) = 26873856 * k + 5449379 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 5449379) = 40310784 * k + 8174069 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8174069) = 60466176 * k + 12261104 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 12261104) = 30233088 * k + 6130552 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6130552) = 15116544 * k + 3065276 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3065276) = 7558272 * k + 1532638 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1532638) = 3779136 * k + 766319 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 766319) = 5668704 * k + 1149479 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1149479) = 8503056 * k + 1724219 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1724219) = 12754584 * k + 2586329 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2586329) = 19131876 * k + 3879494 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3879494) = 9565938 * k + 1939747 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1939747) = 14348907 * k + 2909621 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13422 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (13422 + 65536 * k)) = 4782969 * k + 979580 ∧
    shortcutStep^[22] (9 * (82 + 576 * (13422 + 65536 * k)) - 1) = 4782969 * k + 979580 := by
  constructor
  · have arg_eq : 82 + 576 * (13422 + 65536 * k) = 37748736 * k + 7731154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 7731154) = 18874368 * k + 3865577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 3865577) = 28311552 * k + 5798366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 5798366) = 14155776 * k + 2899183 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 2899183) = 21233664 * k + 4348775 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4348775) = 31850496 * k + 6523163 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6523163) = 47775744 * k + 9784745 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 9784745) = 71663616 * k + 14677118 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 14677118) = 35831808 * k + 7338559 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 7338559) = 53747712 * k + 11007839 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 11007839) = 80621568 * k + 16511759 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 16511759) = 120932352 * k + 24767639 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 24767639) = 181398528 * k + 37151459 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 37151459) = 272097792 * k + 55727189 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 55727189) = 408146688 * k + 83590784 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 83590784) = 204073344 * k + 41795392 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 41795392) = 102036672 * k + 20897696 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 20897696) = 51018336 * k + 10448848 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 10448848) = 25509168 * k + 5224424 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 5224424) = 12754584 * k + 2612212 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2612212) = 6377292 * k + 1306106 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1306106) = 3188646 * k + 653053 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 653053) = 4782969 * k + 979580 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (13422 + 65536 * k)) - 1 = 339738624 * k + 69580385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 69580385) = 509607936 * k + 104370578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 104370578) = 254803968 * k + 52185289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 52185289) = 382205952 * k + 78277934 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 78277934) = 191102976 * k + 39138967 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 39138967) = 286654464 * k + 58708451 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 58708451) = 429981696 * k + 88062677 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 88062677) = 644972544 * k + 132094016 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 132094016) = 322486272 * k + 66047008 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 66047008) = 161243136 * k + 33023504 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 33023504) = 80621568 * k + 16511752 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 16511752) = 40310784 * k + 8255876 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8255876) = 20155392 * k + 4127938 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 4127938) = 10077696 * k + 2063969 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2063969) = 15116544 * k + 3095954 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3095954) = 7558272 * k + 1547977 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1547977) = 11337408 * k + 2321966 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2321966) = 5668704 * k + 1160983 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1160983) = 8503056 * k + 1741475 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1741475) = 12754584 * k + 2612213 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 2612213) = 19131876 * k + 3918320 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 3918320) = 9565938 * k + 1959160 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 1959160) = 4782969 * k + 979580 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_13966 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (13966 + 65536 * k)) = 1594323 * k + 339761 ∧
    shortcutStep^[22] (9 * (82 + 576 * (13966 + 65536 * k)) - 1) = 1594323 * k + 339761 := by
  constructor
  · have arg_eq : 82 + 576 * (13966 + 65536 * k) = 37748736 * k + 8044498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 8044498) = 18874368 * k + 4022249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 4022249) = 28311552 * k + 6033374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 6033374) = 14155776 * k + 3016687 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3016687) = 21233664 * k + 4525031 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 4525031) = 31850496 * k + 6787547 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 6787547) = 47775744 * k + 10181321 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 10181321) = 71663616 * k + 15271982 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 15271982) = 35831808 * k + 7635991 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 7635991) = 53747712 * k + 11453987 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 11453987) = 80621568 * k + 17180981 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 17180981) = 120932352 * k + 25771472 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 25771472) = 60466176 * k + 12885736 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 12885736) = 30233088 * k + 6442868 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 6442868) = 15116544 * k + 3221434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 3221434) = 7558272 * k + 1610717 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 1610717) = 11337408 * k + 2416076 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 2416076) = 5668704 * k + 1208038 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1208038) = 2834352 * k + 604019 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 604019) = 4251528 * k + 906029 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 906029) = 6377292 * k + 1359044 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1359044) = 3188646 * k + 679522 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 679522) = 1594323 * k + 339761 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (13966 + 65536 * k)) - 1 = 339738624 * k + 72400481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 72400481) = 509607936 * k + 108600722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 108600722) = 254803968 * k + 54300361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 54300361) = 382205952 * k + 81450542 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 81450542) = 191102976 * k + 40725271 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 40725271) = 286654464 * k + 61087907 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 61087907) = 429981696 * k + 91631861 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 91631861) = 644972544 * k + 137447792 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 137447792) = 322486272 * k + 68723896 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 68723896) = 161243136 * k + 34361948 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 34361948) = 80621568 * k + 17180974 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 17180974) = 40310784 * k + 8590487 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 8590487) = 60466176 * k + 12885731 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 12885731) = 90699264 * k + 19328597 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 19328597) = 136048896 * k + 28992896 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 28992896) = 68024448 * k + 14496448 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 14496448) = 34012224 * k + 7248224 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 7248224) = 17006112 * k + 3624112 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 3624112) = 8503056 * k + 1812056 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 1812056) = 4251528 * k + 906028 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 906028) = 2125764 * k + 453014 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 453014) = 1062882 * k + 226507 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 226507) = 1594323 * k + 339761 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22D
