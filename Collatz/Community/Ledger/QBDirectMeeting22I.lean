import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, I: new classes mod 65536

lean-e, 2026-12-16. Shard I of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22I

open CollatzConjecture.QBDirectMeeting

theorem meet22_27145 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27145 + 65536 * k)) = 4782969 * k + 1981118 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27145 + 65536 * k)) - 1) = 4782969 * k + 1981118 := by
  constructor
  · have arg_eq : 82 + 576 * (27145 + 65536 * k) = 37748736 * k + 15635602 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15635602) = 18874368 * k + 7817801 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7817801) = 28311552 * k + 11726702 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11726702) = 14155776 * k + 5863351 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5863351) = 21233664 * k + 8795027 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8795027) = 31850496 * k + 13192541 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13192541) = 47775744 * k + 19788812 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19788812) = 23887872 * k + 9894406 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9894406) = 11943936 * k + 4947203 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4947203) = 17915904 * k + 7420805 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7420805) = 26873856 * k + 11131208 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11131208) = 13436928 * k + 5565604 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5565604) = 6718464 * k + 2782802 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2782802) = 3359232 * k + 1391401 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1391401) = 5038848 * k + 2087102 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2087102) = 2519424 * k + 1043551 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1043551) = 3779136 * k + 1565327 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1565327) = 5668704 * k + 2347991 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2347991) = 8503056 * k + 3521987 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3521987) = 12754584 * k + 5282981 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5282981) = 19131876 * k + 7924472 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7924472) = 9565938 * k + 3962236 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3962236) = 4782969 * k + 1981118 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27145 + 65536 * k)) - 1 = 339738624 * k + 140720417 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 140720417) = 509607936 * k + 211080626 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 211080626) = 254803968 * k + 105540313 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 105540313) = 382205952 * k + 158310470 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 158310470) = 191102976 * k + 79155235 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79155235) = 286654464 * k + 118732853 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 118732853) = 429981696 * k + 178099280 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 178099280) = 214990848 * k + 89049640 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 89049640) = 107495424 * k + 44524820 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44524820) = 53747712 * k + 22262410 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22262410) = 26873856 * k + 11131205 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11131205) = 40310784 * k + 16696808 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16696808) = 20155392 * k + 8348404 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8348404) = 10077696 * k + 4174202 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4174202) = 5038848 * k + 2087101 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2087101) = 7558272 * k + 3130652 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3130652) = 3779136 * k + 1565326 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1565326) = 1889568 * k + 782663 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 782663) = 2834352 * k + 1173995 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1173995) = 4251528 * k + 1760993 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1760993) = 6377292 * k + 2641490 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2641490) = 3188646 * k + 1320745 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1320745) = 4782969 * k + 1981118 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27312 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27312 + 65536 * k)) = 4782969 * k + 1993304 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27312 + 65536 * k)) - 1) = 4782969 * k + 1993304 := by
  constructor
  · have arg_eq : 82 + 576 * (27312 + 65536 * k) = 37748736 * k + 15731794 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15731794) = 18874368 * k + 7865897 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7865897) = 28311552 * k + 11798846 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11798846) = 14155776 * k + 5899423 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5899423) = 21233664 * k + 8849135 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8849135) = 31850496 * k + 13273703 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13273703) = 47775744 * k + 19910555 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19910555) = 71663616 * k + 29865833 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 29865833) = 107495424 * k + 44798750 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44798750) = 53747712 * k + 22399375 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22399375) = 80621568 * k + 33599063 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 33599063) = 120932352 * k + 50398595 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 50398595) = 181398528 * k + 75597893 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 75597893) = 272097792 * k + 113396840 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 113396840) = 136048896 * k + 56698420 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 56698420) = 68024448 * k + 28349210 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 28349210) = 34012224 * k + 14174605 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14174605) = 51018336 * k + 21261908 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 21261908) = 25509168 * k + 10630954 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10630954) = 12754584 * k + 5315477 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5315477) = 19131876 * k + 7973216 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7973216) = 9565938 * k + 3986608 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3986608) = 4782969 * k + 1993304 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27312 + 65536 * k)) - 1 = 339738624 * k + 141586145 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 141586145) = 509607936 * k + 212379218 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 212379218) = 254803968 * k + 106189609 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 106189609) = 382205952 * k + 159284414 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 159284414) = 191102976 * k + 79642207 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79642207) = 286654464 * k + 119463311 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 119463311) = 429981696 * k + 179194967 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 179194967) = 644972544 * k + 268792451 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 268792451) = 967458816 * k + 403188677 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 403188677) = 1451188224 * k + 604783016 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 604783016) = 725594112 * k + 302391508 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 302391508) = 362797056 * k + 151195754 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 151195754) = 181398528 * k + 75597877 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 75597877) = 272097792 * k + 113396816 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 113396816) = 136048896 * k + 56698408 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 56698408) = 68024448 * k + 28349204 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 28349204) = 34012224 * k + 14174602 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14174602) = 17006112 * k + 7087301 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7087301) = 25509168 * k + 10630952 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10630952) = 12754584 * k + 5315476 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5315476) = 6377292 * k + 2657738 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2657738) = 3188646 * k + 1328869 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1328869) = 4782969 * k + 1993304 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27433 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27433 + 65536 * k)) = 1594323 * k + 667379 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27433 + 65536 * k)) - 1) = 1594323 * k + 667379 := by
  constructor
  · have arg_eq : 82 + 576 * (27433 + 65536 * k) = 37748736 * k + 15801490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15801490) = 18874368 * k + 7900745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7900745) = 28311552 * k + 11851118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11851118) = 14155776 * k + 5925559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5925559) = 21233664 * k + 8888339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8888339) = 31850496 * k + 13332509 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13332509) = 47775744 * k + 19998764 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19998764) = 23887872 * k + 9999382 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9999382) = 11943936 * k + 4999691 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4999691) = 17915904 * k + 7499537 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7499537) = 26873856 * k + 11249306 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11249306) = 13436928 * k + 5624653 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5624653) = 20155392 * k + 8436980 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8436980) = 10077696 * k + 4218490 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4218490) = 5038848 * k + 2109245 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2109245) = 7558272 * k + 3163868 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3163868) = 3779136 * k + 1581934 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1581934) = 1889568 * k + 790967 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 790967) = 2834352 * k + 1186451 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1186451) = 4251528 * k + 1779677 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1779677) = 6377292 * k + 2669516 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2669516) = 3188646 * k + 1334758 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1334758) = 1594323 * k + 667379 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27433 + 65536 * k)) - 1 = 339738624 * k + 142213409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 142213409) = 509607936 * k + 213320114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 213320114) = 254803968 * k + 106660057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 106660057) = 382205952 * k + 159990086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 159990086) = 191102976 * k + 79995043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79995043) = 286654464 * k + 119992565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 119992565) = 429981696 * k + 179988848 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 179988848) = 214990848 * k + 89994424 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 89994424) = 107495424 * k + 44997212 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44997212) = 53747712 * k + 22498606 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22498606) = 26873856 * k + 11249303 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11249303) = 40310784 * k + 16873955 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16873955) = 60466176 * k + 25310933 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 25310933) = 90699264 * k + 37966400 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 37966400) = 45349632 * k + 18983200 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18983200) = 22674816 * k + 9491600 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9491600) = 11337408 * k + 4745800 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4745800) = 5668704 * k + 2372900 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2372900) = 2834352 * k + 1186450 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1186450) = 1417176 * k + 593225 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 593225) = 2125764 * k + 889838 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 889838) = 1062882 * k + 444919 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 444919) = 1594323 * k + 667379 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27590 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27590 + 65536 * k)) = 531441 * k + 223733 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27590 + 65536 * k)) - 1) = 531441 * k + 223733 := by
  constructor
  · have arg_eq : 82 + 576 * (27590 + 65536 * k) = 37748736 * k + 15891922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15891922) = 18874368 * k + 7945961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7945961) = 28311552 * k + 11918942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11918942) = 14155776 * k + 5959471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5959471) = 21233664 * k + 8939207 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8939207) = 31850496 * k + 13408811 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13408811) = 47775744 * k + 20113217 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 20113217) = 71663616 * k + 30169826 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 30169826) = 35831808 * k + 15084913 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 15084913) = 53747712 * k + 22627370 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22627370) = 26873856 * k + 11313685 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11313685) = 40310784 * k + 16970528 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16970528) = 20155392 * k + 8485264 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8485264) = 10077696 * k + 4242632 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4242632) = 5038848 * k + 2121316 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2121316) = 2519424 * k + 1060658 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1060658) = 1259712 * k + 530329 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 530329) = 1889568 * k + 795494 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 795494) = 944784 * k + 397747 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 397747) = 1417176 * k + 596621 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 596621) = 2125764 * k + 894932 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 894932) = 1062882 * k + 447466 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 447466) = 531441 * k + 223733 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27590 + 65536 * k)) - 1 = 339738624 * k + 143027297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 143027297) = 509607936 * k + 214540946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 214540946) = 254803968 * k + 107270473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 107270473) = 382205952 * k + 160905710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 160905710) = 191102976 * k + 80452855 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 80452855) = 286654464 * k + 120679283 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 120679283) = 429981696 * k + 181018925 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 181018925) = 644972544 * k + 271528388 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 271528388) = 322486272 * k + 135764194 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 135764194) = 161243136 * k + 67882097 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 67882097) = 241864704 * k + 101823146 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 101823146) = 120932352 * k + 50911573 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 50911573) = 181398528 * k + 76367360 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 76367360) = 90699264 * k + 38183680 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 38183680) = 45349632 * k + 19091840 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19091840) = 22674816 * k + 9545920 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9545920) = 11337408 * k + 4772960 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4772960) = 5668704 * k + 2386480 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2386480) = 2834352 * k + 1193240 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1193240) = 1417176 * k + 596620 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 596620) = 708588 * k + 298310 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 298310) = 354294 * k + 149155 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 149155) = 531441 * k + 223733 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27715 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27715 + 65536 * k)) = 4782969 * k + 2022716 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27715 + 65536 * k)) - 1) = 4782969 * k + 2022716 := by
  constructor
  · have arg_eq : 82 + 576 * (27715 + 65536 * k) = 37748736 * k + 15963922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15963922) = 18874368 * k + 7981961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7981961) = 28311552 * k + 11972942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11972942) = 14155776 * k + 5986471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5986471) = 21233664 * k + 8979707 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8979707) = 31850496 * k + 13469561 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13469561) = 47775744 * k + 20204342 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 20204342) = 23887872 * k + 10102171 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 10102171) = 35831808 * k + 15153257 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 15153257) = 53747712 * k + 22729886 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22729886) = 26873856 * k + 11364943 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11364943) = 40310784 * k + 17047415 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17047415) = 60466176 * k + 25571123 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 25571123) = 90699264 * k + 38356685 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 38356685) = 136048896 * k + 57535028 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 57535028) = 68024448 * k + 28767514 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 28767514) = 34012224 * k + 14383757 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14383757) = 51018336 * k + 21575636 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 21575636) = 25509168 * k + 10787818 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10787818) = 12754584 * k + 5393909 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5393909) = 19131876 * k + 8090864 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8090864) = 9565938 * k + 4045432 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4045432) = 4782969 * k + 2022716 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27715 + 65536 * k)) - 1 = 339738624 * k + 143675297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 143675297) = 509607936 * k + 215512946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 215512946) = 254803968 * k + 107756473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 107756473) = 382205952 * k + 161634710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 161634710) = 191102976 * k + 80817355 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 80817355) = 286654464 * k + 121226033 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 121226033) = 429981696 * k + 181839050 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 181839050) = 214990848 * k + 90919525 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 90919525) = 322486272 * k + 136379288 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 136379288) = 161243136 * k + 68189644 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 68189644) = 80621568 * k + 34094822 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 34094822) = 40310784 * k + 17047411 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17047411) = 60466176 * k + 25571117 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 25571117) = 90699264 * k + 38356676 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 38356676) = 45349632 * k + 19178338 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19178338) = 22674816 * k + 9589169 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9589169) = 34012224 * k + 14383754 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14383754) = 17006112 * k + 7191877 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7191877) = 25509168 * k + 10787816 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10787816) = 12754584 * k + 5393908 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5393908) = 6377292 * k + 2696954 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2696954) = 3188646 * k + 1348477 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1348477) = 4782969 * k + 2022716 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27724 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27724 + 65536 * k)) = 4782969 * k + 2023373 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27724 + 65536 * k)) - 1) = 4782969 * k + 2023373 := by
  constructor
  · have arg_eq : 82 + 576 * (27724 + 65536 * k) = 37748736 * k + 15969106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15969106) = 18874368 * k + 7984553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7984553) = 28311552 * k + 11976830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11976830) = 14155776 * k + 5988415 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5988415) = 21233664 * k + 8982623 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8982623) = 31850496 * k + 13473935 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13473935) = 47775744 * k + 20210903 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 20210903) = 71663616 * k + 30316355 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 30316355) = 107495424 * k + 45474533 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 45474533) = 161243136 * k + 68211800 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 68211800) = 80621568 * k + 34105900 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 34105900) = 40310784 * k + 17052950 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17052950) = 20155392 * k + 8526475 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8526475) = 30233088 * k + 12789713 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12789713) = 45349632 * k + 19184570 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19184570) = 22674816 * k + 9592285 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9592285) = 34012224 * k + 14388428 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14388428) = 17006112 * k + 7194214 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7194214) = 8503056 * k + 3597107 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3597107) = 12754584 * k + 5395661 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5395661) = 19131876 * k + 8093492 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8093492) = 9565938 * k + 4046746 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4046746) = 4782969 * k + 2023373 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27724 + 65536 * k)) - 1 = 339738624 * k + 143721953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 143721953) = 509607936 * k + 215582930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 215582930) = 254803968 * k + 107791465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 107791465) = 382205952 * k + 161687198 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 161687198) = 191102976 * k + 80843599 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 80843599) = 286654464 * k + 121265399 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 121265399) = 429981696 * k + 181898099 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 181898099) = 644972544 * k + 272847149 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 272847149) = 967458816 * k + 409270724 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 409270724) = 483729408 * k + 204635362 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 204635362) = 241864704 * k + 102317681 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 102317681) = 362797056 * k + 153476522 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 153476522) = 181398528 * k + 76738261 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 76738261) = 272097792 * k + 115107392 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 115107392) = 136048896 * k + 57553696 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 57553696) = 68024448 * k + 28776848 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 28776848) = 34012224 * k + 14388424 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14388424) = 17006112 * k + 7194212 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7194212) = 8503056 * k + 3597106 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3597106) = 4251528 * k + 1798553 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1798553) = 6377292 * k + 2697830 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2697830) = 3188646 * k + 1348915 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1348915) = 4782969 * k + 2023373 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27788 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27788 + 65536 * k)) = 4782969 * k + 2028044 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27788 + 65536 * k)) - 1) = 4782969 * k + 2028044 := by
  constructor
  · have arg_eq : 82 + 576 * (27788 + 65536 * k) = 37748736 * k + 16005970 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 16005970) = 18874368 * k + 8002985 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8002985) = 28311552 * k + 12004478 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12004478) = 14155776 * k + 6002239 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6002239) = 21233664 * k + 9003359 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9003359) = 31850496 * k + 13505039 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13505039) = 47775744 * k + 20257559 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 20257559) = 71663616 * k + 30386339 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 30386339) = 107495424 * k + 45579509 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 45579509) = 161243136 * k + 68369264 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 68369264) = 80621568 * k + 34184632 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 34184632) = 40310784 * k + 17092316 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17092316) = 20155392 * k + 8546158 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8546158) = 10077696 * k + 4273079 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4273079) = 15116544 * k + 6409619 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6409619) = 22674816 * k + 9614429 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9614429) = 34012224 * k + 14421644 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14421644) = 17006112 * k + 7210822 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7210822) = 8503056 * k + 3605411 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3605411) = 12754584 * k + 5408117 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5408117) = 19131876 * k + 8112176 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8112176) = 9565938 * k + 4056088 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4056088) = 4782969 * k + 2028044 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27788 + 65536 * k)) - 1 = 339738624 * k + 144053729 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 144053729) = 509607936 * k + 216080594 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 216080594) = 254803968 * k + 108040297 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 108040297) = 382205952 * k + 162060446 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 162060446) = 191102976 * k + 81030223 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 81030223) = 286654464 * k + 121545335 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 121545335) = 429981696 * k + 182318003 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 182318003) = 644972544 * k + 273477005 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 273477005) = 967458816 * k + 410215508 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 410215508) = 483729408 * k + 205107754 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 205107754) = 241864704 * k + 102553877 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 102553877) = 362797056 * k + 153830816 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 153830816) = 181398528 * k + 76915408 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 76915408) = 90699264 * k + 38457704 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 38457704) = 45349632 * k + 19228852 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19228852) = 22674816 * k + 9614426 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9614426) = 11337408 * k + 4807213 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4807213) = 17006112 * k + 7210820 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7210820) = 8503056 * k + 3605410 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3605410) = 4251528 * k + 1802705 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1802705) = 6377292 * k + 2704058 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2704058) = 3188646 * k + 1352029 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1352029) = 4782969 * k + 2028044 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_28251 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (28251 + 65536 * k)) = 14348907 * k + 6185504 ∧
    shortcutStep^[22] (9 * (82 + 576 * (28251 + 65536 * k)) - 1) = 14348907 * k + 6185504 := by
  constructor
  · have arg_eq : 82 + 576 * (28251 + 65536 * k) = 37748736 * k + 16272658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 16272658) = 18874368 * k + 8136329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8136329) = 28311552 * k + 12204494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12204494) = 14155776 * k + 6102247 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6102247) = 21233664 * k + 9153371 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9153371) = 31850496 * k + 13730057 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13730057) = 47775744 * k + 20595086 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 20595086) = 23887872 * k + 10297543 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 10297543) = 35831808 * k + 15446315 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 15446315) = 53747712 * k + 23169473 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 23169473) = 80621568 * k + 34754210 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 34754210) = 40310784 * k + 17377105 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17377105) = 60466176 * k + 26065658 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26065658) = 30233088 * k + 13032829 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13032829) = 45349632 * k + 19549244 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19549244) = 22674816 * k + 9774622 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9774622) = 11337408 * k + 4887311 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4887311) = 17006112 * k + 7330967 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7330967) = 25509168 * k + 10996451 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10996451) = 38263752 * k + 16494677 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 16494677) = 57395628 * k + 24742016 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 24742016) = 28697814 * k + 12371008 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 12371008) = 14348907 * k + 6185504 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (28251 + 65536 * k)) - 1 = 339738624 * k + 146453921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 146453921) = 509607936 * k + 219680882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 219680882) = 254803968 * k + 109840441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 109840441) = 382205952 * k + 164760662 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 164760662) = 191102976 * k + 82380331 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 82380331) = 286654464 * k + 123570497 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 123570497) = 429981696 * k + 185355746 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 185355746) = 214990848 * k + 92677873 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 92677873) = 322486272 * k + 139016810 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 139016810) = 161243136 * k + 69508405 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 69508405) = 241864704 * k + 104262608 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 104262608) = 120932352 * k + 52131304 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 52131304) = 60466176 * k + 26065652 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26065652) = 30233088 * k + 13032826 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13032826) = 15116544 * k + 6516413 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6516413) = 22674816 * k + 9774620 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9774620) = 11337408 * k + 4887310 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4887310) = 5668704 * k + 2443655 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2443655) = 8503056 * k + 3665483 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3665483) = 12754584 * k + 5498225 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5498225) = 19131876 * k + 8247338 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8247338) = 9565938 * k + 4123669 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4123669) = 14348907 * k + 6185504 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_29030 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (29030 + 65536 * k)) = 14348907 * k + 6356063 ∧
    shortcutStep^[22] (9 * (82 + 576 * (29030 + 65536 * k)) - 1) = 14348907 * k + 6356063 := by
  constructor
  · have arg_eq : 82 + 576 * (29030 + 65536 * k) = 37748736 * k + 16721362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 16721362) = 18874368 * k + 8360681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8360681) = 28311552 * k + 12541022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12541022) = 14155776 * k + 6270511 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6270511) = 21233664 * k + 9405767 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9405767) = 31850496 * k + 14108651 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14108651) = 47775744 * k + 21162977 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21162977) = 71663616 * k + 31744466 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 31744466) = 35831808 * k + 15872233 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 15872233) = 53747712 * k + 23808350 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 23808350) = 26873856 * k + 11904175 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11904175) = 40310784 * k + 17856263 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17856263) = 60466176 * k + 26784395 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26784395) = 90699264 * k + 40176593 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 40176593) = 136048896 * k + 60264890 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 60264890) = 68024448 * k + 30132445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 30132445) = 102036672 * k + 45198668 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 45198668) = 51018336 * k + 22599334 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 22599334) = 25509168 * k + 11299667 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 11299667) = 38263752 * k + 16949501 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 16949501) = 57395628 * k + 25424252 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 25424252) = 28697814 * k + 12712126 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 12712126) = 14348907 * k + 6356063 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (29030 + 65536 * k)) - 1 = 339738624 * k + 150492257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 150492257) = 509607936 * k + 225738386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 225738386) = 254803968 * k + 112869193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 112869193) = 382205952 * k + 169303790 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 169303790) = 191102976 * k + 84651895 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 84651895) = 286654464 * k + 126977843 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 126977843) = 429981696 * k + 190466765 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 190466765) = 644972544 * k + 285700148 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 285700148) = 322486272 * k + 142850074 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 142850074) = 161243136 * k + 71425037 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 71425037) = 241864704 * k + 107137556 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 107137556) = 120932352 * k + 53568778 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 53568778) = 60466176 * k + 26784389 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26784389) = 90699264 * k + 40176584 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 40176584) = 45349632 * k + 20088292 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 20088292) = 22674816 * k + 10044146 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10044146) = 11337408 * k + 5022073 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5022073) = 17006112 * k + 7533110 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7533110) = 8503056 * k + 3766555 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3766555) = 12754584 * k + 5649833 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5649833) = 19131876 * k + 8474750 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8474750) = 9565938 * k + 4237375 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4237375) = 14348907 * k + 6356063 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_29123 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (29123 + 65536 * k)) = 4782969 * k + 2125475 ∧
    shortcutStep^[22] (9 * (82 + 576 * (29123 + 65536 * k)) - 1) = 4782969 * k + 2125475 := by
  constructor
  · have arg_eq : 82 + 576 * (29123 + 65536 * k) = 37748736 * k + 16774930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 16774930) = 18874368 * k + 8387465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8387465) = 28311552 * k + 12581198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12581198) = 14155776 * k + 6290599 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6290599) = 21233664 * k + 9435899 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9435899) = 31850496 * k + 14153849 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14153849) = 47775744 * k + 21230774 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21230774) = 23887872 * k + 10615387 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 10615387) = 35831808 * k + 15923081 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 15923081) = 53747712 * k + 23884622 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 23884622) = 26873856 * k + 11942311 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11942311) = 40310784 * k + 17913467 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17913467) = 60466176 * k + 26870201 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26870201) = 90699264 * k + 40305302 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 40305302) = 45349632 * k + 20152651 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 20152651) = 68024448 * k + 30228977 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 30228977) = 102036672 * k + 45343466 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 45343466) = 51018336 * k + 22671733 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 22671733) = 76527504 * k + 34007600 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 34007600) = 38263752 * k + 17003800 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 17003800) = 19131876 * k + 8501900 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8501900) = 9565938 * k + 4250950 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4250950) = 4782969 * k + 2125475 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (29123 + 65536 * k)) - 1 = 339738624 * k + 150974369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 150974369) = 509607936 * k + 226461554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 226461554) = 254803968 * k + 113230777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 113230777) = 382205952 * k + 169846166 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 169846166) = 191102976 * k + 84923083 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 84923083) = 286654464 * k + 127384625 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 127384625) = 429981696 * k + 191076938 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 191076938) = 214990848 * k + 95538469 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 95538469) = 322486272 * k + 143307704 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 143307704) = 161243136 * k + 71653852 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 71653852) = 80621568 * k + 35826926 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 35826926) = 40310784 * k + 17913463 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 17913463) = 60466176 * k + 26870195 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 26870195) = 90699264 * k + 40305293 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 40305293) = 136048896 * k + 60457940 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 60457940) = 68024448 * k + 30228970 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 30228970) = 34012224 * k + 15114485 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15114485) = 51018336 * k + 22671728 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 22671728) = 25509168 * k + 11335864 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 11335864) = 12754584 * k + 5667932 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5667932) = 6377292 * k + 2833966 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2833966) = 3188646 * k + 1416983 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1416983) = 4782969 * k + 2125475 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_29529 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (29529 + 65536 * k)) = 43046721 * k + 19395956 ∧
    shortcutStep^[22] (9 * (82 + 576 * (29529 + 65536 * k)) - 1) = 43046721 * k + 19395956 := by
  constructor
  · have arg_eq : 82 + 576 * (29529 + 65536 * k) = 37748736 * k + 17008786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17008786) = 18874368 * k + 8504393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8504393) = 28311552 * k + 12756590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12756590) = 14155776 * k + 6378295 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6378295) = 21233664 * k + 9567443 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9567443) = 31850496 * k + 14351165 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14351165) = 47775744 * k + 21526748 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21526748) = 23887872 * k + 10763374 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 10763374) = 11943936 * k + 5381687 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5381687) = 17915904 * k + 8072531 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8072531) = 26873856 * k + 12108797 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12108797) = 40310784 * k + 18163196 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18163196) = 20155392 * k + 9081598 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9081598) = 10077696 * k + 4540799 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4540799) = 15116544 * k + 6811199 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6811199) = 22674816 * k + 10216799 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10216799) = 34012224 * k + 15325199 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15325199) = 51018336 * k + 22987799 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 22987799) = 76527504 * k + 34481699 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 34481699) = 114791256 * k + 51722549 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 51722549) = 172186884 * k + 77583824 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (172186884 * k + 77583824) = 86093442 * k + 38791912 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (86093442 * k + 38791912) = 43046721 * k + 19395956 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (29529 + 65536 * k)) - 1 = 339738624 * k + 153079073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 153079073) = 509607936 * k + 229618610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 229618610) = 254803968 * k + 114809305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 114809305) = 382205952 * k + 172213958 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 172213958) = 191102976 * k + 86106979 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 86106979) = 286654464 * k + 129160469 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 129160469) = 429981696 * k + 193740704 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 193740704) = 214990848 * k + 96870352 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 96870352) = 107495424 * k + 48435176 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 48435176) = 53747712 * k + 24217588 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24217588) = 26873856 * k + 12108794 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12108794) = 13436928 * k + 6054397 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6054397) = 20155392 * k + 9081596 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9081596) = 10077696 * k + 4540798 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4540798) = 5038848 * k + 2270399 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2270399) = 7558272 * k + 3405599 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3405599) = 11337408 * k + 5108399 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5108399) = 17006112 * k + 7662599 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7662599) = 25509168 * k + 11493899 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 11493899) = 38263752 * k + 17240849 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 17240849) = 57395628 * k + 25861274 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 25861274) = 28697814 * k + 12930637 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 12930637) = 43046721 * k + 19395956 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_29578 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (29578 + 65536 * k)) = 1594323 * k + 719561 ∧
    shortcutStep^[22] (9 * (82 + 576 * (29578 + 65536 * k)) - 1) = 1594323 * k + 719561 := by
  constructor
  · have arg_eq : 82 + 576 * (29578 + 65536 * k) = 37748736 * k + 17037010 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17037010) = 18874368 * k + 8518505 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8518505) = 28311552 * k + 12777758 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12777758) = 14155776 * k + 6388879 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6388879) = 21233664 * k + 9583319 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9583319) = 31850496 * k + 14374979 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14374979) = 47775744 * k + 21562469 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21562469) = 71663616 * k + 32343704 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 32343704) = 35831808 * k + 16171852 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16171852) = 17915904 * k + 8085926 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8085926) = 8957952 * k + 4042963 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4042963) = 13436928 * k + 6064445 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6064445) = 20155392 * k + 9096668 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9096668) = 10077696 * k + 4548334 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4548334) = 5038848 * k + 2274167 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2274167) = 7558272 * k + 3411251 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3411251) = 11337408 * k + 5116877 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5116877) = 17006112 * k + 7675316 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7675316) = 8503056 * k + 3837658 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3837658) = 4251528 * k + 1918829 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1918829) = 6377292 * k + 2878244 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2878244) = 3188646 * k + 1439122 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1439122) = 1594323 * k + 719561 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (29578 + 65536 * k)) - 1 = 339738624 * k + 153333089 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 153333089) = 509607936 * k + 229999634 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 229999634) = 254803968 * k + 114999817 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 114999817) = 382205952 * k + 172499726 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 172499726) = 191102976 * k + 86249863 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 86249863) = 286654464 * k + 129374795 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 129374795) = 429981696 * k + 194062193 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 194062193) = 644972544 * k + 291093290 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 291093290) = 322486272 * k + 145546645 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 145546645) = 483729408 * k + 218319968 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 218319968) = 241864704 * k + 109159984 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 109159984) = 120932352 * k + 54579992 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 54579992) = 60466176 * k + 27289996 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 27289996) = 30233088 * k + 13644998 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13644998) = 15116544 * k + 6822499 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6822499) = 22674816 * k + 10233749 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10233749) = 34012224 * k + 15350624 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15350624) = 17006112 * k + 7675312 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7675312) = 8503056 * k + 3837656 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3837656) = 4251528 * k + 1918828 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1918828) = 2125764 * k + 959414 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 959414) = 1062882 * k + 479707 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 479707) = 1594323 * k + 719561 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30051 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30051 + 65536 * k)) = 4782969 * k + 2193203 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30051 + 65536 * k)) - 1) = 4782969 * k + 2193203 := by
  constructor
  · have arg_eq : 82 + 576 * (30051 + 65536 * k) = 37748736 * k + 17309458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17309458) = 18874368 * k + 8654729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8654729) = 28311552 * k + 12982094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12982094) = 14155776 * k + 6491047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6491047) = 21233664 * k + 9736571 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9736571) = 31850496 * k + 14604857 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14604857) = 47775744 * k + 21907286 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21907286) = 23887872 * k + 10953643 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 10953643) = 35831808 * k + 16430465 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16430465) = 53747712 * k + 24645698 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24645698) = 26873856 * k + 12322849 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12322849) = 40310784 * k + 18484274 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18484274) = 20155392 * k + 9242137 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9242137) = 30233088 * k + 13863206 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13863206) = 15116544 * k + 6931603 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6931603) = 22674816 * k + 10397405 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10397405) = 34012224 * k + 15596108 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15596108) = 17006112 * k + 7798054 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7798054) = 8503056 * k + 3899027 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3899027) = 12754584 * k + 5848541 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5848541) = 19131876 * k + 8772812 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8772812) = 9565938 * k + 4386406 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4386406) = 4782969 * k + 2193203 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30051 + 65536 * k)) - 1 = 339738624 * k + 155785121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 155785121) = 509607936 * k + 233677682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 233677682) = 254803968 * k + 116838841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 116838841) = 382205952 * k + 175258262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 175258262) = 191102976 * k + 87629131 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 87629131) = 286654464 * k + 131443697 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 131443697) = 429981696 * k + 197165546 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 197165546) = 214990848 * k + 98582773 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 98582773) = 322486272 * k + 147874160 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 147874160) = 161243136 * k + 73937080 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 73937080) = 80621568 * k + 36968540 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 36968540) = 40310784 * k + 18484270 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18484270) = 20155392 * k + 9242135 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9242135) = 30233088 * k + 13863203 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13863203) = 45349632 * k + 20794805 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 20794805) = 68024448 * k + 31192208 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 31192208) = 34012224 * k + 15596104 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 15596104) = 17006112 * k + 7798052 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7798052) = 8503056 * k + 3899026 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3899026) = 4251528 * k + 1949513 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1949513) = 6377292 * k + 2924270 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2924270) = 3188646 * k + 1462135 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1462135) = 4782969 * k + 2193203 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30090 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30090 + 65536 * k)) = 1594323 * k + 732017 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30090 + 65536 * k)) - 1) = 1594323 * k + 732017 := by
  constructor
  · have arg_eq : 82 + 576 * (30090 + 65536 * k) = 37748736 * k + 17331922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17331922) = 18874368 * k + 8665961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8665961) = 28311552 * k + 12998942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12998942) = 14155776 * k + 6499471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6499471) = 21233664 * k + 9749207 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9749207) = 31850496 * k + 14623811 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14623811) = 47775744 * k + 21935717 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 21935717) = 71663616 * k + 32903576 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 32903576) = 35831808 * k + 16451788 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16451788) = 17915904 * k + 8225894 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 8225894) = 8957952 * k + 4112947 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4112947) = 13436928 * k + 6169421 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6169421) = 20155392 * k + 9254132 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9254132) = 10077696 * k + 4627066 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4627066) = 5038848 * k + 2313533 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2313533) = 7558272 * k + 3470300 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3470300) = 3779136 * k + 1735150 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1735150) = 1889568 * k + 867575 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 867575) = 2834352 * k + 1301363 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1301363) = 4251528 * k + 1952045 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1952045) = 6377292 * k + 2928068 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2928068) = 3188646 * k + 1464034 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1464034) = 1594323 * k + 732017 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30090 + 65536 * k)) - 1 = 339738624 * k + 155987297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 155987297) = 509607936 * k + 233980946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 233980946) = 254803968 * k + 116990473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 116990473) = 382205952 * k + 175485710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 175485710) = 191102976 * k + 87742855 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 87742855) = 286654464 * k + 131614283 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 131614283) = 429981696 * k + 197421425 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 197421425) = 644972544 * k + 296132138 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 296132138) = 322486272 * k + 148066069 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 148066069) = 483729408 * k + 222099104 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 222099104) = 241864704 * k + 111049552 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 111049552) = 120932352 * k + 55524776 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 55524776) = 60466176 * k + 27762388 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 27762388) = 30233088 * k + 13881194 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13881194) = 15116544 * k + 6940597 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6940597) = 22674816 * k + 10410896 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10410896) = 11337408 * k + 5205448 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5205448) = 5668704 * k + 2602724 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2602724) = 2834352 * k + 1301362 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1301362) = 1417176 * k + 650681 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 650681) = 2125764 * k + 976022 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 976022) = 1062882 * k + 488011 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 488011) = 1594323 * k + 732017 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_30307 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (30307 + 65536 * k)) = 4782969 * k + 2211887 ∧
    shortcutStep^[22] (9 * (82 + 576 * (30307 + 65536 * k)) - 1) = 4782969 * k + 2211887 := by
  constructor
  · have arg_eq : 82 + 576 * (30307 + 65536 * k) = 37748736 * k + 17456914 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17456914) = 18874368 * k + 8728457 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8728457) = 28311552 * k + 13092686 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13092686) = 14155776 * k + 6546343 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6546343) = 21233664 * k + 9819515 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9819515) = 31850496 * k + 14729273 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14729273) = 47775744 * k + 22093910 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 22093910) = 23887872 * k + 11046955 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 11046955) = 35831808 * k + 16570433 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 16570433) = 53747712 * k + 24855650 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24855650) = 26873856 * k + 12427825 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12427825) = 40310784 * k + 18641738 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18641738) = 20155392 * k + 9320869 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9320869) = 30233088 * k + 13981304 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13981304) = 15116544 * k + 6990652 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6990652) = 7558272 * k + 3495326 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3495326) = 3779136 * k + 1747663 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1747663) = 5668704 * k + 2621495 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2621495) = 8503056 * k + 3932243 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3932243) = 12754584 * k + 5898365 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5898365) = 19131876 * k + 8847548 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 8847548) = 9565938 * k + 4423774 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4423774) = 4782969 * k + 2211887 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (30307 + 65536 * k)) - 1 = 339738624 * k + 157112225 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 157112225) = 509607936 * k + 235668338 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 235668338) = 254803968 * k + 117834169 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 117834169) = 382205952 * k + 176751254 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 176751254) = 191102976 * k + 88375627 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 88375627) = 286654464 * k + 132563441 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 132563441) = 429981696 * k + 198845162 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 198845162) = 214990848 * k + 99422581 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 99422581) = 322486272 * k + 149133872 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 149133872) = 161243136 * k + 74566936 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 74566936) = 80621568 * k + 37283468 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 37283468) = 40310784 * k + 18641734 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18641734) = 20155392 * k + 9320867 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9320867) = 30233088 * k + 13981301 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13981301) = 45349632 * k + 20971952 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 20971952) = 22674816 * k + 10485976 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 10485976) = 11337408 * k + 5242988 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5242988) = 5668704 * k + 2621494 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2621494) = 2834352 * k + 1310747 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1310747) = 4251528 * k + 1966121 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1966121) = 6377292 * k + 2949182 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2949182) = 3188646 * k + 1474591 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1474591) = 4782969 * k + 2211887 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22I
