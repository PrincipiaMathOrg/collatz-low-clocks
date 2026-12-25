import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, G: new classes mod 32768

lean-e, 2026-12-16. Shard G of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21G

open CollatzConjecture.QBDirectMeeting

theorem meet21_24330 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (24330 + 32768 * k)) = 1594323 * k + 1183781 ∧
    shortcutStep^[21] (9 * (82 + 576 * (24330 + 32768 * k)) - 1) = 1594323 * k + 1183781 := by
  constructor
  · have arg_eq : 82 + 576 * (24330 + 32768 * k) = 18874368 * k + 14014162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14014162) = 9437184 * k + 7007081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7007081) = 14155776 * k + 10510622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10510622) = 7077888 * k + 5255311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5255311) = 10616832 * k + 7882967 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7882967) = 15925248 * k + 11824451 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 11824451) = 23887872 * k + 17736677 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 17736677) = 35831808 * k + 26605016 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 26605016) = 17915904 * k + 13302508 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 13302508) = 8957952 * k + 6651254 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6651254) = 4478976 * k + 3325627 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3325627) = 6718464 * k + 4988441 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4988441) = 10077696 * k + 7482662 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7482662) = 5038848 * k + 3741331 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3741331) = 7558272 * k + 5611997 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5611997) = 11337408 * k + 8417996 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8417996) = 5668704 * k + 4208998 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4208998) = 2834352 * k + 2104499 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2104499) = 4251528 * k + 3156749 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3156749) = 6377292 * k + 4735124 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4735124) = 3188646 * k + 2367562 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2367562) = 1594323 * k + 1183781 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (24330 + 32768 * k)) - 1 = 169869312 * k + 126127457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 126127457) = 254803968 * k + 189191186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 189191186) = 127401984 * k + 94595593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 94595593) = 191102976 * k + 141893390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 141893390) = 95551488 * k + 70946695 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 70946695) = 143327232 * k + 106420043 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 106420043) = 214990848 * k + 159630065 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 159630065) = 322486272 * k + 239445098 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 239445098) = 161243136 * k + 119722549 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 119722549) = 241864704 * k + 179583824 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 179583824) = 120932352 * k + 89791912 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 89791912) = 60466176 * k + 44895956 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 44895956) = 30233088 * k + 22447978 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 22447978) = 15116544 * k + 11223989 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11223989) = 22674816 * k + 16835984 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 16835984) = 11337408 * k + 8417992 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8417992) = 5668704 * k + 4208996 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4208996) = 2834352 * k + 2104498 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2104498) = 1417176 * k + 1052249 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1052249) = 2125764 * k + 1578374 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1578374) = 1062882 * k + 789187 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 789187) = 1594323 * k + 1183781 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_24353 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (24353 + 32768 * k)) = 531441 * k + 394967 ∧
    shortcutStep^[21] (9 * (82 + 576 * (24353 + 32768 * k)) - 1) = 531441 * k + 394967 := by
  constructor
  · have arg_eq : 82 + 576 * (24353 + 32768 * k) = 18874368 * k + 14027410 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14027410) = 9437184 * k + 7013705 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7013705) = 14155776 * k + 10520558 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10520558) = 7077888 * k + 5260279 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5260279) = 10616832 * k + 7890419 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7890419) = 15925248 * k + 11835629 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 11835629) = 23887872 * k + 17753444 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 17753444) = 11943936 * k + 8876722 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 8876722) = 5971968 * k + 4438361 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4438361) = 8957952 * k + 6657542 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6657542) = 4478976 * k + 3328771 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3328771) = 6718464 * k + 4993157 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4993157) = 10077696 * k + 7489736 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7489736) = 5038848 * k + 3744868 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3744868) = 2519424 * k + 1872434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1872434) = 1259712 * k + 936217 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 936217) = 1889568 * k + 1404326 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1404326) = 944784 * k + 702163 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 702163) = 1417176 * k + 1053245 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1053245) = 2125764 * k + 1579868 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1579868) = 1062882 * k + 789934 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 789934) = 531441 * k + 394967 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (24353 + 32768 * k)) - 1 = 169869312 * k + 126246689 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 126246689) = 254803968 * k + 189370034 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 189370034) = 127401984 * k + 94685017 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 94685017) = 191102976 * k + 142027526 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 142027526) = 95551488 * k + 71013763 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 71013763) = 143327232 * k + 106520645 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 106520645) = 214990848 * k + 159780968 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 159780968) = 107495424 * k + 79890484 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 79890484) = 53747712 * k + 39945242 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 39945242) = 26873856 * k + 19972621 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 19972621) = 40310784 * k + 29958932 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 29958932) = 20155392 * k + 14979466 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 14979466) = 10077696 * k + 7489733 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7489733) = 15116544 * k + 11234600 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11234600) = 7558272 * k + 5617300 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5617300) = 3779136 * k + 2808650 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2808650) = 1889568 * k + 1404325 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1404325) = 2834352 * k + 2106488 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2106488) = 1417176 * k + 1053244 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1053244) = 708588 * k + 526622 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 526622) = 354294 * k + 263311 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 263311) = 531441 * k + 394967 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_24714 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (24714 + 32768 * k)) = 1594323 * k + 1202465 ∧
    shortcutStep^[21] (9 * (82 + 576 * (24714 + 32768 * k)) - 1) = 1594323 * k + 1202465 := by
  constructor
  · have arg_eq : 82 + 576 * (24714 + 32768 * k) = 18874368 * k + 14235346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14235346) = 9437184 * k + 7117673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7117673) = 14155776 * k + 10676510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10676510) = 7077888 * k + 5338255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5338255) = 10616832 * k + 8007383 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8007383) = 15925248 * k + 12011075 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12011075) = 23887872 * k + 18016613 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 18016613) = 35831808 * k + 27024920 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 27024920) = 17915904 * k + 13512460 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 13512460) = 8957952 * k + 6756230 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6756230) = 4478976 * k + 3378115 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3378115) = 6718464 * k + 5067173 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5067173) = 10077696 * k + 7600760 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7600760) = 5038848 * k + 3800380 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3800380) = 2519424 * k + 1900190 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1900190) = 1259712 * k + 950095 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 950095) = 1889568 * k + 1425143 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1425143) = 2834352 * k + 2137715 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2137715) = 4251528 * k + 3206573 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3206573) = 6377292 * k + 4809860 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4809860) = 3188646 * k + 2404930 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2404930) = 1594323 * k + 1202465 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (24714 + 32768 * k)) - 1 = 169869312 * k + 128118113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 128118113) = 254803968 * k + 192177170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 192177170) = 127401984 * k + 96088585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 96088585) = 191102976 * k + 144132878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 144132878) = 95551488 * k + 72066439 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 72066439) = 143327232 * k + 108099659 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 108099659) = 214990848 * k + 162149489 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 162149489) = 322486272 * k + 243224234 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 243224234) = 161243136 * k + 121612117 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 121612117) = 241864704 * k + 182418176 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 182418176) = 120932352 * k + 91209088 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 91209088) = 60466176 * k + 45604544 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 45604544) = 30233088 * k + 22802272 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 22802272) = 15116544 * k + 11401136 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11401136) = 7558272 * k + 5700568 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5700568) = 3779136 * k + 2850284 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2850284) = 1889568 * k + 1425142 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1425142) = 944784 * k + 712571 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 712571) = 1417176 * k + 1068857 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1068857) = 2125764 * k + 1603286 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1603286) = 1062882 * k + 801643 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 801643) = 1594323 * k + 1202465 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_24857 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (24857 + 32768 * k)) = 1594323 * k + 1209422 ∧
    shortcutStep^[21] (9 * (82 + 576 * (24857 + 32768 * k)) - 1) = 1594323 * k + 1209422 := by
  constructor
  · have arg_eq : 82 + 576 * (24857 + 32768 * k) = 18874368 * k + 14317714 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14317714) = 9437184 * k + 7158857 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7158857) = 14155776 * k + 10738286 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10738286) = 7077888 * k + 5369143 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5369143) = 10616832 * k + 8053715 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8053715) = 15925248 * k + 12080573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12080573) = 23887872 * k + 18120860 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 18120860) = 11943936 * k + 9060430 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 9060430) = 5971968 * k + 4530215 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4530215) = 8957952 * k + 6795323 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6795323) = 13436928 * k + 10192985 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10192985) = 20155392 * k + 15289478 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 15289478) = 10077696 * k + 7644739 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7644739) = 15116544 * k + 11467109 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11467109) = 22674816 * k + 17200664 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 17200664) = 11337408 * k + 8600332 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8600332) = 5668704 * k + 4300166 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4300166) = 2834352 * k + 2150083 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2150083) = 4251528 * k + 3225125 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3225125) = 6377292 * k + 4837688 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4837688) = 3188646 * k + 2418844 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2418844) = 1594323 * k + 1209422 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (24857 + 32768 * k)) - 1 = 169869312 * k + 128859425 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 128859425) = 254803968 * k + 193289138 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 193289138) = 127401984 * k + 96644569 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 96644569) = 191102976 * k + 144966854 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 144966854) = 95551488 * k + 72483427 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 72483427) = 143327232 * k + 108725141 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 108725141) = 214990848 * k + 163087712 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 163087712) = 107495424 * k + 81543856 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 81543856) = 53747712 * k + 40771928 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 40771928) = 26873856 * k + 20385964 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 20385964) = 13436928 * k + 10192982 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10192982) = 6718464 * k + 5096491 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5096491) = 10077696 * k + 7644737 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7644737) = 15116544 * k + 11467106 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11467106) = 7558272 * k + 5733553 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5733553) = 11337408 * k + 8600330 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8600330) = 5668704 * k + 4300165 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4300165) = 8503056 * k + 6450248 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6450248) = 4251528 * k + 3225124 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3225124) = 2125764 * k + 1612562 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1612562) = 1062882 * k + 806281 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 806281) = 1594323 * k + 1209422 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_25436 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (25436 + 32768 * k)) = 4782969 * k + 3712778 ∧
    shortcutStep^[21] (9 * (82 + 576 * (25436 + 32768 * k)) - 1) = 4782969 * k + 3712778 := by
  constructor
  · have arg_eq : 82 + 576 * (25436 + 32768 * k) = 18874368 * k + 14651218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14651218) = 9437184 * k + 7325609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7325609) = 14155776 * k + 10988414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10988414) = 7077888 * k + 5494207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5494207) = 10616832 * k + 8241311 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8241311) = 15925248 * k + 12361967 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12361967) = 23887872 * k + 18542951 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 18542951) = 35831808 * k + 27814427 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 27814427) = 53747712 * k + 41721641 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 41721641) = 80621568 * k + 62582462 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 62582462) = 40310784 * k + 31291231 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 31291231) = 60466176 * k + 46936847 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 46936847) = 90699264 * k + 70405271 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 70405271) = 136048896 * k + 105607907 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 105607907) = 204073344 * k + 158411861 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (204073344 * k + 158411861) = 306110016 * k + 237617792 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (306110016 * k + 237617792) = 153055008 * k + 118808896 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (153055008 * k + 118808896) = 76527504 * k + 59404448 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (76527504 * k + 59404448) = 38263752 * k + 29702224 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 29702224) = 19131876 * k + 14851112 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 14851112) = 9565938 * k + 7425556 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 7425556) = 4782969 * k + 3712778 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (25436 + 32768 * k)) - 1 = 169869312 * k + 131860961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 131860961) = 254803968 * k + 197791442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 197791442) = 127401984 * k + 98895721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 98895721) = 191102976 * k + 148343582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 148343582) = 95551488 * k + 74171791 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 74171791) = 143327232 * k + 111257687 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 111257687) = 214990848 * k + 166886531 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 166886531) = 322486272 * k + 250329797 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 250329797) = 483729408 * k + 375494696 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 375494696) = 241864704 * k + 187747348 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 187747348) = 120932352 * k + 93873674 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 93873674) = 60466176 * k + 46936837 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 46936837) = 90699264 * k + 70405256 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 70405256) = 45349632 * k + 35202628 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 35202628) = 22674816 * k + 17601314 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 17601314) = 11337408 * k + 8800657 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8800657) = 17006112 * k + 13200986 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 13200986) = 8503056 * k + 6600493 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6600493) = 12754584 * k + 9900740 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 9900740) = 6377292 * k + 4950370 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4950370) = 3188646 * k + 2475185 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2475185) = 4782969 * k + 3712778 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_25507 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (25507 + 32768 * k)) = 1594323 * k + 1241048 ∧
    shortcutStep^[21] (9 * (82 + 576 * (25507 + 32768 * k)) - 1) = 1594323 * k + 1241048 := by
  constructor
  · have arg_eq : 82 + 576 * (25507 + 32768 * k) = 18874368 * k + 14692114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14692114) = 9437184 * k + 7346057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7346057) = 14155776 * k + 11019086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11019086) = 7077888 * k + 5509543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5509543) = 10616832 * k + 8264315 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8264315) = 15925248 * k + 12396473 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12396473) = 23887872 * k + 18594710 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 18594710) = 11943936 * k + 9297355 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 9297355) = 17915904 * k + 13946033 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 13946033) = 26873856 * k + 20919050 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 20919050) = 13436928 * k + 10459525 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10459525) = 20155392 * k + 15689288 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 15689288) = 10077696 * k + 7844644 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7844644) = 5038848 * k + 3922322 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3922322) = 2519424 * k + 1961161 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1961161) = 3779136 * k + 2941742 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2941742) = 1889568 * k + 1470871 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1470871) = 2834352 * k + 2206307 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2206307) = 4251528 * k + 3309461 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3309461) = 6377292 * k + 4964192 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4964192) = 3188646 * k + 2482096 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2482096) = 1594323 * k + 1241048 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (25507 + 32768 * k)) - 1 = 169869312 * k + 132229025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 132229025) = 254803968 * k + 198343538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 198343538) = 127401984 * k + 99171769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 99171769) = 191102976 * k + 148757654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 148757654) = 95551488 * k + 74378827 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 74378827) = 143327232 * k + 111568241 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 111568241) = 214990848 * k + 167352362 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 167352362) = 107495424 * k + 83676181 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 83676181) = 161243136 * k + 125514272 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 125514272) = 80621568 * k + 62757136 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 62757136) = 40310784 * k + 31378568 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 31378568) = 20155392 * k + 15689284 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 15689284) = 10077696 * k + 7844642 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7844642) = 5038848 * k + 3922321 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3922321) = 7558272 * k + 5883482 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5883482) = 3779136 * k + 2941741 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2941741) = 5668704 * k + 4412612 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4412612) = 2834352 * k + 2206306 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2206306) = 1417176 * k + 1103153 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1103153) = 2125764 * k + 1654730 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1654730) = 1062882 * k + 827365 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 827365) = 1594323 * k + 1241048 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_26121 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (26121 + 32768 * k)) = 531441 * k + 423641 ∧
    shortcutStep^[21] (9 * (82 + 576 * (26121 + 32768 * k)) - 1) = 531441 * k + 423641 := by
  constructor
  · have arg_eq : 82 + 576 * (26121 + 32768 * k) = 18874368 * k + 15045778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15045778) = 9437184 * k + 7522889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7522889) = 14155776 * k + 11284334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11284334) = 7077888 * k + 5642167 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5642167) = 10616832 * k + 8463251 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8463251) = 15925248 * k + 12694877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12694877) = 23887872 * k + 19042316 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 19042316) = 11943936 * k + 9521158 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 9521158) = 5971968 * k + 4760579 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4760579) = 8957952 * k + 7140869 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7140869) = 13436928 * k + 10711304 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10711304) = 6718464 * k + 5355652 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5355652) = 3359232 * k + 2677826 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2677826) = 1679616 * k + 1338913 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1338913) = 2519424 * k + 2008370 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2008370) = 1259712 * k + 1004185 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1004185) = 1889568 * k + 1506278 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1506278) = 944784 * k + 753139 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 753139) = 1417176 * k + 1129709 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1129709) = 2125764 * k + 1694564 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1694564) = 1062882 * k + 847282 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 847282) = 531441 * k + 423641 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (26121 + 32768 * k)) - 1 = 169869312 * k + 135412001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 135412001) = 254803968 * k + 203118002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 203118002) = 127401984 * k + 101559001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 101559001) = 191102976 * k + 152338502 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 152338502) = 95551488 * k + 76169251 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 76169251) = 143327232 * k + 114253877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 114253877) = 214990848 * k + 171380816 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 171380816) = 107495424 * k + 85690408 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 85690408) = 53747712 * k + 42845204 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 42845204) = 26873856 * k + 21422602 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 21422602) = 13436928 * k + 10711301 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10711301) = 20155392 * k + 16066952 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 16066952) = 10077696 * k + 8033476 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8033476) = 5038848 * k + 4016738 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4016738) = 2519424 * k + 2008369 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2008369) = 3779136 * k + 3012554 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3012554) = 1889568 * k + 1506277 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1506277) = 2834352 * k + 2259416 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2259416) = 1417176 * k + 1129708 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1129708) = 708588 * k + 564854 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 564854) = 354294 * k + 282427 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 282427) = 531441 * k + 423641 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_26534 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (26534 + 32768 * k)) = 1594323 * k + 1291016 ∧
    shortcutStep^[21] (9 * (82 + 576 * (26534 + 32768 * k)) - 1) = 1594323 * k + 1291016 := by
  constructor
  · have arg_eq : 82 + 576 * (26534 + 32768 * k) = 18874368 * k + 15283666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15283666) = 9437184 * k + 7641833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7641833) = 14155776 * k + 11462750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11462750) = 7077888 * k + 5731375 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5731375) = 10616832 * k + 8597063 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8597063) = 15925248 * k + 12895595 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12895595) = 23887872 * k + 19343393 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 19343393) = 35831808 * k + 29015090 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 29015090) = 17915904 * k + 14507545 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 14507545) = 26873856 * k + 21761318 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 21761318) = 13436928 * k + 10880659 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10880659) = 20155392 * k + 16320989 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 16320989) = 30233088 * k + 24481484 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24481484) = 15116544 * k + 12240742 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12240742) = 7558272 * k + 6120371 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6120371) = 11337408 * k + 9180557 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9180557) = 17006112 * k + 13770836 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 13770836) = 8503056 * k + 6885418 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6885418) = 4251528 * k + 3442709 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3442709) = 6377292 * k + 5164064 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5164064) = 3188646 * k + 2582032 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2582032) = 1594323 * k + 1291016 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (26534 + 32768 * k)) - 1 = 169869312 * k + 137552993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 137552993) = 254803968 * k + 206329490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 206329490) = 127401984 * k + 103164745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 103164745) = 191102976 * k + 154747118 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 154747118) = 95551488 * k + 77373559 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 77373559) = 143327232 * k + 116060339 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 116060339) = 214990848 * k + 174090509 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 174090509) = 322486272 * k + 261135764 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 261135764) = 161243136 * k + 130567882 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 130567882) = 80621568 * k + 65283941 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 65283941) = 120932352 * k + 97925912 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 97925912) = 60466176 * k + 48962956 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 48962956) = 30233088 * k + 24481478 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24481478) = 15116544 * k + 12240739 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12240739) = 22674816 * k + 18361109 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 18361109) = 34012224 * k + 27541664 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 27541664) = 17006112 * k + 13770832 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 13770832) = 8503056 * k + 6885416 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6885416) = 4251528 * k + 3442708 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3442708) = 2125764 * k + 1721354 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1721354) = 1062882 * k + 860677 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 860677) = 1594323 * k + 1291016 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_26689 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (26689 + 32768 * k)) = 1594323 * k + 1298558 ∧
    shortcutStep^[21] (9 * (82 + 576 * (26689 + 32768 * k)) - 1) = 1594323 * k + 1298558 := by
  constructor
  · have arg_eq : 82 + 576 * (26689 + 32768 * k) = 18874368 * k + 15372946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15372946) = 9437184 * k + 7686473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7686473) = 14155776 * k + 11529710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11529710) = 7077888 * k + 5764855 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5764855) = 10616832 * k + 8647283 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8647283) = 15925248 * k + 12970925 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 12970925) = 23887872 * k + 19456388 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 19456388) = 11943936 * k + 9728194 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 9728194) = 5971968 * k + 4864097 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4864097) = 8957952 * k + 7296146 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7296146) = 4478976 * k + 3648073 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3648073) = 6718464 * k + 5472110 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5472110) = 3359232 * k + 2736055 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2736055) = 5038848 * k + 4104083 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4104083) = 7558272 * k + 6156125 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6156125) = 11337408 * k + 9234188 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9234188) = 5668704 * k + 4617094 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4617094) = 2834352 * k + 2308547 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2308547) = 4251528 * k + 3462821 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3462821) = 6377292 * k + 5194232 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5194232) = 3188646 * k + 2597116 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2597116) = 1594323 * k + 1298558 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (26689 + 32768 * k)) - 1 = 169869312 * k + 138356513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 138356513) = 254803968 * k + 207534770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 207534770) = 127401984 * k + 103767385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 103767385) = 191102976 * k + 155651078 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 155651078) = 95551488 * k + 77825539 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 77825539) = 143327232 * k + 116738309 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 116738309) = 214990848 * k + 175107464 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 175107464) = 107495424 * k + 87553732 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 87553732) = 53747712 * k + 43776866 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 43776866) = 26873856 * k + 21888433 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 21888433) = 40310784 * k + 32832650 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 32832650) = 20155392 * k + 16416325 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 16416325) = 30233088 * k + 24624488 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24624488) = 15116544 * k + 12312244 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12312244) = 7558272 * k + 6156122 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6156122) = 3779136 * k + 3078061 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3078061) = 5668704 * k + 4617092 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4617092) = 2834352 * k + 2308546 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2308546) = 1417176 * k + 1154273 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1154273) = 2125764 * k + 1731410 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1731410) = 1062882 * k + 865705 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 865705) = 1594323 * k + 1298558 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_26790 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (26790 + 32768 * k)) = 1594323 * k + 1303472 ∧
    shortcutStep^[21] (9 * (82 + 576 * (26790 + 32768 * k)) - 1) = 1594323 * k + 1303472 := by
  constructor
  · have arg_eq : 82 + 576 * (26790 + 32768 * k) = 18874368 * k + 15431122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15431122) = 9437184 * k + 7715561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7715561) = 14155776 * k + 11573342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11573342) = 7077888 * k + 5786671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5786671) = 10616832 * k + 8680007 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8680007) = 15925248 * k + 13020011 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13020011) = 23887872 * k + 19530017 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 19530017) = 35831808 * k + 29295026 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 29295026) = 17915904 * k + 14647513 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 14647513) = 26873856 * k + 21971270 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 21971270) = 13436928 * k + 10985635 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 10985635) = 20155392 * k + 16478453 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 16478453) = 30233088 * k + 24717680 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24717680) = 15116544 * k + 12358840 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12358840) = 7558272 * k + 6179420 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6179420) = 3779136 * k + 3089710 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3089710) = 1889568 * k + 1544855 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1544855) = 2834352 * k + 2317283 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2317283) = 4251528 * k + 3475925 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3475925) = 6377292 * k + 5213888 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5213888) = 3188646 * k + 2606944 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2606944) = 1594323 * k + 1303472 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (26790 + 32768 * k)) - 1 = 169869312 * k + 138880097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 138880097) = 254803968 * k + 208320146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 208320146) = 127401984 * k + 104160073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 104160073) = 191102976 * k + 156240110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 156240110) = 95551488 * k + 78120055 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 78120055) = 143327232 * k + 117180083 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 117180083) = 214990848 * k + 175770125 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 175770125) = 322486272 * k + 263655188 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 263655188) = 161243136 * k + 131827594 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 131827594) = 80621568 * k + 65913797 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 65913797) = 120932352 * k + 98870696 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 98870696) = 60466176 * k + 49435348 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 49435348) = 30233088 * k + 24717674 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24717674) = 15116544 * k + 12358837 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12358837) = 22674816 * k + 18538256 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 18538256) = 11337408 * k + 9269128 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9269128) = 5668704 * k + 4634564 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4634564) = 2834352 * k + 2317282 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2317282) = 1417176 * k + 1158641 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1158641) = 2125764 * k + 1737962 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1737962) = 1062882 * k + 868981 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 868981) = 1594323 * k + 1303472 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_26940 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (26940 + 32768 * k)) = 4782969 * k + 3932309 ∧
    shortcutStep^[21] (9 * (82 + 576 * (26940 + 32768 * k)) - 1) = 4782969 * k + 3932309 := by
  constructor
  · have arg_eq : 82 + 576 * (26940 + 32768 * k) = 18874368 * k + 15517522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15517522) = 9437184 * k + 7758761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7758761) = 14155776 * k + 11638142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11638142) = 7077888 * k + 5819071 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5819071) = 10616832 * k + 8728607 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8728607) = 15925248 * k + 13092911 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13092911) = 23887872 * k + 19639367 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 19639367) = 35831808 * k + 29459051 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 29459051) = 53747712 * k + 44188577 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 44188577) = 80621568 * k + 66282866 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 66282866) = 40310784 * k + 33141433 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 33141433) = 60466176 * k + 49712150 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 49712150) = 30233088 * k + 24856075 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24856075) = 45349632 * k + 37284113 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 37284113) = 68024448 * k + 55926170 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 55926170) = 34012224 * k + 27963085 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 27963085) = 51018336 * k + 41944628 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 41944628) = 25509168 * k + 20972314 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 20972314) = 12754584 * k + 10486157 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 10486157) = 19131876 * k + 15729236 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 15729236) = 9565938 * k + 7864618 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 7864618) = 4782969 * k + 3932309 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (26940 + 32768 * k)) - 1 = 169869312 * k + 139657697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 139657697) = 254803968 * k + 209486546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 209486546) = 127401984 * k + 104743273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 104743273) = 191102976 * k + 157114910 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 157114910) = 95551488 * k + 78557455 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 78557455) = 143327232 * k + 117836183 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 117836183) = 214990848 * k + 176754275 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 176754275) = 322486272 * k + 265131413 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 265131413) = 483729408 * k + 397697120 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 397697120) = 241864704 * k + 198848560 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 198848560) = 120932352 * k + 99424280 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 99424280) = 60466176 * k + 49712140 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 49712140) = 30233088 * k + 24856070 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 24856070) = 15116544 * k + 12428035 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12428035) = 22674816 * k + 18642053 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 18642053) = 34012224 * k + 27963080 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 27963080) = 17006112 * k + 13981540 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 13981540) = 8503056 * k + 6990770 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6990770) = 4251528 * k + 3495385 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3495385) = 6377292 * k + 5243078 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5243078) = 3188646 * k + 2621539 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2621539) = 4782969 * k + 3932309 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_27601 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (27601 + 32768 * k)) = 531441 * k + 447644 ∧
    shortcutStep^[21] (9 * (82 + 576 * (27601 + 32768 * k)) - 1) = 531441 * k + 447644 := by
  constructor
  · have arg_eq : 82 + 576 * (27601 + 32768 * k) = 18874368 * k + 15898258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 15898258) = 9437184 * k + 7949129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7949129) = 14155776 * k + 11923694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 11923694) = 7077888 * k + 5961847 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5961847) = 10616832 * k + 8942771 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 8942771) = 15925248 * k + 13414157 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13414157) = 23887872 * k + 20121236 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 20121236) = 11943936 * k + 10060618 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10060618) = 5971968 * k + 5030309 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5030309) = 8957952 * k + 7545464 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7545464) = 4478976 * k + 3772732 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3772732) = 2239488 * k + 1886366 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1886366) = 1119744 * k + 943183 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 943183) = 1679616 * k + 1414775 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1414775) = 2519424 * k + 2122163 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2122163) = 3779136 * k + 3183245 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3183245) = 5668704 * k + 4774868 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4774868) = 2834352 * k + 2387434 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2387434) = 1417176 * k + 1193717 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1193717) = 2125764 * k + 1790576 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1790576) = 1062882 * k + 895288 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 895288) = 531441 * k + 447644 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (27601 + 32768 * k)) - 1 = 169869312 * k + 143084321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 143084321) = 254803968 * k + 214626482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 214626482) = 127401984 * k + 107313241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 107313241) = 191102976 * k + 160969862 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 160969862) = 95551488 * k + 80484931 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 80484931) = 143327232 * k + 120727397 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 120727397) = 214990848 * k + 181091096 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 181091096) = 107495424 * k + 90545548 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 90545548) = 53747712 * k + 45272774 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 45272774) = 26873856 * k + 22636387 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 22636387) = 40310784 * k + 33954581 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 33954581) = 60466176 * k + 50931872 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 50931872) = 30233088 * k + 25465936 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 25465936) = 15116544 * k + 12732968 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12732968) = 7558272 * k + 6366484 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6366484) = 3779136 * k + 3183242 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3183242) = 1889568 * k + 1591621 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1591621) = 2834352 * k + 2387432 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2387432) = 1417176 * k + 1193716 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1193716) = 708588 * k + 596858 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 596858) = 354294 * k + 298429 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 298429) = 531441 * k + 447644 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_27858 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (27858 + 32768 * k)) = 1594323 * k + 1355435 ∧
    shortcutStep^[21] (9 * (82 + 576 * (27858 + 32768 * k)) - 1) = 1594323 * k + 1355435 := by
  constructor
  · have arg_eq : 82 + 576 * (27858 + 32768 * k) = 18874368 * k + 16046290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16046290) = 9437184 * k + 8023145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8023145) = 14155776 * k + 12034718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12034718) = 7077888 * k + 6017359 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6017359) = 10616832 * k + 9026039 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9026039) = 15925248 * k + 13539059 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13539059) = 23887872 * k + 20308589 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 20308589) = 35831808 * k + 30462884 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 30462884) = 17915904 * k + 15231442 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 15231442) = 8957952 * k + 7615721 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7615721) = 13436928 * k + 11423582 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 11423582) = 6718464 * k + 5711791 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5711791) = 10077696 * k + 8567687 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8567687) = 15116544 * k + 12851531 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12851531) = 22674816 * k + 19277297 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 19277297) = 34012224 * k + 28915946 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 28915946) = 17006112 * k + 14457973 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 14457973) = 25509168 * k + 21686960 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 21686960) = 12754584 * k + 10843480 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 10843480) = 6377292 * k + 5421740 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5421740) = 3188646 * k + 2710870 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2710870) = 1594323 * k + 1355435 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (27858 + 32768 * k)) - 1 = 169869312 * k + 144416609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 144416609) = 254803968 * k + 216624914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 216624914) = 127401984 * k + 108312457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 108312457) = 191102976 * k + 162468686 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 162468686) = 95551488 * k + 81234343 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 81234343) = 143327232 * k + 121851515 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 121851515) = 214990848 * k + 182777273 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 182777273) = 322486272 * k + 274165910 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 274165910) = 161243136 * k + 137082955 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 137082955) = 241864704 * k + 205624433 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 205624433) = 362797056 * k + 308436650 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 308436650) = 181398528 * k + 154218325 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 154218325) = 272097792 * k + 231327488 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (272097792 * k + 231327488) = 136048896 * k + 115663744 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 115663744) = 68024448 * k + 57831872 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 57831872) = 34012224 * k + 28915936 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 28915936) = 17006112 * k + 14457968 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 14457968) = 8503056 * k + 7228984 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 7228984) = 4251528 * k + 3614492 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3614492) = 2125764 * k + 1807246 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1807246) = 1062882 * k + 903623 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 903623) = 1594323 * k + 1355435 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_27929 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (27929 + 32768 * k)) = 4782969 * k + 4076669 ∧
    shortcutStep^[21] (9 * (82 + 576 * (27929 + 32768 * k)) - 1) = 4782969 * k + 4076669 := by
  constructor
  · have arg_eq : 82 + 576 * (27929 + 32768 * k) = 18874368 * k + 16087186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16087186) = 9437184 * k + 8043593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8043593) = 14155776 * k + 12065390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12065390) = 7077888 * k + 6032695 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6032695) = 10616832 * k + 9049043 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9049043) = 15925248 * k + 13573565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13573565) = 23887872 * k + 20360348 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 20360348) = 11943936 * k + 10180174 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10180174) = 5971968 * k + 5090087 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5090087) = 8957952 * k + 7635131 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7635131) = 13436928 * k + 11452697 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 11452697) = 20155392 * k + 17179046 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 17179046) = 10077696 * k + 8589523 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8589523) = 15116544 * k + 12884285 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12884285) = 22674816 * k + 19326428 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 19326428) = 11337408 * k + 9663214 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9663214) = 5668704 * k + 4831607 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4831607) = 8503056 * k + 7247411 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 7247411) = 12754584 * k + 10871117 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 10871117) = 19131876 * k + 16306676 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 16306676) = 9565938 * k + 8153338 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 8153338) = 4782969 * k + 4076669 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (27929 + 32768 * k)) - 1 = 169869312 * k + 144784673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 144784673) = 254803968 * k + 217177010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 217177010) = 127401984 * k + 108588505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 108588505) = 191102976 * k + 162882758 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 162882758) = 95551488 * k + 81441379 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 81441379) = 143327232 * k + 122162069 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 122162069) = 214990848 * k + 183243104 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 183243104) = 107495424 * k + 91621552 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 91621552) = 53747712 * k + 45810776 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 45810776) = 26873856 * k + 22905388 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 22905388) = 13436928 * k + 11452694 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 11452694) = 6718464 * k + 5726347 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5726347) = 10077696 * k + 8589521 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8589521) = 15116544 * k + 12884282 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 12884282) = 7558272 * k + 6442141 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6442141) = 11337408 * k + 9663212 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9663212) = 5668704 * k + 4831606 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4831606) = 2834352 * k + 2415803 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2415803) = 4251528 * k + 3623705 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3623705) = 6377292 * k + 5435558 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5435558) = 3188646 * k + 2717779 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2717779) = 4782969 * k + 4076669 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_28121 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (28121 + 32768 * k)) = 4782969 * k + 4104695 ∧
    shortcutStep^[21] (9 * (82 + 576 * (28121 + 32768 * k)) - 1) = 4782969 * k + 4104695 := by
  constructor
  · have arg_eq : 82 + 576 * (28121 + 32768 * k) = 18874368 * k + 16197778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16197778) = 9437184 * k + 8098889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8098889) = 14155776 * k + 12148334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12148334) = 7077888 * k + 6074167 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6074167) = 10616832 * k + 9111251 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9111251) = 15925248 * k + 13666877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13666877) = 23887872 * k + 20500316 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 20500316) = 11943936 * k + 10250158 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10250158) = 5971968 * k + 5125079 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5125079) = 8957952 * k + 7687619 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 7687619) = 13436928 * k + 11531429 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 11531429) = 20155392 * k + 17297144 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 17297144) = 10077696 * k + 8648572 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8648572) = 5038848 * k + 4324286 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4324286) = 2519424 * k + 2162143 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2162143) = 3779136 * k + 3243215 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3243215) = 5668704 * k + 4864823 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4864823) = 8503056 * k + 7297235 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 7297235) = 12754584 * k + 10945853 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 10945853) = 19131876 * k + 16418780 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 16418780) = 9565938 * k + 8209390 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 8209390) = 4782969 * k + 4104695 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (28121 + 32768 * k)) - 1 = 169869312 * k + 145780001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 145780001) = 254803968 * k + 218670002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 218670002) = 127401984 * k + 109335001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 109335001) = 191102976 * k + 164002502 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 164002502) = 95551488 * k + 82001251 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 82001251) = 143327232 * k + 123001877 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 123001877) = 214990848 * k + 184502816 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 184502816) = 107495424 * k + 92251408 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 92251408) = 53747712 * k + 46125704 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 46125704) = 26873856 * k + 23062852 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 23062852) = 13436928 * k + 11531426 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 11531426) = 6718464 * k + 5765713 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 5765713) = 10077696 * k + 8648570 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8648570) = 5038848 * k + 4324285 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4324285) = 7558272 * k + 6486428 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6486428) = 3779136 * k + 3243214 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3243214) = 1889568 * k + 1621607 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1621607) = 2834352 * k + 2432411 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2432411) = 4251528 * k + 3648617 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3648617) = 6377292 * k + 5472926 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5472926) = 3188646 * k + 2736463 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2736463) = 4782969 * k + 4104695 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21G
