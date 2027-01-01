import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, F: new classes mod 65536

lean-e, 2026-12-16. Shard F of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22F

open CollatzConjecture.QBDirectMeeting

theorem meet22_18373 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18373 + 65536 * k)) = 177147 * k + 49664 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18373 + 65536 * k)) - 1) = 177147 * k + 49664 := by
  constructor
  · have arg_eq : 82 + 576 * (18373 + 65536 * k) = 37748736 * k + 10582930 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10582930) = 18874368 * k + 5291465 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5291465) = 28311552 * k + 7937198 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7937198) = 14155776 * k + 3968599 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3968599) = 21233664 * k + 5952899 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5952899) = 31850496 * k + 8929349 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8929349) = 47775744 * k + 13394024 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13394024) = 23887872 * k + 6697012 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6697012) = 11943936 * k + 3348506 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3348506) = 5971968 * k + 1674253 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 1674253) = 8957952 * k + 2511380 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2511380) = 4478976 * k + 1255690 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1255690) = 2239488 * k + 627845 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 627845) = 3359232 * k + 941768 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 941768) = 1679616 * k + 470884 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 470884) = 839808 * k + 235442 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 235442) = 419904 * k + 117721 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (419904 * k + 117721) = 629856 * k + 176582 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 176582) = 314928 * k + 88291 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 88291) = 472392 * k + 132437 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 132437) = 708588 * k + 198656 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 198656) = 354294 * k + 99328 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 99328) = 177147 * k + 49664 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18373 + 65536 * k)) - 1 = 339738624 * k + 95246369 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 95246369) = 509607936 * k + 142869554 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 142869554) = 254803968 * k + 71434777 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 71434777) = 382205952 * k + 107152166 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 107152166) = 191102976 * k + 53576083 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 53576083) = 286654464 * k + 80364125 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 80364125) = 429981696 * k + 120546188 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 120546188) = 214990848 * k + 60273094 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 60273094) = 107495424 * k + 30136547 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 30136547) = 161243136 * k + 45204821 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 45204821) = 241864704 * k + 67807232 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 67807232) = 120932352 * k + 33903616 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 33903616) = 60466176 * k + 16951808 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 16951808) = 30233088 * k + 8475904 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8475904) = 15116544 * k + 4237952 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4237952) = 7558272 * k + 2118976 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2118976) = 3779136 * k + 1059488 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1059488) = 1889568 * k + 529744 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 529744) = 944784 * k + 264872 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 264872) = 472392 * k + 132436 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 132436) = 236196 * k + 66218 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 66218) = 118098 * k + 33109 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 33109) = 177147 * k + 49664 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_18495 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18495 + 65536 * k)) = 4782969 * k + 1349819 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18495 + 65536 * k)) - 1) = 4782969 * k + 1349819 := by
  constructor
  · have arg_eq : 82 + 576 * (18495 + 65536 * k) = 37748736 * k + 10653202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10653202) = 18874368 * k + 5326601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5326601) = 28311552 * k + 7989902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7989902) = 14155776 * k + 3994951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3994951) = 21233664 * k + 5992427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5992427) = 31850496 * k + 8988641 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8988641) = 47775744 * k + 13482962 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13482962) = 23887872 * k + 6741481 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6741481) = 35831808 * k + 10112222 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10112222) = 17915904 * k + 5056111 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5056111) = 26873856 * k + 7584167 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7584167) = 40310784 * k + 11376251 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 11376251) = 60466176 * k + 17064377 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 17064377) = 90699264 * k + 25596566 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 25596566) = 45349632 * k + 12798283 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12798283) = 68024448 * k + 19197425 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 19197425) = 102036672 * k + 28796138 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 28796138) = 51018336 * k + 14398069 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 14398069) = 76527504 * k + 21597104 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 21597104) = 38263752 * k + 10798552 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 10798552) = 19131876 * k + 5399276 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5399276) = 9565938 * k + 2699638 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2699638) = 4782969 * k + 1349819 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18495 + 65536 * k)) - 1 = 339738624 * k + 95878817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 95878817) = 509607936 * k + 143818226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 143818226) = 254803968 * k + 71909113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 71909113) = 382205952 * k + 107863670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 107863670) = 191102976 * k + 53931835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 53931835) = 286654464 * k + 80897753 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 80897753) = 429981696 * k + 121346630 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 121346630) = 214990848 * k + 60673315 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 60673315) = 322486272 * k + 91009973 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 91009973) = 483729408 * k + 136514960 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 136514960) = 241864704 * k + 68257480 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 68257480) = 120932352 * k + 34128740 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 34128740) = 60466176 * k + 17064370 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 17064370) = 30233088 * k + 8532185 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8532185) = 45349632 * k + 12798278 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12798278) = 22674816 * k + 6399139 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6399139) = 34012224 * k + 9598709 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 9598709) = 51018336 * k + 14398064 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 14398064) = 25509168 * k + 7199032 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7199032) = 12754584 * k + 3599516 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3599516) = 6377292 * k + 1799758 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1799758) = 3188646 * k + 899879 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 899879) = 4782969 * k + 1349819 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_18497 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18497 + 65536 * k)) = 4782969 * k + 1349966 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18497 + 65536 * k)) - 1) = 4782969 * k + 1349966 := by
  constructor
  · have arg_eq : 82 + 576 * (18497 + 65536 * k) = 37748736 * k + 10654354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10654354) = 18874368 * k + 5327177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5327177) = 28311552 * k + 7990766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 7990766) = 14155776 * k + 3995383 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 3995383) = 21233664 * k + 5993075 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 5993075) = 31850496 * k + 8989613 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 8989613) = 47775744 * k + 13484420 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13484420) = 23887872 * k + 6742210 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6742210) = 11943936 * k + 3371105 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3371105) = 17915904 * k + 5056658 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5056658) = 8957952 * k + 2528329 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2528329) = 13436928 * k + 3792494 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3792494) = 6718464 * k + 1896247 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 1896247) = 10077696 * k + 2844371 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2844371) = 15116544 * k + 4266557 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4266557) = 22674816 * k + 6399836 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6399836) = 11337408 * k + 3199918 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3199918) = 5668704 * k + 1599959 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1599959) = 8503056 * k + 2399939 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2399939) = 12754584 * k + 3599909 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3599909) = 19131876 * k + 5399864 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5399864) = 9565938 * k + 2699932 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2699932) = 4782969 * k + 1349966 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18497 + 65536 * k)) - 1 = 339738624 * k + 95889185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 95889185) = 509607936 * k + 143833778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 143833778) = 254803968 * k + 71916889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 71916889) = 382205952 * k + 107875334 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 107875334) = 191102976 * k + 53937667 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 53937667) = 286654464 * k + 80906501 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 80906501) = 429981696 * k + 121359752 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 121359752) = 214990848 * k + 60679876 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 60679876) = 107495424 * k + 30339938 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 30339938) = 53747712 * k + 15169969 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 15169969) = 80621568 * k + 22754954 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 22754954) = 40310784 * k + 11377477 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 11377477) = 60466176 * k + 17066216 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 17066216) = 30233088 * k + 8533108 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8533108) = 15116544 * k + 4266554 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4266554) = 7558272 * k + 2133277 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2133277) = 11337408 * k + 3199916 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3199916) = 5668704 * k + 1599958 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1599958) = 2834352 * k + 799979 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 799979) = 4251528 * k + 1199969 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1199969) = 6377292 * k + 1799954 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1799954) = 3188646 * k + 899977 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 899977) = 4782969 * k + 1349966 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_18598 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18598 + 65536 * k)) = 4782969 * k + 1357337 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18598 + 65536 * k)) - 1) = 4782969 * k + 1357337 := by
  constructor
  · have arg_eq : 82 + 576 * (18598 + 65536 * k) = 37748736 * k + 10712530 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10712530) = 18874368 * k + 5356265 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5356265) = 28311552 * k + 8034398 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8034398) = 14155776 * k + 4017199 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4017199) = 21233664 * k + 6025799 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6025799) = 31850496 * k + 9038699 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9038699) = 47775744 * k + 13558049 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13558049) = 71663616 * k + 20337074 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 20337074) = 35831808 * k + 10168537 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10168537) = 53747712 * k + 15252806 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 15252806) = 26873856 * k + 7626403 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 7626403) = 40310784 * k + 11439605 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 11439605) = 60466176 * k + 17159408 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 17159408) = 30233088 * k + 8579704 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8579704) = 15116544 * k + 4289852 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4289852) = 7558272 * k + 2144926 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2144926) = 3779136 * k + 1072463 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1072463) = 5668704 * k + 1608695 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1608695) = 8503056 * k + 2413043 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2413043) = 12754584 * k + 3619565 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3619565) = 19131876 * k + 5429348 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5429348) = 9565938 * k + 2714674 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2714674) = 4782969 * k + 1357337 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18598 + 65536 * k)) - 1 = 339738624 * k + 96412769 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 96412769) = 509607936 * k + 144619154 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 144619154) = 254803968 * k + 72309577 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 72309577) = 382205952 * k + 108464366 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 108464366) = 191102976 * k + 54232183 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 54232183) = 286654464 * k + 81348275 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 81348275) = 429981696 * k + 122022413 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 122022413) = 644972544 * k + 183033620 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 183033620) = 322486272 * k + 91516810 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 91516810) = 161243136 * k + 45758405 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 45758405) = 241864704 * k + 68637608 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 68637608) = 120932352 * k + 34318804 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 34318804) = 60466176 * k + 17159402 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 17159402) = 30233088 * k + 8579701 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8579701) = 45349632 * k + 12869552 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 12869552) = 22674816 * k + 6434776 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6434776) = 11337408 * k + 3217388 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3217388) = 5668704 * k + 1608694 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1608694) = 2834352 * k + 804347 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 804347) = 4251528 * k + 1206521 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1206521) = 6377292 * k + 1809782 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1809782) = 3188646 * k + 904891 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 904891) = 4782969 * k + 1357337 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_18849 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (18849 + 65536 * k)) = 1594323 * k + 458552 ∧
    shortcutStep^[22] (9 * (82 + 576 * (18849 + 65536 * k)) - 1) = 1594323 * k + 458552 := by
  constructor
  · have arg_eq : 82 + 576 * (18849 + 65536 * k) = 37748736 * k + 10857106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 10857106) = 18874368 * k + 5428553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5428553) = 28311552 * k + 8142830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8142830) = 14155776 * k + 4071415 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4071415) = 21233664 * k + 6107123 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6107123) = 31850496 * k + 9160685 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9160685) = 47775744 * k + 13741028 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 13741028) = 23887872 * k + 6870514 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 6870514) = 11943936 * k + 3435257 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3435257) = 17915904 * k + 5152886 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5152886) = 8957952 * k + 2576443 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 2576443) = 13436928 * k + 3864665 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 3864665) = 20155392 * k + 5796998 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5796998) = 10077696 * k + 2898499 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 2898499) = 15116544 * k + 4347749 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4347749) = 22674816 * k + 6521624 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6521624) = 11337408 * k + 3260812 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3260812) = 5668704 * k + 1630406 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1630406) = 2834352 * k + 815203 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 815203) = 4251528 * k + 1222805 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1222805) = 6377292 * k + 1834208 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1834208) = 3188646 * k + 917104 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 917104) = 1594323 * k + 458552 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (18849 + 65536 * k)) - 1 = 339738624 * k + 97713953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 97713953) = 509607936 * k + 146570930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 146570930) = 254803968 * k + 73285465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 73285465) = 382205952 * k + 109928198 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 109928198) = 191102976 * k + 54964099 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 54964099) = 286654464 * k + 82446149 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 82446149) = 429981696 * k + 123669224 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 123669224) = 214990848 * k + 61834612 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 61834612) = 107495424 * k + 30917306 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 30917306) = 53747712 * k + 15458653 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 15458653) = 80621568 * k + 23187980 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 23187980) = 40310784 * k + 11593990 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 11593990) = 20155392 * k + 5796995 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 5796995) = 30233088 * k + 8695493 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 8695493) = 45349632 * k + 13043240 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 13043240) = 22674816 * k + 6521620 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6521620) = 11337408 * k + 3260810 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3260810) = 5668704 * k + 1630405 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1630405) = 8503056 * k + 2445608 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2445608) = 4251528 * k + 1222804 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1222804) = 2125764 * k + 611402 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 611402) = 1062882 * k + 305701 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 305701) = 1594323 * k + 458552 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_19758 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (19758 + 65536 * k)) = 14348907 * k + 4325987 ∧
    shortcutStep^[22] (9 * (82 + 576 * (19758 + 65536 * k)) - 1) = 14348907 * k + 4325987 := by
  constructor
  · have arg_eq : 82 + 576 * (19758 + 65536 * k) = 37748736 * k + 11380690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11380690) = 18874368 * k + 5690345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5690345) = 28311552 * k + 8535518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8535518) = 14155776 * k + 4267759 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4267759) = 21233664 * k + 6401639 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6401639) = 31850496 * k + 9602459 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9602459) = 47775744 * k + 14403689 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14403689) = 71663616 * k + 21605534 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 21605534) = 35831808 * k + 10802767 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10802767) = 53747712 * k + 16204151 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16204151) = 80621568 * k + 24306227 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 24306227) = 120932352 * k + 36459341 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 36459341) = 181398528 * k + 54689012 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 54689012) = 90699264 * k + 27344506 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 27344506) = 45349632 * k + 13672253 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 13672253) = 68024448 * k + 20508380 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 20508380) = 34012224 * k + 10254190 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10254190) = 17006112 * k + 5127095 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5127095) = 25509168 * k + 7690643 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7690643) = 38263752 * k + 11535965 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 11535965) = 57395628 * k + 17303948 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 17303948) = 28697814 * k + 8651974 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 8651974) = 14348907 * k + 4325987 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (19758 + 65536 * k)) - 1 = 339738624 * k + 102426209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 102426209) = 509607936 * k + 153639314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 153639314) = 254803968 * k + 76819657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 76819657) = 382205952 * k + 115229486 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 115229486) = 191102976 * k + 57614743 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 57614743) = 286654464 * k + 86422115 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 86422115) = 429981696 * k + 129633173 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 129633173) = 644972544 * k + 194449760 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 194449760) = 322486272 * k + 97224880 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 97224880) = 161243136 * k + 48612440 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 48612440) = 80621568 * k + 24306220 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 24306220) = 40310784 * k + 12153110 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12153110) = 20155392 * k + 6076555 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6076555) = 30233088 * k + 9114833 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9114833) = 45349632 * k + 13672250 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 13672250) = 22674816 * k + 6836125 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 6836125) = 34012224 * k + 10254188 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10254188) = 17006112 * k + 5127094 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5127094) = 8503056 * k + 2563547 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2563547) = 12754584 * k + 3845321 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3845321) = 19131876 * k + 5767982 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5767982) = 9565938 * k + 2883991 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2883991) = 14348907 * k + 4325987 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_19787 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (19787 + 65536 * k)) = 4782969 * k + 1444112 ∧
    shortcutStep^[22] (9 * (82 + 576 * (19787 + 65536 * k)) - 1) = 4782969 * k + 1444112 := by
  constructor
  · have arg_eq : 82 + 576 * (19787 + 65536 * k) = 37748736 * k + 11397394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11397394) = 18874368 * k + 5698697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5698697) = 28311552 * k + 8548046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8548046) = 14155776 * k + 4274023 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4274023) = 21233664 * k + 6411035 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6411035) = 31850496 * k + 9616553 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9616553) = 47775744 * k + 14424830 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14424830) = 23887872 * k + 7212415 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7212415) = 35831808 * k + 10818623 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10818623) = 53747712 * k + 16227935 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16227935) = 80621568 * k + 24341903 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 24341903) = 120932352 * k + 36512855 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 36512855) = 181398528 * k + 54769283 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 54769283) = 272097792 * k + 82153925 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 82153925) = 408146688 * k + 123230888 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 123230888) = 204073344 * k + 61615444 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 61615444) = 102036672 * k + 30807722 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 30807722) = 51018336 * k + 15403861 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 15403861) = 76527504 * k + 23105792 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 23105792) = 38263752 * k + 11552896 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 11552896) = 19131876 * k + 5776448 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5776448) = 9565938 * k + 2888224 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2888224) = 4782969 * k + 1444112 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (19787 + 65536 * k)) - 1 = 339738624 * k + 102576545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 102576545) = 509607936 * k + 153864818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 153864818) = 254803968 * k + 76932409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 76932409) = 382205952 * k + 115398614 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 115398614) = 191102976 * k + 57699307 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 57699307) = 286654464 * k + 86548961 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 86548961) = 429981696 * k + 129823442 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 129823442) = 214990848 * k + 64911721 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 64911721) = 322486272 * k + 97367582 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 97367582) = 161243136 * k + 48683791 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 48683791) = 241864704 * k + 73025687 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 73025687) = 362797056 * k + 109538531 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 109538531) = 544195584 * k + 164307797 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 164307797) = 816293376 * k + 246461696 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (816293376 * k + 246461696) = 408146688 * k + 123230848 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 123230848) = 204073344 * k + 61615424 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 61615424) = 102036672 * k + 30807712 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 30807712) = 51018336 * k + 15403856 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 15403856) = 25509168 * k + 7701928 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7701928) = 12754584 * k + 3850964 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3850964) = 6377292 * k + 1925482 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1925482) = 3188646 * k + 962741 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 962741) = 4782969 * k + 1444112 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_19964 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (19964 + 65536 * k)) = 4782969 * k + 1457030 ∧
    shortcutStep^[22] (9 * (82 + 576 * (19964 + 65536 * k)) - 1) = 4782969 * k + 1457030 := by
  constructor
  · have arg_eq : 82 + 576 * (19964 + 65536 * k) = 37748736 * k + 11499346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11499346) = 18874368 * k + 5749673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5749673) = 28311552 * k + 8624510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8624510) = 14155776 * k + 4312255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4312255) = 21233664 * k + 6468383 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6468383) = 31850496 * k + 9702575 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9702575) = 47775744 * k + 14553863 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14553863) = 71663616 * k + 21830795 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 21830795) = 107495424 * k + 32746193 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 32746193) = 161243136 * k + 49119290 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 49119290) = 80621568 * k + 24559645 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 24559645) = 120932352 * k + 36839468 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 36839468) = 60466176 * k + 18419734 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 18419734) = 30233088 * k + 9209867 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9209867) = 45349632 * k + 13814801 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 13814801) = 68024448 * k + 20722202 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 20722202) = 34012224 * k + 10361101 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10361101) = 51018336 * k + 15541652 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 15541652) = 25509168 * k + 7770826 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7770826) = 12754584 * k + 3885413 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3885413) = 19131876 * k + 5828120 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5828120) = 9565938 * k + 2914060 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2914060) = 4782969 * k + 1457030 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (19964 + 65536 * k)) - 1 = 339738624 * k + 103494113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 103494113) = 509607936 * k + 155241170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 155241170) = 254803968 * k + 77620585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 77620585) = 382205952 * k + 116430878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 116430878) = 191102976 * k + 58215439 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 58215439) = 286654464 * k + 87323159 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 87323159) = 429981696 * k + 130984739 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 130984739) = 644972544 * k + 196477109 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 196477109) = 967458816 * k + 294715664 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 294715664) = 483729408 * k + 147357832 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 147357832) = 241864704 * k + 73678916 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 73678916) = 120932352 * k + 36839458 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 36839458) = 60466176 * k + 18419729 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 18419729) = 90699264 * k + 27629594 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 27629594) = 45349632 * k + 13814797 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 13814797) = 68024448 * k + 20722196 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 20722196) = 34012224 * k + 10361098 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10361098) = 17006112 * k + 5180549 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5180549) = 25509168 * k + 7770824 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7770824) = 12754584 * k + 3885412 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3885412) = 6377292 * k + 1942706 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1942706) = 3188646 * k + 971353 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 971353) = 4782969 * k + 1457030 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_20003 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (20003 + 65536 * k)) = 531441 * k + 162209 ∧
    shortcutStep^[22] (9 * (82 + 576 * (20003 + 65536 * k)) - 1) = 531441 * k + 162209 := by
  constructor
  · have arg_eq : 82 + 576 * (20003 + 65536 * k) = 37748736 * k + 11521810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11521810) = 18874368 * k + 5760905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5760905) = 28311552 * k + 8641358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8641358) = 14155776 * k + 4320679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4320679) = 21233664 * k + 6481019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6481019) = 31850496 * k + 9721529 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9721529) = 47775744 * k + 14582294 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14582294) = 23887872 * k + 7291147 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7291147) = 35831808 * k + 10936721 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 10936721) = 53747712 * k + 16405082 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16405082) = 26873856 * k + 8202541 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8202541) = 40310784 * k + 12303812 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12303812) = 20155392 * k + 6151906 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6151906) = 10077696 * k + 3075953 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3075953) = 15116544 * k + 4613930 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4613930) = 7558272 * k + 2306965 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2306965) = 11337408 * k + 3460448 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3460448) = 5668704 * k + 1730224 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1730224) = 2834352 * k + 865112 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 865112) = 1417176 * k + 432556 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 432556) = 708588 * k + 216278 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 216278) = 354294 * k + 108139 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 108139) = 531441 * k + 162209 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (20003 + 65536 * k)) - 1 = 339738624 * k + 103696289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 103696289) = 509607936 * k + 155544434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 155544434) = 254803968 * k + 77772217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 77772217) = 382205952 * k + 116658326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 116658326) = 191102976 * k + 58329163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 58329163) = 286654464 * k + 87493745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 87493745) = 429981696 * k + 131240618 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 131240618) = 214990848 * k + 65620309 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 65620309) = 322486272 * k + 98430464 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 98430464) = 161243136 * k + 49215232 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 49215232) = 80621568 * k + 24607616 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 24607616) = 40310784 * k + 12303808 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12303808) = 20155392 * k + 6151904 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6151904) = 10077696 * k + 3075952 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3075952) = 5038848 * k + 1537976 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1537976) = 2519424 * k + 768988 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 768988) = 1259712 * k + 384494 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 384494) = 629856 * k + 192247 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 192247) = 944784 * k + 288371 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 288371) = 1417176 * k + 432557 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 432557) = 2125764 * k + 648836 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 648836) = 1062882 * k + 324418 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 324418) = 531441 * k + 162209 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_20425 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (20425 + 65536 * k)) = 1594323 * k + 496892 ∧
    shortcutStep^[22] (9 * (82 + 576 * (20425 + 65536 * k)) - 1) = 1594323 * k + 496892 := by
  constructor
  · have arg_eq : 82 + 576 * (20425 + 65536 * k) = 37748736 * k + 11764882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11764882) = 18874368 * k + 5882441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5882441) = 28311552 * k + 8823662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8823662) = 14155776 * k + 4411831 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4411831) = 21233664 * k + 6617747 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6617747) = 31850496 * k + 9926621 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9926621) = 47775744 * k + 14889932 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14889932) = 23887872 * k + 7444966 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7444966) = 11943936 * k + 3722483 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3722483) = 17915904 * k + 5583725 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5583725) = 26873856 * k + 8375588 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8375588) = 13436928 * k + 4187794 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4187794) = 6718464 * k + 2093897 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2093897) = 10077696 * k + 3140846 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3140846) = 5038848 * k + 1570423 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1570423) = 7558272 * k + 2355635 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2355635) = 11337408 * k + 3533453 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3533453) = 17006112 * k + 5300180 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5300180) = 8503056 * k + 2650090 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2650090) = 4251528 * k + 1325045 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1325045) = 6377292 * k + 1987568 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 1987568) = 3188646 * k + 993784 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 993784) = 1594323 * k + 496892 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (20425 + 65536 * k)) - 1 = 339738624 * k + 105883937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 105883937) = 509607936 * k + 158825906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 158825906) = 254803968 * k + 79412953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 79412953) = 382205952 * k + 119119430 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 119119430) = 191102976 * k + 59559715 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 59559715) = 286654464 * k + 89339573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 89339573) = 429981696 * k + 134009360 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 134009360) = 214990848 * k + 67004680 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 67004680) = 107495424 * k + 33502340 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 33502340) = 53747712 * k + 16751170 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 16751170) = 26873856 * k + 8375585 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8375585) = 40310784 * k + 12563378 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12563378) = 20155392 * k + 6281689 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6281689) = 30233088 * k + 9422534 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9422534) = 15116544 * k + 4711267 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4711267) = 22674816 * k + 7066901 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7066901) = 34012224 * k + 10600352 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10600352) = 17006112 * k + 5300176 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5300176) = 8503056 * k + 2650088 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2650088) = 4251528 * k + 1325044 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1325044) = 2125764 * k + 662522 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 662522) = 1062882 * k + 331261 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 331261) = 1594323 * k + 496892 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_20540 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (20540 + 65536 * k)) = 14348907 * k + 4497203 ∧
    shortcutStep^[22] (9 * (82 + 576 * (20540 + 65536 * k)) - 1) = 14348907 * k + 4497203 := by
  constructor
  · have arg_eq : 82 + 576 * (20540 + 65536 * k) = 37748736 * k + 11831122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 11831122) = 18874368 * k + 5915561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 5915561) = 28311552 * k + 8873342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 8873342) = 14155776 * k + 4436671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4436671) = 21233664 * k + 6655007 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6655007) = 31850496 * k + 9982511 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 9982511) = 47775744 * k + 14973767 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 14973767) = 71663616 * k + 22460651 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 22460651) = 107495424 * k + 33690977 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 33690977) = 161243136 * k + 50536466 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 50536466) = 80621568 * k + 25268233 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 25268233) = 120932352 * k + 37902350 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 37902350) = 60466176 * k + 18951175 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 18951175) = 90699264 * k + 28426763 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 28426763) = 136048896 * k + 42640145 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 42640145) = 204073344 * k + 63960218 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 63960218) = 102036672 * k + 31980109 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 31980109) = 153055008 * k + 47970164 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 47970164) = 76527504 * k + 23985082 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 23985082) = 38263752 * k + 11992541 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 11992541) = 57395628 * k + 17988812 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 17988812) = 28697814 * k + 8994406 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 8994406) = 14348907 * k + 4497203 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (20540 + 65536 * k)) - 1 = 339738624 * k + 106480097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 106480097) = 509607936 * k + 159720146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 159720146) = 254803968 * k + 79860073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 79860073) = 382205952 * k + 119790110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 119790110) = 191102976 * k + 59895055 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 59895055) = 286654464 * k + 89842583 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 89842583) = 429981696 * k + 134763875 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 134763875) = 644972544 * k + 202145813 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 202145813) = 967458816 * k + 303218720 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 303218720) = 483729408 * k + 151609360 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 151609360) = 241864704 * k + 75804680 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 75804680) = 120932352 * k + 37902340 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 37902340) = 60466176 * k + 18951170 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 18951170) = 30233088 * k + 9475585 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9475585) = 45349632 * k + 14213378 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 14213378) = 22674816 * k + 7106689 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7106689) = 34012224 * k + 10660034 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 10660034) = 17006112 * k + 5330017 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5330017) = 25509168 * k + 7995026 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 7995026) = 12754584 * k + 3997513 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 3997513) = 19131876 * k + 5996270 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 5996270) = 9565938 * k + 2998135 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 2998135) = 14348907 * k + 4497203 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_20937 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (20937 + 65536 * k)) = 1594323 * k + 509348 ∧
    shortcutStep^[22] (9 * (82 + 576 * (20937 + 65536 * k)) - 1) = 1594323 * k + 509348 := by
  constructor
  · have arg_eq : 82 + 576 * (20937 + 65536 * k) = 37748736 * k + 12059794 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12059794) = 18874368 * k + 6029897 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6029897) = 28311552 * k + 9044846 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9044846) = 14155776 * k + 4522423 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4522423) = 21233664 * k + 6783635 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6783635) = 31850496 * k + 10175453 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10175453) = 47775744 * k + 15263180 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 15263180) = 23887872 * k + 7631590 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7631590) = 11943936 * k + 3815795 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 3815795) = 17915904 * k + 5723693 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 5723693) = 26873856 * k + 8585540 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8585540) = 13436928 * k + 4292770 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4292770) = 6718464 * k + 2146385 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2146385) = 10077696 * k + 3219578 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3219578) = 5038848 * k + 1609789 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1609789) = 7558272 * k + 2414684 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2414684) = 3779136 * k + 1207342 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1207342) = 1889568 * k + 603671 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 603671) = 2834352 * k + 905507 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 905507) = 4251528 * k + 1358261 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1358261) = 6377292 * k + 2037392 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2037392) = 3188646 * k + 1018696 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1018696) = 1594323 * k + 509348 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (20937 + 65536 * k)) - 1 = 339738624 * k + 108538145 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 108538145) = 509607936 * k + 162807218 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 162807218) = 254803968 * k + 81403609 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 81403609) = 382205952 * k + 122105414 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 122105414) = 191102976 * k + 61052707 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 61052707) = 286654464 * k + 91579061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 91579061) = 429981696 * k + 137368592 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 137368592) = 214990848 * k + 68684296 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 68684296) = 107495424 * k + 34342148 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 34342148) = 53747712 * k + 17171074 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 17171074) = 26873856 * k + 8585537 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8585537) = 40310784 * k + 12878306 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12878306) = 20155392 * k + 6439153 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6439153) = 30233088 * k + 9658730 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9658730) = 15116544 * k + 4829365 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4829365) = 22674816 * k + 7244048 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7244048) = 11337408 * k + 3622024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3622024) = 5668704 * k + 1811012 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 1811012) = 2834352 * k + 905506 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 905506) = 1417176 * k + 452753 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 452753) = 2125764 * k + 679130 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 679130) = 1062882 * k + 339565 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 339565) = 1594323 * k + 509348 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_21059 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (21059 + 65536 * k)) = 14348907 * k + 4610837 ∧
    shortcutStep^[22] (9 * (82 + 576 * (21059 + 65536 * k)) - 1) = 14348907 * k + 4610837 := by
  constructor
  · have arg_eq : 82 + 576 * (21059 + 65536 * k) = 37748736 * k + 12130066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12130066) = 18874368 * k + 6065033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6065033) = 28311552 * k + 9097550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9097550) = 14155776 * k + 4548775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4548775) = 21233664 * k + 6823163 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6823163) = 31850496 * k + 10234745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10234745) = 47775744 * k + 15352118 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 15352118) = 23887872 * k + 7676059 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7676059) = 35831808 * k + 11514089 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 11514089) = 53747712 * k + 17271134 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 17271134) = 26873856 * k + 8635567 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8635567) = 40310784 * k + 12953351 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12953351) = 60466176 * k + 19430027 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 19430027) = 90699264 * k + 29145041 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 29145041) = 136048896 * k + 43717562 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 43717562) = 68024448 * k + 21858781 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 21858781) = 102036672 * k + 32788172 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 32788172) = 51018336 * k + 16394086 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 16394086) = 25509168 * k + 8197043 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 8197043) = 38263752 * k + 12295565 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 12295565) = 57395628 * k + 18443348 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 18443348) = 28697814 * k + 9221674 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 9221674) = 14348907 * k + 4610837 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (21059 + 65536 * k)) - 1 = 339738624 * k + 109170593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 109170593) = 509607936 * k + 163755890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 163755890) = 254803968 * k + 81877945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 81877945) = 382205952 * k + 122816918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 122816918) = 191102976 * k + 61408459 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 61408459) = 286654464 * k + 92112689 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 92112689) = 429981696 * k + 138169034 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 138169034) = 214990848 * k + 69084517 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 69084517) = 322486272 * k + 103626776 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 103626776) = 161243136 * k + 51813388 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 51813388) = 80621568 * k + 25906694 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 25906694) = 40310784 * k + 12953347 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 12953347) = 60466176 * k + 19430021 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 19430021) = 90699264 * k + 29145032 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 29145032) = 45349632 * k + 14572516 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 14572516) = 22674816 * k + 7286258 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7286258) = 11337408 * k + 3643129 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 3643129) = 17006112 * k + 5464694 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5464694) = 8503056 * k + 2732347 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 2732347) = 12754584 * k + 4098521 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4098521) = 19131876 * k + 6147782 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6147782) = 9565938 * k + 3073891 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3073891) = 14348907 * k + 4610837 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_21219 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (21219 + 65536 * k)) = 4782969 * k + 1548623 ∧
    shortcutStep^[22] (9 * (82 + 576 * (21219 + 65536 * k)) - 1) = 4782969 * k + 1548623 := by
  constructor
  · have arg_eq : 82 + 576 * (21219 + 65536 * k) = 37748736 * k + 12222226 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12222226) = 18874368 * k + 6111113 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6111113) = 28311552 * k + 9166670 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9166670) = 14155776 * k + 4583335 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4583335) = 21233664 * k + 6875003 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 6875003) = 31850496 * k + 10312505 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10312505) = 47775744 * k + 15468758 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 15468758) = 23887872 * k + 7734379 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 7734379) = 35831808 * k + 11601569 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 11601569) = 53747712 * k + 17402354 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 17402354) = 26873856 * k + 8701177 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 8701177) = 40310784 * k + 13051766 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 13051766) = 20155392 * k + 6525883 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6525883) = 30233088 * k + 9788825 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9788825) = 45349632 * k + 14683238 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 14683238) = 22674816 * k + 7341619 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7341619) = 34012224 * k + 11012429 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 11012429) = 51018336 * k + 16518644 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 16518644) = 25509168 * k + 8259322 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 8259322) = 12754584 * k + 4129661 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4129661) = 19131876 * k + 6194492 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6194492) = 9565938 * k + 3097246 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3097246) = 4782969 * k + 1548623 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (21219 + 65536 * k)) - 1 = 339738624 * k + 110000033 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 110000033) = 509607936 * k + 165000050 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 165000050) = 254803968 * k + 82500025 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 82500025) = 382205952 * k + 123750038 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 123750038) = 191102976 * k + 61875019 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 61875019) = 286654464 * k + 92812529 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 92812529) = 429981696 * k + 139218794 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 139218794) = 214990848 * k + 69609397 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 69609397) = 322486272 * k + 104414096 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 104414096) = 161243136 * k + 52207048 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 52207048) = 80621568 * k + 26103524 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 26103524) = 40310784 * k + 13051762 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 13051762) = 20155392 * k + 6525881 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 6525881) = 30233088 * k + 9788822 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 9788822) = 15116544 * k + 4894411 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 4894411) = 22674816 * k + 7341617 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 7341617) = 34012224 * k + 11012426 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 11012426) = 17006112 * k + 5506213 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 5506213) = 25509168 * k + 8259320 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 8259320) = 12754584 * k + 4129660 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4129660) = 6377292 * k + 2064830 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2064830) = 3188646 * k + 1032415 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1032415) = 4782969 * k + 1548623 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_22444 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (22444 + 65536 * k)) = 4782969 * k + 1638026 ∧
    shortcutStep^[22] (9 * (82 + 576 * (22444 + 65536 * k)) - 1) = 4782969 * k + 1638026 := by
  constructor
  · have arg_eq : 82 + 576 * (22444 + 65536 * k) = 37748736 * k + 12927826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 12927826) = 18874368 * k + 6463913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6463913) = 28311552 * k + 9695870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 9695870) = 14155776 * k + 4847935 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 4847935) = 21233664 * k + 7271903 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7271903) = 31850496 * k + 10907855 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 10907855) = 47775744 * k + 16361783 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 16361783) = 71663616 * k + 24542675 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 24542675) = 107495424 * k + 36814013 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 36814013) = 161243136 * k + 55221020 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 55221020) = 80621568 * k + 27610510 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 27610510) = 40310784 * k + 13805255 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 13805255) = 60466176 * k + 20707883 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 20707883) = 90699264 * k + 31061825 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 31061825) = 136048896 * k + 46592738 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 46592738) = 68024448 * k + 23296369 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 23296369) = 102036672 * k + 34944554 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 34944554) = 51018336 * k + 17472277 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 17472277) = 76527504 * k + 26208416 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 26208416) = 38263752 * k + 13104208 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 13104208) = 19131876 * k + 6552104 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6552104) = 9565938 * k + 3276052 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3276052) = 4782969 * k + 1638026 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (22444 + 65536 * k)) - 1 = 339738624 * k + 116350433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 116350433) = 509607936 * k + 174525650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 174525650) = 254803968 * k + 87262825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 87262825) = 382205952 * k + 130894238 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 130894238) = 191102976 * k + 65447119 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 65447119) = 286654464 * k + 98170679 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 98170679) = 429981696 * k + 147256019 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 147256019) = 644972544 * k + 220884029 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 220884029) = 967458816 * k + 331326044 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 331326044) = 483729408 * k + 165663022 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 165663022) = 241864704 * k + 82831511 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 82831511) = 362797056 * k + 124247267 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 124247267) = 544195584 * k + 186370901 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 186370901) = 816293376 * k + 279556352 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (816293376 * k + 279556352) = 408146688 * k + 139778176 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 139778176) = 204073344 * k + 69889088 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 69889088) = 102036672 * k + 34944544 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 34944544) = 51018336 * k + 17472272 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 17472272) = 25509168 * k + 8736136 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 8736136) = 12754584 * k + 4368068 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4368068) = 6377292 * k + 2184034 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2184034) = 3188646 * k + 1092017 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1092017) = 4782969 * k + 1638026 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22F
