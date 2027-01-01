import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, O: new classes mod 65536

lean-e, 2026-12-16. Shard O of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22O

open CollatzConjecture.QBDirectMeeting

theorem meet22_55259 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (55259 + 65536 * k)) = 1594323 * k + 1344314 ∧
    shortcutStep^[22] (9 * (82 + 576 * (55259 + 65536 * k)) - 1) = 1594323 * k + 1344314 := by
  constructor
  · have arg_eq : 82 + 576 * (55259 + 65536 * k) = 37748736 * k + 31829266 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31829266) = 18874368 * k + 15914633 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15914633) = 28311552 * k + 23871950 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23871950) = 14155776 * k + 11935975 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11935975) = 21233664 * k + 17903963 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17903963) = 31850496 * k + 26855945 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26855945) = 47775744 * k + 40283918 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40283918) = 23887872 * k + 20141959 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 20141959) = 35831808 * k + 30212939 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 30212939) = 53747712 * k + 45319409 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 45319409) = 80621568 * k + 67979114 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 67979114) = 40310784 * k + 33989557 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 33989557) = 60466176 * k + 50984336 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50984336) = 30233088 * k + 25492168 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25492168) = 15116544 * k + 12746084 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12746084) = 7558272 * k + 6373042 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6373042) = 3779136 * k + 3186521 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3186521) = 5668704 * k + 4779782 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4779782) = 2834352 * k + 2389891 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2389891) = 4251528 * k + 3584837 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3584837) = 6377292 * k + 5377256 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5377256) = 3188646 * k + 2688628 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2688628) = 1594323 * k + 1344314 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (55259 + 65536 * k)) - 1 = 339738624 * k + 286463393 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 286463393) = 509607936 * k + 429695090 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 429695090) = 254803968 * k + 214847545 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 214847545) = 382205952 * k + 322271318 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 322271318) = 191102976 * k + 161135659 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 161135659) = 286654464 * k + 241703489 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 241703489) = 429981696 * k + 362555234 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 362555234) = 214990848 * k + 181277617 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 181277617) = 322486272 * k + 271916426 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 271916426) = 161243136 * k + 135958213 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 135958213) = 241864704 * k + 203937320 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 203937320) = 120932352 * k + 101968660 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 101968660) = 60466176 * k + 50984330 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 50984330) = 30233088 * k + 25492165 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25492165) = 45349632 * k + 38238248 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 38238248) = 22674816 * k + 19119124 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19119124) = 11337408 * k + 9559562 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9559562) = 5668704 * k + 4779781 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4779781) = 8503056 * k + 7169672 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7169672) = 4251528 * k + 3584836 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3584836) = 2125764 * k + 1792418 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1792418) = 1062882 * k + 896209 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 896209) = 1594323 * k + 1344314 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_55374 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (55374 + 65536 * k)) = 14348907 * k + 12124001 ∧
    shortcutStep^[22] (9 * (82 + 576 * (55374 + 65536 * k)) - 1) = 14348907 * k + 12124001 := by
  constructor
  · have arg_eq : 82 + 576 * (55374 + 65536 * k) = 37748736 * k + 31895506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31895506) = 18874368 * k + 15947753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15947753) = 28311552 * k + 23921630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23921630) = 14155776 * k + 11960815 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11960815) = 21233664 * k + 17941223 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17941223) = 31850496 * k + 26911835 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26911835) = 47775744 * k + 40367753 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40367753) = 71663616 * k + 60551630 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 60551630) = 35831808 * k + 30275815 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 30275815) = 53747712 * k + 45413723 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 45413723) = 80621568 * k + 68120585 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 68120585) = 120932352 * k + 102180878 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 102180878) = 60466176 * k + 51090439 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 51090439) = 90699264 * k + 76635659 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 76635659) = 136048896 * k + 114953489 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 114953489) = 204073344 * k + 172430234 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 172430234) = 102036672 * k + 86215117 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 86215117) = 153055008 * k + 129322676 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 129322676) = 76527504 * k + 64661338 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 64661338) = 38263752 * k + 32330669 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 32330669) = 57395628 * k + 48496004 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 48496004) = 28697814 * k + 24248002 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 24248002) = 14348907 * k + 12124001 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (55374 + 65536 * k)) - 1 = 339738624 * k + 287059553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 287059553) = 509607936 * k + 430589330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 430589330) = 254803968 * k + 215294665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 215294665) = 382205952 * k + 322941998 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 322941998) = 191102976 * k + 161470999 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 161470999) = 286654464 * k + 242206499 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 242206499) = 429981696 * k + 363309749 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 363309749) = 644972544 * k + 544964624 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 544964624) = 322486272 * k + 272482312 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 272482312) = 161243136 * k + 136241156 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 136241156) = 80621568 * k + 68120578 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 68120578) = 40310784 * k + 34060289 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34060289) = 60466176 * k + 51090434 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 51090434) = 30233088 * k + 25545217 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25545217) = 45349632 * k + 38317826 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 38317826) = 22674816 * k + 19158913 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19158913) = 34012224 * k + 28738370 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 28738370) = 17006112 * k + 14369185 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14369185) = 25509168 * k + 21553778 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21553778) = 12754584 * k + 10776889 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10776889) = 19131876 * k + 16165334 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16165334) = 9565938 * k + 8082667 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8082667) = 14348907 * k + 12124001 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_55433 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (55433 + 65536 * k)) = 531441 * k + 449516 ∧
    shortcutStep^[22] (9 * (82 + 576 * (55433 + 65536 * k)) - 1) = 531441 * k + 449516 := by
  constructor
  · have arg_eq : 82 + 576 * (55433 + 65536 * k) = 37748736 * k + 31929490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 31929490) = 18874368 * k + 15964745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 15964745) = 28311552 * k + 23947118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 23947118) = 14155776 * k + 11973559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 11973559) = 21233664 * k + 17960339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 17960339) = 31850496 * k + 26940509 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 26940509) = 47775744 * k + 40410764 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40410764) = 23887872 * k + 20205382 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 20205382) = 11943936 * k + 10102691 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10102691) = 17915904 * k + 15154037 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15154037) = 26873856 * k + 22731056 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22731056) = 13436928 * k + 11365528 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11365528) = 6718464 * k + 5682764 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5682764) = 3359232 * k + 2841382 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2841382) = 1679616 * k + 1420691 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1420691) = 2519424 * k + 2131037 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2131037) = 3779136 * k + 3196556 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3196556) = 1889568 * k + 1598278 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1598278) = 944784 * k + 799139 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 799139) = 1417176 * k + 1198709 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1198709) = 2125764 * k + 1798064 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1798064) = 1062882 * k + 899032 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 899032) = 531441 * k + 449516 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (55433 + 65536 * k)) - 1 = 339738624 * k + 287365409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 287365409) = 509607936 * k + 431048114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 431048114) = 254803968 * k + 215524057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 215524057) = 382205952 * k + 323286086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 323286086) = 191102976 * k + 161643043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 161643043) = 286654464 * k + 242464565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 242464565) = 429981696 * k + 363696848 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 363696848) = 214990848 * k + 181848424 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 181848424) = 107495424 * k + 90924212 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 90924212) = 53747712 * k + 45462106 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 45462106) = 26873856 * k + 22731053 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 22731053) = 40310784 * k + 34096580 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34096580) = 20155392 * k + 17048290 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17048290) = 10077696 * k + 8524145 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8524145) = 15116544 * k + 12786218 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12786218) = 7558272 * k + 6393109 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6393109) = 11337408 * k + 9589664 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9589664) = 5668704 * k + 4794832 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4794832) = 2834352 * k + 2397416 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2397416) = 1417176 * k + 1198708 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1198708) = 708588 * k + 599354 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 599354) = 354294 * k + 299677 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 299677) = 531441 * k + 449516 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_55902 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (55902 + 65536 * k)) = 14348907 * k + 12239606 ∧
    shortcutStep^[22] (9 * (82 + 576 * (55902 + 65536 * k)) - 1) = 14348907 * k + 12239606 := by
  constructor
  · have arg_eq : 82 + 576 * (55902 + 65536 * k) = 37748736 * k + 32199634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32199634) = 18874368 * k + 16099817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16099817) = 28311552 * k + 24149726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24149726) = 14155776 * k + 12074863 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12074863) = 21233664 * k + 18112295 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18112295) = 31850496 * k + 27168443 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27168443) = 47775744 * k + 40752665 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40752665) = 71663616 * k + 61128998 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61128998) = 35831808 * k + 30564499 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 30564499) = 53747712 * k + 45846749 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 45846749) = 80621568 * k + 68770124 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 68770124) = 40310784 * k + 34385062 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34385062) = 20155392 * k + 17192531 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17192531) = 30233088 * k + 25788797 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25788797) = 45349632 * k + 38683196 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 38683196) = 22674816 * k + 19341598 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19341598) = 11337408 * k + 9670799 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9670799) = 17006112 * k + 14506199 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14506199) = 25509168 * k + 21759299 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21759299) = 38263752 * k + 32638949 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 32638949) = 57395628 * k + 48958424 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 48958424) = 28697814 * k + 24479212 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 24479212) = 14348907 * k + 12239606 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (55902 + 65536 * k)) - 1 = 339738624 * k + 289796705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 289796705) = 509607936 * k + 434695058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 434695058) = 254803968 * k + 217347529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 217347529) = 382205952 * k + 326021294 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 326021294) = 191102976 * k + 163010647 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 163010647) = 286654464 * k + 244515971 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 244515971) = 429981696 * k + 366773957 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 366773957) = 644972544 * k + 550160936 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 550160936) = 322486272 * k + 275080468 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 275080468) = 161243136 * k + 137540234 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 137540234) = 80621568 * k + 68770117 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 68770117) = 120932352 * k + 103155176 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 103155176) = 60466176 * k + 51577588 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 51577588) = 30233088 * k + 25788794 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 25788794) = 15116544 * k + 12894397 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12894397) = 22674816 * k + 19341596 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19341596) = 11337408 * k + 9670798 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9670798) = 5668704 * k + 4835399 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4835399) = 8503056 * k + 7253099 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7253099) = 12754584 * k + 10879649 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10879649) = 19131876 * k + 16319474 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16319474) = 9565938 * k + 8159737 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8159737) = 14348907 * k + 12239606 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_56099 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (56099 + 65536 * k)) = 43046721 * k + 36848216 ∧
    shortcutStep^[22] (9 * (82 + 576 * (56099 + 65536 * k)) - 1) = 43046721 * k + 36848216 := by
  constructor
  · have arg_eq : 82 + 576 * (56099 + 65536 * k) = 37748736 * k + 32313106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32313106) = 18874368 * k + 16156553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16156553) = 28311552 * k + 24234830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24234830) = 14155776 * k + 12117415 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12117415) = 21233664 * k + 18176123 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18176123) = 31850496 * k + 27264185 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27264185) = 47775744 * k + 40896278 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 40896278) = 23887872 * k + 20448139 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 20448139) = 35831808 * k + 30672209 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 30672209) = 53747712 * k + 46008314 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 46008314) = 26873856 * k + 23004157 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23004157) = 40310784 * k + 34506236 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34506236) = 20155392 * k + 17253118 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17253118) = 10077696 * k + 8626559 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8626559) = 15116544 * k + 12939839 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12939839) = 22674816 * k + 19409759 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19409759) = 34012224 * k + 29114639 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29114639) = 51018336 * k + 43671959 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 43671959) = 76527504 * k + 65507939 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 65507939) = 114791256 * k + 98261909 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 98261909) = 172186884 * k + 147392864 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (172186884 * k + 147392864) = 86093442 * k + 73696432 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (86093442 * k + 73696432) = 43046721 * k + 36848216 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (56099 + 65536 * k)) - 1 = 339738624 * k + 290817953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 290817953) = 509607936 * k + 436226930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 436226930) = 254803968 * k + 218113465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 218113465) = 382205952 * k + 327170198 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 327170198) = 191102976 * k + 163585099 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 163585099) = 286654464 * k + 245377649 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 245377649) = 429981696 * k + 368066474 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 368066474) = 214990848 * k + 184033237 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 184033237) = 322486272 * k + 276049856 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 276049856) = 161243136 * k + 138024928 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 138024928) = 80621568 * k + 69012464 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 69012464) = 40310784 * k + 34506232 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34506232) = 20155392 * k + 17253116 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17253116) = 10077696 * k + 8626558 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8626558) = 5038848 * k + 4313279 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4313279) = 7558272 * k + 6469919 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6469919) = 11337408 * k + 9704879 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9704879) = 17006112 * k + 14557319 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14557319) = 25509168 * k + 21835979 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 21835979) = 38263752 * k + 32753969 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 32753969) = 57395628 * k + 49130954 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 49130954) = 28697814 * k + 24565477 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 24565477) = 43046721 * k + 36848216 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_56281 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (56281 + 65536 * k)) = 4782969 * k + 4107530 ∧
    shortcutStep^[22] (9 * (82 + 576 * (56281 + 65536 * k)) - 1) = 4782969 * k + 4107530 := by
  constructor
  · have arg_eq : 82 + 576 * (56281 + 65536 * k) = 37748736 * k + 32417938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32417938) = 18874368 * k + 16208969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16208969) = 28311552 * k + 24313454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24313454) = 14155776 * k + 12156727 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12156727) = 21233664 * k + 18235091 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18235091) = 31850496 * k + 27352637 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27352637) = 47775744 * k + 41028956 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41028956) = 23887872 * k + 20514478 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 20514478) = 11943936 * k + 10257239 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10257239) = 17915904 * k + 15385859 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15385859) = 26873856 * k + 23078789 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23078789) = 40310784 * k + 34618184 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 34618184) = 20155392 * k + 17309092 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17309092) = 10077696 * k + 8654546 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8654546) = 5038848 * k + 4327273 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4327273) = 7558272 * k + 6490910 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6490910) = 3779136 * k + 3245455 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3245455) = 5668704 * k + 4868183 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4868183) = 8503056 * k + 7302275 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7302275) = 12754584 * k + 10953413 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 10953413) = 19131876 * k + 16430120 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16430120) = 9565938 * k + 8215060 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8215060) = 4782969 * k + 4107530 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (56281 + 65536 * k)) - 1 = 339738624 * k + 291761441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 291761441) = 509607936 * k + 437642162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 437642162) = 254803968 * k + 218821081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 218821081) = 382205952 * k + 328231622 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 328231622) = 191102976 * k + 164115811 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 164115811) = 286654464 * k + 246173717 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 246173717) = 429981696 * k + 369260576 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 369260576) = 214990848 * k + 184630288 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 184630288) = 107495424 * k + 92315144 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 92315144) = 53747712 * k + 46157572 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 46157572) = 26873856 * k + 23078786 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23078786) = 13436928 * k + 11539393 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11539393) = 20155392 * k + 17309090 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17309090) = 10077696 * k + 8654545 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8654545) = 15116544 * k + 12981818 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 12981818) = 7558272 * k + 6490909 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6490909) = 11337408 * k + 9736364 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9736364) = 5668704 * k + 4868182 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4868182) = 2834352 * k + 2434091 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2434091) = 4251528 * k + 3651137 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3651137) = 6377292 * k + 5476706 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5476706) = 3188646 * k + 2738353 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2738353) = 4782969 * k + 4107530 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_56458 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (56458 + 65536 * k)) = 1594323 * k + 1373483 ∧
    shortcutStep^[22] (9 * (82 + 576 * (56458 + 65536 * k)) - 1) = 1594323 * k + 1373483 := by
  constructor
  · have arg_eq : 82 + 576 * (56458 + 65536 * k) = 37748736 * k + 32519890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32519890) = 18874368 * k + 16259945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16259945) = 28311552 * k + 24389918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24389918) = 14155776 * k + 12194959 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12194959) = 21233664 * k + 18292439 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18292439) = 31850496 * k + 27438659 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27438659) = 47775744 * k + 41157989 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41157989) = 71663616 * k + 61736984 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 61736984) = 35831808 * k + 30868492 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 30868492) = 17915904 * k + 15434246 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15434246) = 8957952 * k + 7717123 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7717123) = 13436928 * k + 11575685 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11575685) = 20155392 * k + 17363528 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17363528) = 10077696 * k + 8681764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8681764) = 5038848 * k + 4340882 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4340882) = 2519424 * k + 2170441 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 2170441) = 3779136 * k + 3255662 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3255662) = 1889568 * k + 1627831 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1627831) = 2834352 * k + 2441747 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2441747) = 4251528 * k + 3662621 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3662621) = 6377292 * k + 5493932 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5493932) = 3188646 * k + 2746966 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2746966) = 1594323 * k + 1373483 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (56458 + 65536 * k)) - 1 = 339738624 * k + 292679009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 292679009) = 509607936 * k + 439018514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 439018514) = 254803968 * k + 219509257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 219509257) = 382205952 * k + 329263886 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 329263886) = 191102976 * k + 164631943 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 164631943) = 286654464 * k + 246947915 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 246947915) = 429981696 * k + 370421873 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 370421873) = 644972544 * k + 555632810 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 555632810) = 322486272 * k + 277816405 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 277816405) = 483729408 * k + 416724608 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 416724608) = 241864704 * k + 208362304 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 208362304) = 120932352 * k + 104181152 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 104181152) = 60466176 * k + 52090576 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52090576) = 30233088 * k + 26045288 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26045288) = 15116544 * k + 13022644 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13022644) = 7558272 * k + 6511322 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6511322) = 3779136 * k + 3255661 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3255661) = 5668704 * k + 4883492 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4883492) = 2834352 * k + 2441746 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2441746) = 1417176 * k + 1220873 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1220873) = 2125764 * k + 1831310 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1831310) = 1062882 * k + 915655 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 915655) = 1594323 * k + 1373483 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_56936 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (56936 + 65536 * k)) = 1594323 * k + 1385111 ∧
    shortcutStep^[22] (9 * (82 + 576 * (56936 + 65536 * k)) - 1) = 1594323 * k + 1385111 := by
  constructor
  · have arg_eq : 82 + 576 * (56936 + 65536 * k) = 37748736 * k + 32795218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32795218) = 18874368 * k + 16397609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16397609) = 28311552 * k + 24596414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24596414) = 14155776 * k + 12298207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12298207) = 21233664 * k + 18447311 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18447311) = 31850496 * k + 27670967 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27670967) = 47775744 * k + 41506451 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41506451) = 71663616 * k + 62259677 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 62259677) = 107495424 * k + 93389516 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 93389516) = 53747712 * k + 46694758 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 46694758) = 26873856 * k + 23347379 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 23347379) = 40310784 * k + 35021069 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 35021069) = 60466176 * k + 52531604 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52531604) = 30233088 * k + 26265802 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26265802) = 15116544 * k + 13132901 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13132901) = 22674816 * k + 19699352 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19699352) = 11337408 * k + 9849676 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9849676) = 5668704 * k + 4924838 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4924838) = 2834352 * k + 2462419 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2462419) = 4251528 * k + 3693629 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3693629) = 6377292 * k + 5540444 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5540444) = 3188646 * k + 2770222 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2770222) = 1594323 * k + 1385111 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (56936 + 65536 * k)) - 1 = 339738624 * k + 295156961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 295156961) = 509607936 * k + 442735442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 442735442) = 254803968 * k + 221367721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 221367721) = 382205952 * k + 332051582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 332051582) = 191102976 * k + 166025791 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 166025791) = 286654464 * k + 249038687 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 249038687) = 429981696 * k + 373558031 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 373558031) = 644972544 * k + 560337047 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 560337047) = 967458816 * k + 840505571 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 840505571) = 1451188224 * k + 1260758357 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1451188224 * k + 1260758357) = 2176782336 * k + 1891137536 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (2176782336 * k + 1891137536) = 1088391168 * k + 945568768 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1088391168 * k + 945568768) = 544195584 * k + 472784384 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 472784384) = 272097792 * k + 236392192 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 236392192) = 136048896 * k + 118196096 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 118196096) = 68024448 * k + 59098048 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59098048) = 34012224 * k + 29549024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29549024) = 17006112 * k + 14774512 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14774512) = 8503056 * k + 7387256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7387256) = 4251528 * k + 3693628 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3693628) = 2125764 * k + 1846814 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1846814) = 1062882 * k + 923407 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 923407) = 1594323 * k + 1385111 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57020 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57020 + 65536 * k)) = 14348907 * k + 12484388 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57020 + 65536 * k)) - 1) = 14348907 * k + 12484388 := by
  constructor
  · have arg_eq : 82 + 576 * (57020 + 65536 * k) = 37748736 * k + 32843602 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32843602) = 18874368 * k + 16421801 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16421801) = 28311552 * k + 24632702 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24632702) = 14155776 * k + 12316351 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12316351) = 21233664 * k + 18474527 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18474527) = 31850496 * k + 27711791 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27711791) = 47775744 * k + 41567687 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41567687) = 71663616 * k + 62351531 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 62351531) = 107495424 * k + 93527297 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 93527297) = 161243136 * k + 140290946 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 140290946) = 80621568 * k + 70145473 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70145473) = 120932352 * k + 105218210 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105218210) = 60466176 * k + 52609105 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52609105) = 90699264 * k + 78913658 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 78913658) = 45349632 * k + 39456829 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 39456829) = 68024448 * k + 59185244 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59185244) = 34012224 * k + 29592622 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29592622) = 17006112 * k + 14796311 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14796311) = 25509168 * k + 22194467 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22194467) = 38263752 * k + 33291701 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 33291701) = 57395628 * k + 49937552 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 49937552) = 28697814 * k + 24968776 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 24968776) = 14348907 * k + 12484388 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57020 + 65536 * k)) - 1 = 339738624 * k + 295592417 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 295592417) = 509607936 * k + 443388626 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 443388626) = 254803968 * k + 221694313 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 221694313) = 382205952 * k + 332541470 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 332541470) = 191102976 * k + 166270735 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 166270735) = 286654464 * k + 249406103 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 249406103) = 429981696 * k + 374109155 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 374109155) = 644972544 * k + 561163733 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 561163733) = 967458816 * k + 841745600 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 841745600) = 483729408 * k + 420872800 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 420872800) = 241864704 * k + 210436400 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 210436400) = 120932352 * k + 105218200 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105218200) = 60466176 * k + 52609100 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52609100) = 30233088 * k + 26304550 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26304550) = 15116544 * k + 13152275 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13152275) = 22674816 * k + 19728413 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19728413) = 34012224 * k + 29592620 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29592620) = 17006112 * k + 14796310 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14796310) = 8503056 * k + 7398155 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7398155) = 12754584 * k + 11097233 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11097233) = 19131876 * k + 16645850 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16645850) = 9565938 * k + 8322925 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8322925) = 14348907 * k + 12484388 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57052 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57052 + 65536 * k)) = 4782969 * k + 4163798 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57052 + 65536 * k)) - 1) = 4782969 * k + 4163798 := by
  constructor
  · have arg_eq : 82 + 576 * (57052 + 65536 * k) = 37748736 * k + 32862034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32862034) = 18874368 * k + 16431017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16431017) = 28311552 * k + 24646526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24646526) = 14155776 * k + 12323263 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12323263) = 21233664 * k + 18484895 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18484895) = 31850496 * k + 27727343 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27727343) = 47775744 * k + 41591015 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41591015) = 71663616 * k + 62386523 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 62386523) = 107495424 * k + 93579785 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 93579785) = 161243136 * k + 140369678 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 140369678) = 80621568 * k + 70184839 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70184839) = 120932352 * k + 105277259 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105277259) = 181398528 * k + 157915889 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 157915889) = 272097792 * k + 236873834 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 236873834) = 136048896 * k + 118436917 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 118436917) = 204073344 * k + 177655376 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 177655376) = 102036672 * k + 88827688 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 88827688) = 51018336 * k + 44413844 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 44413844) = 25509168 * k + 22206922 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22206922) = 12754584 * k + 11103461 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11103461) = 19131876 * k + 16655192 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16655192) = 9565938 * k + 8327596 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8327596) = 4782969 * k + 4163798 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57052 + 65536 * k)) - 1 = 339738624 * k + 295758305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 295758305) = 509607936 * k + 443637458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 443637458) = 254803968 * k + 221818729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 221818729) = 382205952 * k + 332728094 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 332728094) = 191102976 * k + 166364047 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 166364047) = 286654464 * k + 249546071 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 249546071) = 429981696 * k + 374319107 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 374319107) = 644972544 * k + 561478661 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 561478661) = 967458816 * k + 842217992 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 842217992) = 483729408 * k + 421108996 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 421108996) = 241864704 * k + 210554498 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 210554498) = 120932352 * k + 105277249 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105277249) = 181398528 * k + 157915874 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 157915874) = 90699264 * k + 78957937 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 78957937) = 136048896 * k + 118436906 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 118436906) = 68024448 * k + 59218453 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59218453) = 102036672 * k + 88827680 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 88827680) = 51018336 * k + 44413840 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 44413840) = 25509168 * k + 22206920 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22206920) = 12754584 * k + 11103460 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11103460) = 6377292 * k + 5551730 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5551730) = 3188646 * k + 2775865 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2775865) = 4782969 * k + 4163798 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57084 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57084 + 65536 * k)) = 14348907 * k + 12498401 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57084 + 65536 * k)) - 1) = 14348907 * k + 12498401 := by
  constructor
  · have arg_eq : 82 + 576 * (57084 + 65536 * k) = 37748736 * k + 32880466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32880466) = 18874368 * k + 16440233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16440233) = 28311552 * k + 24660350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24660350) = 14155776 * k + 12330175 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12330175) = 21233664 * k + 18495263 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18495263) = 31850496 * k + 27742895 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27742895) = 47775744 * k + 41614343 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41614343) = 71663616 * k + 62421515 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 62421515) = 107495424 * k + 93632273 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 93632273) = 161243136 * k + 140448410 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 140448410) = 80621568 * k + 70224205 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70224205) = 120932352 * k + 105336308 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105336308) = 60466176 * k + 52668154 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52668154) = 30233088 * k + 26334077 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26334077) = 45349632 * k + 39501116 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 39501116) = 22674816 * k + 19750558 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19750558) = 11337408 * k + 9875279 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9875279) = 17006112 * k + 14812919 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14812919) = 25509168 * k + 22219379 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22219379) = 38263752 * k + 33329069 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 33329069) = 57395628 * k + 49993604 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 49993604) = 28697814 * k + 24996802 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 24996802) = 14348907 * k + 12498401 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57084 + 65536 * k)) - 1 = 339738624 * k + 295924193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 295924193) = 509607936 * k + 443886290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 443886290) = 254803968 * k + 221943145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 221943145) = 382205952 * k + 332914718 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 332914718) = 191102976 * k + 166457359 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 166457359) = 286654464 * k + 249686039 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 249686039) = 429981696 * k + 374529059 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 374529059) = 644972544 * k + 561793589 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 561793589) = 967458816 * k + 842690384 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 842690384) = 483729408 * k + 421345192 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 421345192) = 241864704 * k + 210672596 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 210672596) = 120932352 * k + 105336298 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105336298) = 60466176 * k + 52668149 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52668149) = 90699264 * k + 79002224 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 79002224) = 45349632 * k + 39501112 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 39501112) = 22674816 * k + 19750556 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 19750556) = 11337408 * k + 9875278 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9875278) = 5668704 * k + 4937639 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4937639) = 8503056 * k + 7406459 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7406459) = 12754584 * k + 11109689 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11109689) = 19131876 * k + 16664534 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16664534) = 9565938 * k + 8332267 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8332267) = 14348907 * k + 12498401 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57278 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57278 + 65536 * k)) = 4782969 * k + 4180292 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57278 + 65536 * k)) - 1) = 4782969 * k + 4180292 := by
  constructor
  · have arg_eq : 82 + 576 * (57278 + 65536 * k) = 37748736 * k + 32992210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 32992210) = 18874368 * k + 16496105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16496105) = 28311552 * k + 24744158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24744158) = 14155776 * k + 12372079 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12372079) = 21233664 * k + 18558119 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18558119) = 31850496 * k + 27837179 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27837179) = 47775744 * k + 41755769 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41755769) = 71663616 * k + 62633654 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 62633654) = 35831808 * k + 31316827 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 31316827) = 53747712 * k + 46975241 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 46975241) = 80621568 * k + 70462862 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70462862) = 40310784 * k + 35231431 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 35231431) = 60466176 * k + 52847147 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 52847147) = 90699264 * k + 79270721 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 79270721) = 136048896 * k + 118906082 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 118906082) = 68024448 * k + 59453041 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59453041) = 102036672 * k + 89179562 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 89179562) = 51018336 * k + 44589781 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 44589781) = 76527504 * k + 66884672 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 66884672) = 38263752 * k + 33442336 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 33442336) = 19131876 * k + 16721168 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16721168) = 9565938 * k + 8360584 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8360584) = 4782969 * k + 4180292 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57278 + 65536 * k)) - 1 = 339738624 * k + 296929889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 296929889) = 509607936 * k + 445394834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 445394834) = 254803968 * k + 222697417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 222697417) = 382205952 * k + 334046126 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 334046126) = 191102976 * k + 167023063 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 167023063) = 286654464 * k + 250534595 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 250534595) = 429981696 * k + 375801893 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 375801893) = 644972544 * k + 563702840 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 563702840) = 322486272 * k + 281851420 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 281851420) = 161243136 * k + 140925710 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 140925710) = 80621568 * k + 70462855 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70462855) = 120932352 * k + 105694283 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 105694283) = 181398528 * k + 158541425 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 158541425) = 272097792 * k + 237812138 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 237812138) = 136048896 * k + 118906069 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 118906069) = 204073344 * k + 178359104 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 178359104) = 102036672 * k + 89179552 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 89179552) = 51018336 * k + 44589776 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 44589776) = 25509168 * k + 22294888 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22294888) = 12754584 * k + 11147444 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11147444) = 6377292 * k + 5573722 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5573722) = 3188646 * k + 2786861 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2786861) = 4782969 * k + 4180292 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57569 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57569 + 65536 * k)) = 14348907 * k + 12604592 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57569 + 65536 * k)) - 1) = 14348907 * k + 12604592 := by
  constructor
  · have arg_eq : 82 + 576 * (57569 + 65536 * k) = 37748736 * k + 33159826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33159826) = 18874368 * k + 16579913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16579913) = 28311552 * k + 24869870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24869870) = 14155776 * k + 12434935 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12434935) = 21233664 * k + 18652403 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18652403) = 31850496 * k + 27978605 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 27978605) = 47775744 * k + 41967908 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 41967908) = 23887872 * k + 20983954 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 20983954) = 11943936 * k + 10491977 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10491977) = 17915904 * k + 15737966 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 15737966) = 8957952 * k + 7868983 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 7868983) = 13436928 * k + 11803475 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 11803475) = 20155392 * k + 17705213 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17705213) = 30233088 * k + 26557820 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26557820) = 15116544 * k + 13278910 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13278910) = 7558272 * k + 6639455 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6639455) = 11337408 * k + 9959183 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 9959183) = 17006112 * k + 14938775 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14938775) = 25509168 * k + 22408163 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22408163) = 38263752 * k + 33612245 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 33612245) = 57395628 * k + 50418368 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 50418368) = 28697814 * k + 25209184 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 25209184) = 14348907 * k + 12604592 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57569 + 65536 * k)) - 1 = 339738624 * k + 298438433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 298438433) = 509607936 * k + 447657650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 447657650) = 254803968 * k + 223828825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 223828825) = 382205952 * k + 335743238 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 335743238) = 191102976 * k + 167871619 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 167871619) = 286654464 * k + 251807429 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 251807429) = 429981696 * k + 377711144 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 377711144) = 214990848 * k + 188855572 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 188855572) = 107495424 * k + 94427786 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 94427786) = 53747712 * k + 47213893 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 47213893) = 80621568 * k + 70820840 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 70820840) = 40310784 * k + 35410420 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 35410420) = 20155392 * k + 17705210 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17705210) = 10077696 * k + 8852605 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 8852605) = 15116544 * k + 13278908 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13278908) = 7558272 * k + 6639454 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6639454) = 3779136 * k + 3319727 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3319727) = 5668704 * k + 4979591 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4979591) = 8503056 * k + 7469387 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 7469387) = 12754584 * k + 11204081 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11204081) = 19131876 * k + 16806122 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16806122) = 9565938 * k + 8403061 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8403061) = 14348907 * k + 12604592 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57620 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57620 + 65536 * k)) = 4782969 * k + 4205252 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57620 + 65536 * k)) - 1) = 4782969 * k + 4205252 := by
  constructor
  · have arg_eq : 82 + 576 * (57620 + 65536 * k) = 37748736 * k + 33189202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33189202) = 18874368 * k + 16594601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16594601) = 28311552 * k + 24891902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 24891902) = 14155776 * k + 12445951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12445951) = 21233664 * k + 18668927 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18668927) = 31850496 * k + 28003391 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28003391) = 47775744 * k + 42005087 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 42005087) = 71663616 * k + 63007631 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 63007631) = 107495424 * k + 94511447 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 94511447) = 161243136 * k + 141767171 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 141767171) = 241864704 * k + 212650757 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 212650757) = 362797056 * k + 318976136 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 318976136) = 181398528 * k + 159488068 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 159488068) = 90699264 * k + 79744034 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 79744034) = 45349632 * k + 39872017 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 39872017) = 68024448 * k + 59808026 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59808026) = 34012224 * k + 29904013 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29904013) = 51018336 * k + 44856020 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 44856020) = 25509168 * k + 22428010 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22428010) = 12754584 * k + 11214005 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11214005) = 19131876 * k + 16821008 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 16821008) = 9565938 * k + 8410504 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 8410504) = 4782969 * k + 4205252 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57620 + 65536 * k)) - 1 = 339738624 * k + 298702817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 298702817) = 509607936 * k + 448054226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 448054226) = 254803968 * k + 224027113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 224027113) = 382205952 * k + 336040670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 336040670) = 191102976 * k + 168020335 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 168020335) = 286654464 * k + 252030503 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 252030503) = 429981696 * k + 378045755 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 378045755) = 644972544 * k + 567068633 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 567068633) = 967458816 * k + 850602950 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 850602950) = 483729408 * k + 425301475 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 425301475) = 725594112 * k + 637952213 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 637952213) = 1088391168 * k + 956928320 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1088391168 * k + 956928320) = 544195584 * k + 478464160 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 478464160) = 272097792 * k + 239232080 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 239232080) = 136048896 * k + 119616040 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 119616040) = 68024448 * k + 59808020 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 59808020) = 34012224 * k + 29904010 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 29904010) = 17006112 * k + 14952005 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 14952005) = 25509168 * k + 22428008 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 22428008) = 12754584 * k + 11214004 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 11214004) = 6377292 * k + 5607002 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5607002) = 3188646 * k + 2803501 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2803501) = 4782969 * k + 4205252 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_57933 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (57933 + 65536 * k)) = 1594323 * k + 1409366 ∧
    shortcutStep^[22] (9 * (82 + 576 * (57933 + 65536 * k)) - 1) = 1594323 * k + 1409366 := by
  constructor
  · have arg_eq : 82 + 576 * (57933 + 65536 * k) = 37748736 * k + 33369490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 33369490) = 18874368 * k + 16684745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 16684745) = 28311552 * k + 25027118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 25027118) = 14155776 * k + 12513559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 12513559) = 21233664 * k + 18770339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 18770339) = 31850496 * k + 28155509 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 28155509) = 47775744 * k + 42233264 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 42233264) = 23887872 * k + 21116632 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 21116632) = 11943936 * k + 10558316 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 10558316) = 5971968 * k + 5279158 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 5279158) = 2985984 * k + 2639579 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2639579) = 4478976 * k + 3959369 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3959369) = 6718464 * k + 5939054 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 5939054) = 3359232 * k + 2969527 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2969527) = 5038848 * k + 4454291 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 4454291) = 7558272 * k + 6681437 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6681437) = 11337408 * k + 10022156 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 10022156) = 5668704 * k + 5011078 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5011078) = 2834352 * k + 2505539 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2505539) = 4251528 * k + 3758309 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3758309) = 6377292 * k + 5637464 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 5637464) = 3188646 * k + 2818732 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2818732) = 1594323 * k + 1409366 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (57933 + 65536 * k)) - 1 = 339738624 * k + 300325409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 300325409) = 509607936 * k + 450488114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 450488114) = 254803968 * k + 225244057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 225244057) = 382205952 * k + 337866086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 337866086) = 191102976 * k + 168933043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 168933043) = 286654464 * k + 253399565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 253399565) = 429981696 * k + 380099348 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 380099348) = 214990848 * k + 190049674 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 190049674) = 107495424 * k + 95024837 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 95024837) = 161243136 * k + 142537256 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 142537256) = 80621568 * k + 71268628 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 71268628) = 40310784 * k + 35634314 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 35634314) = 20155392 * k + 17817157 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 17817157) = 30233088 * k + 26725736 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 26725736) = 15116544 * k + 13362868 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 13362868) = 7558272 * k + 6681434 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 6681434) = 3779136 * k + 3340717 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 3340717) = 5668704 * k + 5011076 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 5011076) = 2834352 * k + 2505538 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2505538) = 1417176 * k + 1252769 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1252769) = 2125764 * k + 1879154 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1879154) = 1062882 * k + 939577 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 939577) = 1594323 * k + 1409366 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22O
