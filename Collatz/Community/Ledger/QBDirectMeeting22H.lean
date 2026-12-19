import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, H: new classes mod 65536

lean-e, 2026-12-16. Shard H of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22H

open CollatzConjecture.QBDirectMeeting

theorem meet22_24933 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (24933 + 65536 * k)) = 531441 * k + 202187 ∧
    shortcutStep^[22] (9 * (82 + 576 * (24933 + 65536 * k)) - 1) = 531441 * k + 202187 := by
  constructor
  · have arg_eq : 82 + 576 * (24933 + 65536 * k) = 37748736 * k + 14361490 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14361490) = 18874368 * k + 7180745 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7180745) = 28311552 * k + 10771118 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10771118) = 14155776 * k + 5385559 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5385559) = 21233664 * k + 8078339 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8078339) = 31850496 * k + 12117509 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12117509) = 47775744 * k + 18176264 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18176264) = 23887872 * k + 9088132 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9088132) = 11943936 * k + 4544066 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4544066) = 5971968 * k + 2272033 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2272033) = 8957952 * k + 3408050 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3408050) = 4478976 * k + 1704025 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1704025) = 6718464 * k + 2556038 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2556038) = 3359232 * k + 1278019 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1278019) = 5038848 * k + 1917029 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1917029) = 7558272 * k + 2875544 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2875544) = 3779136 * k + 1437772 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1437772) = 1889568 * k + 718886 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 718886) = 944784 * k + 359443 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 359443) = 1417176 * k + 539165 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 539165) = 2125764 * k + 808748 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 808748) = 1062882 * k + 404374 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 404374) = 531441 * k + 202187 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (24933 + 65536 * k)) - 1 = 339738624 * k + 129253409 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 129253409) = 509607936 * k + 193880114 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 193880114) = 254803968 * k + 96940057 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 96940057) = 382205952 * k + 145410086 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 145410086) = 191102976 * k + 72705043 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 72705043) = 286654464 * k + 109057565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 109057565) = 429981696 * k + 163586348 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 163586348) = 214990848 * k + 81793174 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 81793174) = 107495424 * k + 40896587 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 40896587) = 161243136 * k + 61344881 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 61344881) = 241864704 * k + 92017322 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 92017322) = 120932352 * k + 46008661 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 46008661) = 181398528 * k + 69012992 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 69012992) = 90699264 * k + 34506496 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 34506496) = 45349632 * k + 17253248 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17253248) = 22674816 * k + 8626624 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8626624) = 11337408 * k + 4313312 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4313312) = 5668704 * k + 2156656 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2156656) = 2834352 * k + 1078328 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1078328) = 1417176 * k + 539164 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 539164) = 708588 * k + 269582 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 269582) = 354294 * k + 134791 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 134791) = 531441 * k + 202187 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_24993 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (24993 + 65536 * k)) = 4782969 * k + 1824059 ∧
    shortcutStep^[22] (9 * (82 + 576 * (24993 + 65536 * k)) - 1) = 4782969 * k + 1824059 := by
  constructor
  · have arg_eq : 82 + 576 * (24993 + 65536 * k) = 37748736 * k + 14396050 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14396050) = 18874368 * k + 7198025 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7198025) = 28311552 * k + 10797038 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10797038) = 14155776 * k + 5398519 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5398519) = 21233664 * k + 8097779 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8097779) = 31850496 * k + 12146669 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12146669) = 47775744 * k + 18220004 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18220004) = 23887872 * k + 9110002 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9110002) = 11943936 * k + 4555001 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4555001) = 17915904 * k + 6832502 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6832502) = 8957952 * k + 3416251 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3416251) = 13436928 * k + 5124377 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5124377) = 20155392 * k + 7686566 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7686566) = 10077696 * k + 3843283 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3843283) = 15116544 * k + 5764925 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5764925) = 22674816 * k + 8647388 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8647388) = 11337408 * k + 4323694 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4323694) = 5668704 * k + 2161847 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2161847) = 8503056 * k + 3242771 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3242771) = 12754584 * k + 4864157 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4864157) = 19131876 * k + 7296236 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7296236) = 9565938 * k + 3648118 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3648118) = 4782969 * k + 1824059 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (24993 + 65536 * k)) - 1 = 339738624 * k + 129564449 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 129564449) = 509607936 * k + 194346674 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 194346674) = 254803968 * k + 97173337 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 97173337) = 382205952 * k + 145760006 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 145760006) = 191102976 * k + 72880003 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 72880003) = 286654464 * k + 109320005 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 109320005) = 429981696 * k + 163980008 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 163980008) = 214990848 * k + 81990004 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 81990004) = 107495424 * k + 40995002 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 40995002) = 53747712 * k + 20497501 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 20497501) = 80621568 * k + 30746252 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 30746252) = 40310784 * k + 15373126 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 15373126) = 20155392 * k + 7686563 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7686563) = 30233088 * k + 11529845 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11529845) = 45349632 * k + 17294768 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17294768) = 22674816 * k + 8647384 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8647384) = 11337408 * k + 4323692 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4323692) = 5668704 * k + 2161846 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2161846) = 2834352 * k + 1080923 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1080923) = 4251528 * k + 1621385 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1621385) = 6377292 * k + 2432078 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2432078) = 3188646 * k + 1216039 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1216039) = 4782969 * k + 1824059 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25067 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25067 + 65536 * k)) = 4782969 * k + 1829459 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25067 + 65536 * k)) - 1) = 4782969 * k + 1829459 := by
  constructor
  · have arg_eq : 82 + 576 * (25067 + 65536 * k) = 37748736 * k + 14438674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14438674) = 18874368 * k + 7219337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7219337) = 28311552 * k + 10829006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10829006) = 14155776 * k + 5414503 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5414503) = 21233664 * k + 8121755 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8121755) = 31850496 * k + 12182633 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12182633) = 47775744 * k + 18273950 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18273950) = 23887872 * k + 9136975 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9136975) = 35831808 * k + 13705463 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13705463) = 53747712 * k + 20558195 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 20558195) = 80621568 * k + 30837293 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 30837293) = 120932352 * k + 46255940 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 46255940) = 60466176 * k + 23127970 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 23127970) = 30233088 * k + 11563985 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11563985) = 45349632 * k + 17345978 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17345978) = 22674816 * k + 8672989 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8672989) = 34012224 * k + 13009484 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13009484) = 17006112 * k + 6504742 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6504742) = 8503056 * k + 3252371 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3252371) = 12754584 * k + 4878557 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4878557) = 19131876 * k + 7317836 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7317836) = 9565938 * k + 3658918 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3658918) = 4782969 * k + 1829459 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25067 + 65536 * k)) - 1 = 339738624 * k + 129948065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 129948065) = 509607936 * k + 194922098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 194922098) = 254803968 * k + 97461049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 97461049) = 382205952 * k + 146191574 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 146191574) = 191102976 * k + 73095787 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 73095787) = 286654464 * k + 109643681 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 109643681) = 429981696 * k + 164465522 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 164465522) = 214990848 * k + 82232761 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 82232761) = 322486272 * k + 123349142 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 123349142) = 161243136 * k + 61674571 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 61674571) = 241864704 * k + 92511857 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 92511857) = 362797056 * k + 138767786 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 138767786) = 181398528 * k + 69383893 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 69383893) = 272097792 * k + 104075840 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 104075840) = 136048896 * k + 52037920 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 52037920) = 68024448 * k + 26018960 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 26018960) = 34012224 * k + 13009480 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13009480) = 17006112 * k + 6504740 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6504740) = 8503056 * k + 3252370 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3252370) = 4251528 * k + 1626185 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1626185) = 6377292 * k + 2439278 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2439278) = 3188646 * k + 1219639 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1219639) = 4782969 * k + 1829459 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25172 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25172 + 65536 * k)) = 14348907 * k + 5511365 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25172 + 65536 * k)) - 1) = 14348907 * k + 5511365 := by
  constructor
  · have arg_eq : 82 + 576 * (25172 + 65536 * k) = 37748736 * k + 14499154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14499154) = 18874368 * k + 7249577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7249577) = 28311552 * k + 10874366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10874366) = 14155776 * k + 5437183 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5437183) = 21233664 * k + 8155775 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8155775) = 31850496 * k + 12233663 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12233663) = 47775744 * k + 18350495 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18350495) = 71663616 * k + 27525743 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 27525743) = 107495424 * k + 41288615 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 41288615) = 161243136 * k + 61932923 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 61932923) = 241864704 * k + 92899385 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 92899385) = 362797056 * k + 139349078 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 139349078) = 181398528 * k + 69674539 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 69674539) = 272097792 * k + 104511809 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 104511809) = 408146688 * k + 156767714 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 156767714) = 204073344 * k + 78383857 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 78383857) = 306110016 * k + 117575786 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (306110016 * k + 117575786) = 153055008 * k + 58787893 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (153055008 * k + 58787893) = 229582512 * k + 88181840 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (229582512 * k + 88181840) = 114791256 * k + 44090920 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (114791256 * k + 44090920) = 57395628 * k + 22045460 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 22045460) = 28697814 * k + 11022730 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 11022730) = 14348907 * k + 5511365 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25172 + 65536 * k)) - 1 = 339738624 * k + 130492385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 130492385) = 509607936 * k + 195738578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 195738578) = 254803968 * k + 97869289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 97869289) = 382205952 * k + 146803934 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 146803934) = 191102976 * k + 73401967 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 73401967) = 286654464 * k + 110102951 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 110102951) = 429981696 * k + 165154427 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 165154427) = 644972544 * k + 247731641 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 247731641) = 967458816 * k + 371597462 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 371597462) = 483729408 * k + 185798731 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 185798731) = 725594112 * k + 278698097 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (725594112 * k + 278698097) = 1088391168 * k + 418047146 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1088391168 * k + 418047146) = 544195584 * k + 209023573 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (544195584 * k + 209023573) = 816293376 * k + 313535360 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (816293376 * k + 313535360) = 408146688 * k + 156767680 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (408146688 * k + 156767680) = 204073344 * k + 78383840 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 78383840) = 102036672 * k + 39191920 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 39191920) = 51018336 * k + 19595960 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 19595960) = 25509168 * k + 9797980 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 9797980) = 12754584 * k + 4898990 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4898990) = 6377292 * k + 2449495 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2449495) = 9565938 * k + 3674243 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3674243) = 14348907 * k + 5511365 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25226 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25226 + 65536 * k)) = 531441 * k + 204563 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25226 + 65536 * k)) - 1) = 531441 * k + 204563 := by
  constructor
  · have arg_eq : 82 + 576 * (25226 + 65536 * k) = 37748736 * k + 14530258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14530258) = 18874368 * k + 7265129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7265129) = 28311552 * k + 10897694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10897694) = 14155776 * k + 5448847 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5448847) = 21233664 * k + 8173271 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8173271) = 31850496 * k + 12259907 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12259907) = 47775744 * k + 18389861 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18389861) = 71663616 * k + 27584792 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 27584792) = 35831808 * k + 13792396 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13792396) = 17915904 * k + 6896198 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6896198) = 8957952 * k + 3448099 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3448099) = 13436928 * k + 5172149 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5172149) = 20155392 * k + 7758224 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7758224) = 10077696 * k + 3879112 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3879112) = 5038848 * k + 1939556 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1939556) = 2519424 * k + 969778 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 969778) = 1259712 * k + 484889 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 484889) = 1889568 * k + 727334 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 727334) = 944784 * k + 363667 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 363667) = 1417176 * k + 545501 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 545501) = 2125764 * k + 818252 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 818252) = 1062882 * k + 409126 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 409126) = 531441 * k + 204563 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25226 + 65536 * k)) - 1 = 339738624 * k + 130772321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 130772321) = 509607936 * k + 196158482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 196158482) = 254803968 * k + 98079241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 98079241) = 382205952 * k + 147118862 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 147118862) = 191102976 * k + 73559431 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 73559431) = 286654464 * k + 110339147 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 110339147) = 429981696 * k + 165508721 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 165508721) = 644972544 * k + 248263082 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 248263082) = 322486272 * k + 124131541 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 124131541) = 483729408 * k + 186197312 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 186197312) = 241864704 * k + 93098656 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 93098656) = 120932352 * k + 46549328 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 46549328) = 60466176 * k + 23274664 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 23274664) = 30233088 * k + 11637332 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11637332) = 15116544 * k + 5818666 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5818666) = 7558272 * k + 2909333 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2909333) = 11337408 * k + 4364000 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4364000) = 5668704 * k + 2182000 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2182000) = 2834352 * k + 1091000 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1091000) = 1417176 * k + 545500 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 545500) = 708588 * k + 272750 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 272750) = 354294 * k + 136375 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 136375) = 531441 * k + 204563 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25278 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25278 + 65536 * k)) = 4782969 * k + 1844858 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25278 + 65536 * k)) - 1) = 4782969 * k + 1844858 := by
  constructor
  · have arg_eq : 82 + 576 * (25278 + 65536 * k) = 37748736 * k + 14560210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14560210) = 18874368 * k + 7280105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7280105) = 28311552 * k + 10920158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10920158) = 14155776 * k + 5460079 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5460079) = 21233664 * k + 8190119 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8190119) = 31850496 * k + 12285179 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12285179) = 47775744 * k + 18427769 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18427769) = 71663616 * k + 27641654 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 27641654) = 35831808 * k + 13820827 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 13820827) = 53747712 * k + 20731241 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 20731241) = 80621568 * k + 31096862 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 31096862) = 40310784 * k + 15548431 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 15548431) = 60466176 * k + 23322647 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 23322647) = 90699264 * k + 34983971 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 34983971) = 136048896 * k + 52475957 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 52475957) = 204073344 * k + 78713936 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (204073344 * k + 78713936) = 102036672 * k + 39356968 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 39356968) = 51018336 * k + 19678484 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 19678484) = 25509168 * k + 9839242 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 9839242) = 12754584 * k + 4919621 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4919621) = 19131876 * k + 7379432 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7379432) = 9565938 * k + 3689716 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3689716) = 4782969 * k + 1844858 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25278 + 65536 * k)) - 1 = 339738624 * k + 131041889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 131041889) = 509607936 * k + 196562834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 196562834) = 254803968 * k + 98281417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 98281417) = 382205952 * k + 147422126 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 147422126) = 191102976 * k + 73711063 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 73711063) = 286654464 * k + 110566595 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 110566595) = 429981696 * k + 165849893 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 165849893) = 644972544 * k + 248774840 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 248774840) = 322486272 * k + 124387420 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 124387420) = 161243136 * k + 62193710 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 62193710) = 80621568 * k + 31096855 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 31096855) = 120932352 * k + 46645283 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 46645283) = 181398528 * k + 69967925 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 69967925) = 272097792 * k + 104951888 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (272097792 * k + 104951888) = 136048896 * k + 52475944 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 52475944) = 68024448 * k + 26237972 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 26237972) = 34012224 * k + 13118986 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13118986) = 17006112 * k + 6559493 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6559493) = 25509168 * k + 9839240 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 9839240) = 12754584 * k + 4919620 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4919620) = 6377292 * k + 2459810 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2459810) = 3188646 * k + 1229905 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1229905) = 4782969 * k + 1844858 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25377 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25377 + 65536 * k)) = 4782969 * k + 1852085 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25377 + 65536 * k)) - 1) = 4782969 * k + 1852085 := by
  constructor
  · have arg_eq : 82 + 576 * (25377 + 65536 * k) = 37748736 * k + 14617234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14617234) = 18874368 * k + 7308617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7308617) = 28311552 * k + 10962926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10962926) = 14155776 * k + 5481463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5481463) = 21233664 * k + 8222195 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8222195) = 31850496 * k + 12333293 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12333293) = 47775744 * k + 18499940 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18499940) = 23887872 * k + 9249970 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9249970) = 11943936 * k + 4624985 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4624985) = 17915904 * k + 6937478 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 6937478) = 8957952 * k + 3468739 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3468739) = 13436928 * k + 5203109 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5203109) = 20155392 * k + 7804664 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7804664) = 10077696 * k + 3902332 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3902332) = 5038848 * k + 1951166 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1951166) = 2519424 * k + 975583 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 975583) = 3779136 * k + 1463375 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1463375) = 5668704 * k + 2195063 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2195063) = 8503056 * k + 3292595 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3292595) = 12754584 * k + 4938893 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4938893) = 19131876 * k + 7408340 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7408340) = 9565938 * k + 3704170 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3704170) = 4782969 * k + 1852085 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25377 + 65536 * k)) - 1 = 339738624 * k + 131555105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 131555105) = 509607936 * k + 197332658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 197332658) = 254803968 * k + 98666329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 98666329) = 382205952 * k + 147999494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 147999494) = 191102976 * k + 73999747 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 73999747) = 286654464 * k + 110999621 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 110999621) = 429981696 * k + 166499432 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 166499432) = 214990848 * k + 83249716 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 83249716) = 107495424 * k + 41624858 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 41624858) = 53747712 * k + 20812429 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 20812429) = 80621568 * k + 31218644 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 31218644) = 40310784 * k + 15609322 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 15609322) = 20155392 * k + 7804661 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7804661) = 30233088 * k + 11706992 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11706992) = 15116544 * k + 5853496 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5853496) = 7558272 * k + 2926748 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2926748) = 3779136 * k + 1463374 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1463374) = 1889568 * k + 731687 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 731687) = 2834352 * k + 1097531 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1097531) = 4251528 * k + 1646297 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1646297) = 6377292 * k + 2469446 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2469446) = 3188646 * k + 1234723 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1234723) = 4782969 * k + 1852085 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25907 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25907 + 65536 * k)) = 4782969 * k + 1890764 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25907 + 65536 * k)) - 1) = 4782969 * k + 1890764 := by
  constructor
  · have arg_eq : 82 + 576 * (25907 + 65536 * k) = 37748736 * k + 14922514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14922514) = 18874368 * k + 7461257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7461257) = 28311552 * k + 11191886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11191886) = 14155776 * k + 5595943 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5595943) = 21233664 * k + 8393915 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8393915) = 31850496 * k + 12590873 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12590873) = 47775744 * k + 18886310 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18886310) = 23887872 * k + 9443155 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9443155) = 35831808 * k + 14164733 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 14164733) = 53747712 * k + 21247100 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 21247100) = 26873856 * k + 10623550 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 10623550) = 13436928 * k + 5311775 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5311775) = 20155392 * k + 7967663 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7967663) = 30233088 * k + 11951495 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11951495) = 45349632 * k + 17927243 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17927243) = 68024448 * k + 26890865 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 26890865) = 102036672 * k + 40336298 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 40336298) = 51018336 * k + 20168149 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 20168149) = 76527504 * k + 30252224 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 30252224) = 38263752 * k + 15126112 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 15126112) = 19131876 * k + 7563056 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7563056) = 9565938 * k + 3781528 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3781528) = 4782969 * k + 1890764 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25907 + 65536 * k)) - 1 = 339738624 * k + 134302625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 134302625) = 509607936 * k + 201453938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 201453938) = 254803968 * k + 100726969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 100726969) = 382205952 * k + 151090454 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 151090454) = 191102976 * k + 75545227 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 75545227) = 286654464 * k + 113317841 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 113317841) = 429981696 * k + 169976762 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 169976762) = 214990848 * k + 84988381 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 84988381) = 322486272 * k + 127482572 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 127482572) = 161243136 * k + 63741286 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 63741286) = 80621568 * k + 31870643 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 31870643) = 120932352 * k + 47805965 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 47805965) = 181398528 * k + 71708948 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 71708948) = 90699264 * k + 35854474 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 35854474) = 45349632 * k + 17927237 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17927237) = 68024448 * k + 26890856 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 26890856) = 34012224 * k + 13445428 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13445428) = 17006112 * k + 6722714 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6722714) = 8503056 * k + 3361357 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3361357) = 12754584 * k + 5042036 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5042036) = 6377292 * k + 2521018 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2521018) = 3188646 * k + 1260509 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1260509) = 4782969 * k + 1890764 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_25919 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (25919 + 65536 * k)) = 4782969 * k + 1891640 ∧
    shortcutStep^[22] (9 * (82 + 576 * (25919 + 65536 * k)) - 1) = 4782969 * k + 1891640 := by
  constructor
  · have arg_eq : 82 + 576 * (25919 + 65536 * k) = 37748736 * k + 14929426 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 14929426) = 18874368 * k + 7464713 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7464713) = 28311552 * k + 11197070 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11197070) = 14155776 * k + 5598535 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5598535) = 21233664 * k + 8397803 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8397803) = 31850496 * k + 12596705 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12596705) = 47775744 * k + 18895058 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 18895058) = 23887872 * k + 9447529 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9447529) = 35831808 * k + 14171294 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 14171294) = 17915904 * k + 7085647 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7085647) = 26873856 * k + 10628471 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 10628471) = 40310784 * k + 15942707 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 15942707) = 60466176 * k + 23914061 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 23914061) = 90699264 * k + 35871092 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 35871092) = 45349632 * k + 17935546 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17935546) = 22674816 * k + 8967773 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 8967773) = 34012224 * k + 13451660 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13451660) = 17006112 * k + 6725830 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6725830) = 8503056 * k + 3362915 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3362915) = 12754584 * k + 5044373 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5044373) = 19131876 * k + 7566560 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7566560) = 9565938 * k + 3783280 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3783280) = 4782969 * k + 1891640 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (25919 + 65536 * k)) - 1 = 339738624 * k + 134364833 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 134364833) = 509607936 * k + 201547250 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 201547250) = 254803968 * k + 100773625 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 100773625) = 382205952 * k + 151160438 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 151160438) = 191102976 * k + 75580219 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 75580219) = 286654464 * k + 113370329 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 113370329) = 429981696 * k + 170055494 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 170055494) = 214990848 * k + 85027747 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 85027747) = 322486272 * k + 127541621 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 127541621) = 483729408 * k + 191312432 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 191312432) = 241864704 * k + 95656216 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 95656216) = 120932352 * k + 47828108 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 47828108) = 60466176 * k + 23914054 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 23914054) = 30233088 * k + 11957027 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 11957027) = 45349632 * k + 17935541 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 17935541) = 68024448 * k + 26903312 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 26903312) = 34012224 * k + 13451656 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13451656) = 17006112 * k + 6725828 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6725828) = 8503056 * k + 3362914 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3362914) = 4251528 * k + 1681457 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1681457) = 6377292 * k + 2522186 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2522186) = 3188646 * k + 1261093 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1261093) = 4782969 * k + 1891640 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_26318 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (26318 + 65536 * k)) = 14348907 * k + 5762279 ∧
    shortcutStep^[22] (9 * (82 + 576 * (26318 + 65536 * k)) - 1) = 14348907 * k + 5762279 := by
  constructor
  · have arg_eq : 82 + 576 * (26318 + 65536 * k) = 37748736 * k + 15159250 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15159250) = 18874368 * k + 7579625 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7579625) = 28311552 * k + 11369438 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11369438) = 14155776 * k + 5684719 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5684719) = 21233664 * k + 8527079 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8527079) = 31850496 * k + 12790619 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12790619) = 47775744 * k + 19185929 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19185929) = 71663616 * k + 28778894 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 28778894) = 35831808 * k + 14389447 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 14389447) = 53747712 * k + 21584171 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 21584171) = 80621568 * k + 32376257 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 32376257) = 120932352 * k + 48564386 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 48564386) = 60466176 * k + 24282193 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 24282193) = 90699264 * k + 36423290 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 36423290) = 45349632 * k + 18211645 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18211645) = 68024448 * k + 27317468 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 27317468) = 34012224 * k + 13658734 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13658734) = 17006112 * k + 6829367 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6829367) = 25509168 * k + 10244051 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10244051) = 38263752 * k + 15366077 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 15366077) = 57395628 * k + 23049116 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 23049116) = 28697814 * k + 11524558 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 11524558) = 14348907 * k + 5762279 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (26318 + 65536 * k)) - 1 = 339738624 * k + 136433249 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 136433249) = 509607936 * k + 204649874 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 204649874) = 254803968 * k + 102324937 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 102324937) = 382205952 * k + 153487406 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 153487406) = 191102976 * k + 76743703 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 76743703) = 286654464 * k + 115115555 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 115115555) = 429981696 * k + 172673333 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 172673333) = 644972544 * k + 259010000 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 259010000) = 322486272 * k + 129505000 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 129505000) = 161243136 * k + 64752500 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 64752500) = 80621568 * k + 32376250 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 32376250) = 40310784 * k + 16188125 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16188125) = 60466176 * k + 24282188 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 24282188) = 30233088 * k + 12141094 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12141094) = 15116544 * k + 6070547 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6070547) = 22674816 * k + 9105821 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9105821) = 34012224 * k + 13658732 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13658732) = 17006112 * k + 6829366 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6829366) = 8503056 * k + 3414683 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3414683) = 12754584 * k + 5122025 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5122025) = 19131876 * k + 7683038 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7683038) = 9565938 * k + 3841519 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3841519) = 14348907 * k + 5762279 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_26382 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (26382 + 65536 * k)) = 14348907 * k + 5776292 ∧
    shortcutStep^[22] (9 * (82 + 576 * (26382 + 65536 * k)) - 1) = 14348907 * k + 5776292 := by
  constructor
  · have arg_eq : 82 + 576 * (26382 + 65536 * k) = 37748736 * k + 15196114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15196114) = 18874368 * k + 7598057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7598057) = 28311552 * k + 11397086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11397086) = 14155776 * k + 5698543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5698543) = 21233664 * k + 8547815 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8547815) = 31850496 * k + 12821723 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12821723) = 47775744 * k + 19232585 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19232585) = 71663616 * k + 28848878 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 28848878) = 35831808 * k + 14424439 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 14424439) = 53747712 * k + 21636659 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 21636659) = 80621568 * k + 32454989 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 32454989) = 120932352 * k + 48682484 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 48682484) = 60466176 * k + 24341242 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 24341242) = 30233088 * k + 12170621 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12170621) = 45349632 * k + 18255932 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18255932) = 22674816 * k + 9127966 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9127966) = 11337408 * k + 4563983 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4563983) = 17006112 * k + 6845975 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6845975) = 25509168 * k + 10268963 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10268963) = 38263752 * k + 15403445 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 15403445) = 57395628 * k + 23105168 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 23105168) = 28697814 * k + 11552584 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 11552584) = 14348907 * k + 5776292 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (26382 + 65536 * k)) - 1 = 339738624 * k + 136765025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 136765025) = 509607936 * k + 205147538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 205147538) = 254803968 * k + 102573769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 102573769) = 382205952 * k + 153860654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 153860654) = 191102976 * k + 76930327 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 76930327) = 286654464 * k + 115395491 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 115395491) = 429981696 * k + 173093237 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 173093237) = 644972544 * k + 259639856 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 259639856) = 322486272 * k + 129819928 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 129819928) = 161243136 * k + 64909964 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 64909964) = 80621568 * k + 32454982 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 32454982) = 40310784 * k + 16227491 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16227491) = 60466176 * k + 24341237 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 24341237) = 90699264 * k + 36511856 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 36511856) = 45349632 * k + 18255928 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18255928) = 22674816 * k + 9127964 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9127964) = 11337408 * k + 4563982 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4563982) = 5668704 * k + 2281991 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2281991) = 8503056 * k + 3422987 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3422987) = 12754584 * k + 5134481 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5134481) = 19131876 * k + 7701722 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7701722) = 9565938 * k + 3850861 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3850861) = 14348907 * k + 5776292 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_26463 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (26463 + 65536 * k)) = 1594323 * k + 643781 ∧
    shortcutStep^[22] (9 * (82 + 576 * (26463 + 65536 * k)) - 1) = 1594323 * k + 643781 := by
  constructor
  · have arg_eq : 82 + 576 * (26463 + 65536 * k) = 37748736 * k + 15242770 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15242770) = 18874368 * k + 7621385 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7621385) = 28311552 * k + 11432078 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11432078) = 14155776 * k + 5716039 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5716039) = 21233664 * k + 8574059 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8574059) = 31850496 * k + 12861089 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12861089) = 47775744 * k + 19291634 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19291634) = 23887872 * k + 9645817 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9645817) = 35831808 * k + 14468726 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 14468726) = 17915904 * k + 7234363 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7234363) = 26873856 * k + 10851545 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 10851545) = 40310784 * k + 16277318 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16277318) = 20155392 * k + 8138659 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8138659) = 30233088 * k + 12207989 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12207989) = 45349632 * k + 18311984 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18311984) = 22674816 * k + 9155992 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9155992) = 11337408 * k + 4577996 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4577996) = 5668704 * k + 2288998 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2288998) = 2834352 * k + 1144499 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1144499) = 4251528 * k + 1716749 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1716749) = 6377292 * k + 2575124 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2575124) = 3188646 * k + 1287562 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1287562) = 1594323 * k + 643781 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (26463 + 65536 * k)) - 1 = 339738624 * k + 137184929 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 137184929) = 509607936 * k + 205777394 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 205777394) = 254803968 * k + 102888697 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 102888697) = 382205952 * k + 154333046 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 154333046) = 191102976 * k + 77166523 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 77166523) = 286654464 * k + 115749785 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 115749785) = 429981696 * k + 173624678 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 173624678) = 214990848 * k + 86812339 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 86812339) = 322486272 * k + 130218509 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 130218509) = 483729408 * k + 195327764 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 195327764) = 241864704 * k + 97663882 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 97663882) = 120932352 * k + 48831941 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 48831941) = 181398528 * k + 73247912 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 73247912) = 90699264 * k + 36623956 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 36623956) = 45349632 * k + 18311978 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18311978) = 22674816 * k + 9155989 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9155989) = 34012224 * k + 13733984 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13733984) = 17006112 * k + 6866992 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6866992) = 8503056 * k + 3433496 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3433496) = 4251528 * k + 1716748 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1716748) = 2125764 * k + 858374 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 858374) = 1062882 * k + 429187 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 429187) = 1594323 * k + 643781 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_26701 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (26701 + 65536 * k)) = 531441 * k + 216524 ∧
    shortcutStep^[22] (9 * (82 + 576 * (26701 + 65536 * k)) - 1) = 531441 * k + 216524 := by
  constructor
  · have arg_eq : 82 + 576 * (26701 + 65536 * k) = 37748736 * k + 15379858 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15379858) = 18874368 * k + 7689929 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7689929) = 28311552 * k + 11534894 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11534894) = 14155776 * k + 5767447 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5767447) = 21233664 * k + 8651171 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8651171) = 31850496 * k + 12976757 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12976757) = 47775744 * k + 19465136 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19465136) = 23887872 * k + 9732568 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9732568) = 11943936 * k + 4866284 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4866284) = 5971968 * k + 2433142 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2433142) = 2985984 * k + 1216571 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 1216571) = 4478976 * k + 1824857 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1824857) = 6718464 * k + 2737286 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2737286) = 3359232 * k + 1368643 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1368643) = 5038848 * k + 2052965 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2052965) = 7558272 * k + 3079448 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3079448) = 3779136 * k + 1539724 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1539724) = 1889568 * k + 769862 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 769862) = 944784 * k + 384931 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 384931) = 1417176 * k + 577397 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 577397) = 2125764 * k + 866096 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 866096) = 1062882 * k + 433048 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 433048) = 531441 * k + 216524 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (26701 + 65536 * k)) - 1 = 339738624 * k + 138418721 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 138418721) = 509607936 * k + 207628082 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 207628082) = 254803968 * k + 103814041 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 103814041) = 382205952 * k + 155721062 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 155721062) = 191102976 * k + 77860531 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 77860531) = 286654464 * k + 116790797 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 116790797) = 429981696 * k + 175186196 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 175186196) = 214990848 * k + 87593098 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 87593098) = 107495424 * k + 43796549 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 43796549) = 161243136 * k + 65694824 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 65694824) = 80621568 * k + 32847412 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 32847412) = 40310784 * k + 16423706 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16423706) = 20155392 * k + 8211853 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8211853) = 30233088 * k + 12317780 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12317780) = 15116544 * k + 6158890 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6158890) = 7558272 * k + 3079445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3079445) = 11337408 * k + 4619168 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4619168) = 5668704 * k + 2309584 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2309584) = 2834352 * k + 1154792 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1154792) = 1417176 * k + 577396 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 577396) = 708588 * k + 288698 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 288698) = 354294 * k + 144349 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 144349) = 531441 * k + 216524 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_26921 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (26921 + 65536 * k)) = 1594323 * k + 654923 ∧
    shortcutStep^[22] (9 * (82 + 576 * (26921 + 65536 * k)) - 1) = 1594323 * k + 654923 := by
  constructor
  · have arg_eq : 82 + 576 * (26921 + 65536 * k) = 37748736 * k + 15506578 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15506578) = 18874368 * k + 7753289 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7753289) = 28311552 * k + 11629934 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11629934) = 14155776 * k + 5814967 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5814967) = 21233664 * k + 8722451 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8722451) = 31850496 * k + 13083677 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13083677) = 47775744 * k + 19625516 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19625516) = 23887872 * k + 9812758 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9812758) = 11943936 * k + 4906379 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4906379) = 17915904 * k + 7359569 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7359569) = 26873856 * k + 11039354 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11039354) = 13436928 * k + 5519677 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5519677) = 20155392 * k + 8279516 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8279516) = 10077696 * k + 4139758 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4139758) = 5038848 * k + 2069879 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2069879) = 7558272 * k + 3104819 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3104819) = 11337408 * k + 4657229 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4657229) = 17006112 * k + 6985844 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6985844) = 8503056 * k + 3492922 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3492922) = 4251528 * k + 1746461 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1746461) = 6377292 * k + 2619692 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2619692) = 3188646 * k + 1309846 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1309846) = 1594323 * k + 654923 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (26921 + 65536 * k)) - 1 = 339738624 * k + 139559201 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 139559201) = 509607936 * k + 209338802 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 209338802) = 254803968 * k + 104669401 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 104669401) = 382205952 * k + 157004102 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 157004102) = 191102976 * k + 78502051 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 78502051) = 286654464 * k + 117753077 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 117753077) = 429981696 * k + 176629616 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 176629616) = 214990848 * k + 88314808 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 88314808) = 107495424 * k + 44157404 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44157404) = 53747712 * k + 22078702 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22078702) = 26873856 * k + 11039351 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11039351) = 40310784 * k + 16559027 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16559027) = 60466176 * k + 24838541 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 24838541) = 90699264 * k + 37257812 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 37257812) = 45349632 * k + 18628906 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18628906) = 22674816 * k + 9314453 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9314453) = 34012224 * k + 13971680 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 13971680) = 17006112 * k + 6985840 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6985840) = 8503056 * k + 3492920 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3492920) = 4251528 * k + 1746460 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1746460) = 2125764 * k + 873230 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 873230) = 1062882 * k + 436615 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 436615) = 1594323 * k + 654923 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_27113 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (27113 + 65536 * k)) = 1594323 * k + 659594 ∧
    shortcutStep^[22] (9 * (82 + 576 * (27113 + 65536 * k)) - 1) = 1594323 * k + 659594 := by
  constructor
  · have arg_eq : 82 + 576 * (27113 + 65536 * k) = 37748736 * k + 15617170 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15617170) = 18874368 * k + 7808585 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7808585) = 28311552 * k + 11712878 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11712878) = 14155776 * k + 5856439 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5856439) = 21233664 * k + 8784659 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8784659) = 31850496 * k + 13176989 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13176989) = 47775744 * k + 19765484 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 19765484) = 23887872 * k + 9882742 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 9882742) = 11943936 * k + 4941371 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4941371) = 17915904 * k + 7412057 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7412057) = 26873856 * k + 11118086 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11118086) = 13436928 * k + 5559043 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5559043) = 20155392 * k + 8338565 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8338565) = 30233088 * k + 12507848 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12507848) = 15116544 * k + 6253924 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6253924) = 7558272 * k + 3126962 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3126962) = 3779136 * k + 1563481 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1563481) = 5668704 * k + 2345222 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2345222) = 2834352 * k + 1172611 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1172611) = 4251528 * k + 1758917 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1758917) = 6377292 * k + 2638376 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2638376) = 3188646 * k + 1319188 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1319188) = 1594323 * k + 659594 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (27113 + 65536 * k)) - 1 = 339738624 * k + 140554529 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 140554529) = 509607936 * k + 210831794 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 210831794) = 254803968 * k + 105415897 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 105415897) = 382205952 * k + 158123846 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 158123846) = 191102976 * k + 79061923 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79061923) = 286654464 * k + 118592885 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 118592885) = 429981696 * k + 177889328 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 177889328) = 214990848 * k + 88944664 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 88944664) = 107495424 * k + 44472332 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44472332) = 53747712 * k + 22236166 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 22236166) = 26873856 * k + 11118083 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11118083) = 40310784 * k + 16677125 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16677125) = 60466176 * k + 25015688 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 25015688) = 30233088 * k + 12507844 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12507844) = 15116544 * k + 6253922 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6253922) = 7558272 * k + 3126961 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3126961) = 11337408 * k + 4690442 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4690442) = 5668704 * k + 2345221 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2345221) = 8503056 * k + 3517832 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3517832) = 4251528 * k + 1758916 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1758916) = 2125764 * k + 879458 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 879458) = 1062882 * k + 439729 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 439729) = 1594323 * k + 659594 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22H
