import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard7 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard7

open CollatzConjecture.QBDirectMeeting

theorem meet22_5789 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5789 + 16384 * k)) = 4782969 * k + 1690247 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5789 + 16384 * k)) - 1) = 4782969 * k + 1690247 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5789 + 16384 * k) = 37748736 * k + 13339954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13339954) = 18874368 * k + 6669977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6669977) = 28311552 * k + 10004966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10004966) = 14155776 * k + 5002483 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5002483) = 21233664 * k + 7503725 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7503725) = 31850496 * k + 11255588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11255588) = 15925248 * k + 5627794 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5627794) = 7962624 * k + 2813897 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2813897) = 11943936 * k + 4220846 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4220846) = 5971968 * k + 2110423 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2110423) = 8957952 * k + 3165635 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3165635) = 13436928 * k + 4748453 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4748453) = 20155392 * k + 7122680 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7122680) = 10077696 * k + 3561340 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3561340) = 5038848 * k + 1780670 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1780670) = 2519424 * k + 890335 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 890335) = 3779136 * k + 1335503 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1335503) = 5668704 * k + 2003255 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2003255) = 8503056 * k + 3004883 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3004883) = 12754584 * k + 4507325 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 4507325) = 19131876 * k + 6760988 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 6760988) = 9565938 * k + 3380494 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3380494) = 4782969 * k + 1690247 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5789 + 16384 * k)) - 1 = 339738624 * k + 120059585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 120059585) = 509607936 * k + 180089378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 180089378) = 254803968 * k + 90044689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 90044689) = 382205952 * k + 135067034 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 135067034) = 191102976 * k + 67533517 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 67533517) = 286654464 * k + 101300276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 101300276) = 143327232 * k + 50650138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 50650138) = 71663616 * k + 25325069 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25325069) = 107495424 * k + 37987604 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 37987604) = 53747712 * k + 18993802 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 18993802) = 26873856 * k + 9496901 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9496901) = 40310784 * k + 14245352 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14245352) = 20155392 * k + 7122676 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7122676) = 10077696 * k + 3561338 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3561338) = 5038848 * k + 1780669 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1780669) = 7558272 * k + 2671004 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2671004) = 3779136 * k + 1335502 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1335502) = 1889568 * k + 667751 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 667751) = 2834352 * k + 1001627 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1001627) = 4251528 * k + 1502441 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1502441) = 6377292 * k + 2253662 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2253662) = 3188646 * k + 1126831 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1126831) = 4782969 * k + 1690247 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5913 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5913 + 16384 * k)) = 531441 * k + 191828 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5913 + 16384 * k)) - 1) = 531441 * k + 191828 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5913 + 16384 * k) = 37748736 * k + 13625650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13625650) = 18874368 * k + 6812825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6812825) = 28311552 * k + 10219238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10219238) = 14155776 * k + 5109619 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5109619) = 21233664 * k + 7664429 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7664429) = 31850496 * k + 11496644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11496644) = 15925248 * k + 5748322 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5748322) = 7962624 * k + 2874161 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2874161) = 11943936 * k + 4311242 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4311242) = 5971968 * k + 2155621 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2155621) = 8957952 * k + 3233432 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3233432) = 4478976 * k + 1616716 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1616716) = 2239488 * k + 808358 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 808358) = 1119744 * k + 404179 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 404179) = 1679616 * k + 606269 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 606269) = 2519424 * k + 909404 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 909404) = 1259712 * k + 454702 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 454702) = 629856 * k + 227351 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 227351) = 944784 * k + 341027 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 341027) = 1417176 * k + 511541 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 511541) = 2125764 * k + 767312 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 767312) = 1062882 * k + 383656 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 383656) = 531441 * k + 191828 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5913 + 16384 * k)) - 1 = 339738624 * k + 122630849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 122630849) = 509607936 * k + 183946274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 183946274) = 254803968 * k + 91973137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 91973137) = 382205952 * k + 137959706 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 137959706) = 191102976 * k + 68979853 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 68979853) = 286654464 * k + 103469780 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 103469780) = 143327232 * k + 51734890 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 51734890) = 71663616 * k + 25867445 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 25867445) = 107495424 * k + 38801168 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 38801168) = 53747712 * k + 19400584 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19400584) = 26873856 * k + 9700292 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 9700292) = 13436928 * k + 4850146 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 4850146) = 6718464 * k + 2425073 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2425073) = 10077696 * k + 3637610 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3637610) = 5038848 * k + 1818805 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 1818805) = 7558272 * k + 2728208 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2728208) = 3779136 * k + 1364104 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1364104) = 1889568 * k + 682052 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 682052) = 944784 * k + 341026 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 341026) = 472392 * k + 170513 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 170513) = 708588 * k + 255770 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 255770) = 354294 * k + 127885 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 127885) = 531441 * k + 191828 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_5971 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (5971 + 16384 * k)) = 531441 * k + 193709 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (5971 + 16384 * k)) - 1) = 531441 * k + 193709 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5971 + 16384 * k) = 37748736 * k + 13759282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 13759282) = 18874368 * k + 6879641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 6879641) = 28311552 * k + 10319462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 10319462) = 14155776 * k + 5159731 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5159731) = 21233664 * k + 7739597 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 7739597) = 31850496 * k + 11609396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 11609396) = 15925248 * k + 5804698 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 5804698) = 7962624 * k + 2902349 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 2902349) = 11943936 * k + 4353524 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4353524) = 5971968 * k + 2176762 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2176762) = 2985984 * k + 1088381 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 1088381) = 4478976 * k + 1632572 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1632572) = 2239488 * k + 816286 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 816286) = 1119744 * k + 408143 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 408143) = 1679616 * k + 612215 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 612215) = 2519424 * k + 918323 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 918323) = 3779136 * k + 1377485 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1377485) = 5668704 * k + 2066228 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2066228) = 2834352 * k + 1033114 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1033114) = 1417176 * k + 516557 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 516557) = 2125764 * k + 774836 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 774836) = 1062882 * k + 387418 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 387418) = 531441 * k + 193709 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (5971 + 16384 * k)) - 1 = 339738624 * k + 123833537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 123833537) = 509607936 * k + 185750306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 185750306) = 254803968 * k + 92875153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 92875153) = 382205952 * k + 139312730 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 139312730) = 191102976 * k + 69656365 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 69656365) = 286654464 * k + 104484548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 104484548) = 143327232 * k + 52242274 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 52242274) = 71663616 * k + 26121137 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 26121137) = 107495424 * k + 39181706 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 39181706) = 53747712 * k + 19590853 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 19590853) = 80621568 * k + 29386280 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 29386280) = 40310784 * k + 14693140 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 14693140) = 20155392 * k + 7346570 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 7346570) = 10077696 * k + 3673285 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 3673285) = 15116544 * k + 5509928 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 5509928) = 7558272 * k + 2754964 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 2754964) = 3779136 * k + 1377482 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1377482) = 1889568 * k + 688741 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 688741) = 2834352 * k + 1033112 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1033112) = 1417176 * k + 516556 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 516556) = 708588 * k + 258278 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 258278) = 354294 * k + 129139 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 129139) = 531441 * k + 193709 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6601 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (6601 + 16384 * k)) = 14348907 * k + 5781881 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (6601 + 16384 * k)) - 1) = 14348907 * k + 5781881 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6601 + 16384 * k) = 37748736 * k + 15210802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15210802) = 18874368 * k + 7605401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7605401) = 28311552 * k + 11408102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11408102) = 14155776 * k + 5704051 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5704051) = 21233664 * k + 8556077 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8556077) = 31850496 * k + 12834116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 12834116) = 15925248 * k + 6417058 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6417058) = 7962624 * k + 3208529 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3208529) = 11943936 * k + 4812794 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4812794) = 5971968 * k + 2406397 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2406397) = 8957952 * k + 3609596 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3609596) = 4478976 * k + 1804798 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1804798) = 2239488 * k + 902399 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 902399) = 3359232 * k + 1353599 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1353599) = 5038848 * k + 2030399 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2030399) = 7558272 * k + 3045599 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3045599) = 11337408 * k + 4568399 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4568399) = 17006112 * k + 6852599 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 6852599) = 25509168 * k + 10278899 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 10278899) = 38263752 * k + 15418349 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 15418349) = 57395628 * k + 23127524 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 23127524) = 28697814 * k + 11563762 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 11563762) = 14348907 * k + 5781881 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (6601 + 16384 * k)) - 1 = 339738624 * k + 136897217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 136897217) = 509607936 * k + 205345826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 205345826) = 254803968 * k + 102672913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 102672913) = 382205952 * k + 154009370 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 154009370) = 191102976 * k + 77004685 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 77004685) = 286654464 * k + 115507028 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 115507028) = 143327232 * k + 57753514 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 57753514) = 71663616 * k + 28876757 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 28876757) = 107495424 * k + 43315136 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 43315136) = 53747712 * k + 21657568 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 21657568) = 26873856 * k + 10828784 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 10828784) = 13436928 * k + 5414392 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5414392) = 6718464 * k + 2707196 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2707196) = 3359232 * k + 1353598 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1353598) = 1679616 * k + 676799 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 676799) = 2519424 * k + 1015199 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1015199) = 3779136 * k + 1522799 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1522799) = 5668704 * k + 2284199 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2284199) = 8503056 * k + 3426299 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3426299) = 12754584 * k + 5139449 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 5139449) = 19131876 * k + 7709174 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 7709174) = 9565938 * k + 3854587 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 3854587) = 14348907 * k + 5781881 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6766 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (6766 + 16384 * k)) = 1594323 * k + 658487 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (6766 + 16384 * k)) - 1) = 1594323 * k + 658487 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6766 + 16384 * k) = 37748736 * k + 15590962 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15590962) = 18874368 * k + 7795481 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7795481) = 28311552 * k + 11693222 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11693222) = 14155776 * k + 5846611 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5846611) = 21233664 * k + 8769917 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8769917) = 31850496 * k + 13154876 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13154876) = 15925248 * k + 6577438 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6577438) = 7962624 * k + 3288719 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3288719) = 11943936 * k + 4933079 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4933079) = 17915904 * k + 7399619 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7399619) = 26873856 * k + 11099429 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11099429) = 40310784 * k + 16649144 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16649144) = 20155392 * k + 8324572 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8324572) = 10077696 * k + 4162286 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4162286) = 5038848 * k + 2081143 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2081143) = 7558272 * k + 3121715 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3121715) = 11337408 * k + 4682573 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4682573) = 17006112 * k + 7023860 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7023860) = 8503056 * k + 3511930 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3511930) = 4251528 * k + 1755965 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1755965) = 6377292 * k + 2633948 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2633948) = 3188646 * k + 1316974 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1316974) = 1594323 * k + 658487 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (6766 + 16384 * k)) - 1 = 339738624 * k + 140318657 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 140318657) = 509607936 * k + 210477986 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 210477986) = 254803968 * k + 105238993 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 105238993) = 382205952 * k + 157858490 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 157858490) = 191102976 * k + 78929245 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 78929245) = 286654464 * k + 118393868 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 118393868) = 143327232 * k + 59196934 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 59196934) = 71663616 * k + 29598467 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 29598467) = 107495424 * k + 44397701 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44397701) = 161243136 * k + 66596552 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 66596552) = 80621568 * k + 33298276 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 33298276) = 40310784 * k + 16649138 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16649138) = 20155392 * k + 8324569 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8324569) = 30233088 * k + 12486854 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12486854) = 15116544 * k + 6243427 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6243427) = 22674816 * k + 9365141 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9365141) = 34012224 * k + 14047712 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14047712) = 17006112 * k + 7023856 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7023856) = 8503056 * k + 3511928 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3511928) = 4251528 * k + 1755964 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1755964) = 2125764 * k + 877982 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 877982) = 1062882 * k + 438991 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 438991) = 1594323 * k + 658487 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6814 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (6814 + 16384 * k)) = 1594323 * k + 663158 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (6814 + 16384 * k)) - 1) = 1594323 * k + 663158 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6814 + 16384 * k) = 37748736 * k + 15701554 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15701554) = 18874368 * k + 7850777 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7850777) = 28311552 * k + 11776166 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11776166) = 14155776 * k + 5888083 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5888083) = 21233664 * k + 8832125 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8832125) = 31850496 * k + 13248188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13248188) = 15925248 * k + 6624094 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6624094) = 7962624 * k + 3312047 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3312047) = 11943936 * k + 4968071 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4968071) = 17915904 * k + 7452107 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7452107) = 26873856 * k + 11178161 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11178161) = 40310784 * k + 16767242 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16767242) = 20155392 * k + 8383621 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8383621) = 30233088 * k + 12575432 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12575432) = 15116544 * k + 6287716 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6287716) = 7558272 * k + 3143858 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3143858) = 3779136 * k + 1571929 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1571929) = 5668704 * k + 2357894 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2357894) = 2834352 * k + 1178947 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1178947) = 4251528 * k + 1768421 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1768421) = 6377292 * k + 2652632 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2652632) = 3188646 * k + 1326316 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1326316) = 1594323 * k + 663158 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (6814 + 16384 * k)) - 1 = 339738624 * k + 141313985 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 141313985) = 509607936 * k + 211970978 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 211970978) = 254803968 * k + 105985489 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 105985489) = 382205952 * k + 158978234 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 158978234) = 191102976 * k + 79489117 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79489117) = 286654464 * k + 119233676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 119233676) = 143327232 * k + 59616838 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 59616838) = 71663616 * k + 29808419 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 29808419) = 107495424 * k + 44712629 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44712629) = 161243136 * k + 67068944 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 67068944) = 80621568 * k + 33534472 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 33534472) = 40310784 * k + 16767236 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16767236) = 20155392 * k + 8383618 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8383618) = 10077696 * k + 4191809 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4191809) = 15116544 * k + 6287714 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6287714) = 7558272 * k + 3143857 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3143857) = 11337408 * k + 4715786 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4715786) = 5668704 * k + 2357893 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2357893) = 8503056 * k + 3536840 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3536840) = 4251528 * k + 1768420 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1768420) = 2125764 * k + 884210 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 884210) = 1062882 * k + 442105 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 442105) = 1594323 * k + 663158 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6846 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (6846 + 16384 * k)) = 1594323 * k + 666272 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (6846 + 16384 * k)) - 1) = 1594323 * k + 666272 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6846 + 16384 * k) = 37748736 * k + 15775282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15775282) = 18874368 * k + 7887641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7887641) = 28311552 * k + 11831462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11831462) = 14155776 * k + 5915731 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5915731) = 21233664 * k + 8873597 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8873597) = 31850496 * k + 13310396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13310396) = 15925248 * k + 6655198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6655198) = 7962624 * k + 3327599 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3327599) = 11943936 * k + 4991399 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 4991399) = 17915904 * k + 7487099 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7487099) = 26873856 * k + 11230649 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11230649) = 40310784 * k + 16845974 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16845974) = 20155392 * k + 8422987 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8422987) = 30233088 * k + 12634481 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12634481) = 45349632 * k + 18951722 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 18951722) = 22674816 * k + 9475861 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9475861) = 34012224 * k + 14213792 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 14213792) = 17006112 * k + 7106896 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 7106896) = 8503056 * k + 3553448 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 3553448) = 4251528 * k + 1776724 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1776724) = 2125764 * k + 888362 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 888362) = 1062882 * k + 444181 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 444181) = 1594323 * k + 666272 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (6846 + 16384 * k)) - 1 = 339738624 * k + 141977537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 141977537) = 509607936 * k + 212966306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 212966306) = 254803968 * k + 106483153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 106483153) = 382205952 * k + 159724730 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 159724730) = 191102976 * k + 79862365 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 79862365) = 286654464 * k + 119793548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 119793548) = 143327232 * k + 59896774 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 59896774) = 71663616 * k + 29948387 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 29948387) = 107495424 * k + 44922581 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 44922581) = 161243136 * k + 67383872 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 67383872) = 80621568 * k + 33691936 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 33691936) = 40310784 * k + 16845968 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16845968) = 20155392 * k + 8422984 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8422984) = 10077696 * k + 4211492 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4211492) = 5038848 * k + 2105746 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2105746) = 2519424 * k + 1052873 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1052873) = 3779136 * k + 1579310 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1579310) = 1889568 * k + 789655 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 789655) = 2834352 * k + 1184483 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1184483) = 4251528 * k + 1776725 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1776725) = 6377292 * k + 2665088 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2665088) = 3188646 * k + 1332544 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1332544) = 1594323 * k + 666272 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_6894 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (6894 + 16384 * k)) = 1594323 * k + 670943 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (6894 + 16384 * k)) - 1) = 1594323 * k + 670943 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6894 + 16384 * k) = 37748736 * k + 15885874 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 15885874) = 18874368 * k + 7942937 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 7942937) = 28311552 * k + 11914406 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 11914406) = 14155776 * k + 5957203 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 5957203) = 21233664 * k + 8935805 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 8935805) = 31850496 * k + 13403708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13403708) = 15925248 * k + 6701854 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6701854) = 7962624 * k + 3350927 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3350927) = 11943936 * k + 5026391 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5026391) = 17915904 * k + 7539587 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 7539587) = 26873856 * k + 11309381 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11309381) = 40310784 * k + 16964072 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16964072) = 20155392 * k + 8482036 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8482036) = 10077696 * k + 4241018 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4241018) = 5038848 * k + 2120509 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2120509) = 7558272 * k + 3180764 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3180764) = 3779136 * k + 1590382 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1590382) = 1889568 * k + 795191 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 795191) = 2834352 * k + 1192787 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1192787) = 4251528 * k + 1789181 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1789181) = 6377292 * k + 2683772 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2683772) = 3188646 * k + 1341886 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1341886) = 1594323 * k + 670943 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (6894 + 16384 * k)) - 1 = 339738624 * k + 142972865 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 142972865) = 509607936 * k + 214459298 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 214459298) = 254803968 * k + 107229649 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 107229649) = 382205952 * k + 160844474 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 160844474) = 191102976 * k + 80422237 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 80422237) = 286654464 * k + 120633356 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 120633356) = 143327232 * k + 60316678 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 60316678) = 71663616 * k + 30158339 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 30158339) = 107495424 * k + 45237509 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 45237509) = 161243136 * k + 67856264 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 67856264) = 80621568 * k + 33928132 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 33928132) = 40310784 * k + 16964066 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 16964066) = 20155392 * k + 8482033 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8482033) = 30233088 * k + 12723050 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 12723050) = 15116544 * k + 6361525 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 6361525) = 22674816 * k + 9542288 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9542288) = 11337408 * k + 4771144 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4771144) = 5668704 * k + 2385572 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2385572) = 2834352 * k + 1192786 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1192786) = 1417176 * k + 596393 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 596393) = 2125764 * k + 894590 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 894590) = 1062882 * k + 447295 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 447295) = 1594323 * k + 670943 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_7105 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (7105 + 16384 * k)) = 531441 * k + 230492 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (7105 + 16384 * k)) - 1) = 531441 * k + 230492 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7105 + 16384 * k) = 37748736 * k + 16372018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 16372018) = 18874368 * k + 8186009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8186009) = 28311552 * k + 12279014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 12279014) = 14155776 * k + 6139507 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6139507) = 21233664 * k + 9209261 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9209261) = 31850496 * k + 13813892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 13813892) = 15925248 * k + 6906946 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 6906946) = 7962624 * k + 3453473 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3453473) = 11943936 * k + 5180210 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5180210) = 5971968 * k + 2590105 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2590105) = 8957952 * k + 3885158 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 3885158) = 4478976 * k + 1942579 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 1942579) = 6718464 * k + 2913869 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 2913869) = 10077696 * k + 4370804 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4370804) = 5038848 * k + 2185402 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2185402) = 2519424 * k + 1092701 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1092701) = 3779136 * k + 1639052 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1639052) = 1889568 * k + 819526 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 819526) = 944784 * k + 409763 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 409763) = 1417176 * k + 614645 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 614645) = 2125764 * k + 921968 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 921968) = 1062882 * k + 460984 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 460984) = 531441 * k + 230492 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (7105 + 16384 * k)) - 1 = 339738624 * k + 147348161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 147348161) = 509607936 * k + 221022242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 221022242) = 254803968 * k + 110511121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 110511121) = 382205952 * k + 165766682 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 165766682) = 191102976 * k + 82883341 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 82883341) = 286654464 * k + 124325012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 124325012) = 143327232 * k + 62162506 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 62162506) = 71663616 * k + 31081253 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 31081253) = 107495424 * k + 46621880 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 46621880) = 53747712 * k + 23310940 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 23310940) = 26873856 * k + 11655470 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 11655470) = 13436928 * k + 5827735 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 5827735) = 20155392 * k + 8741603 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 8741603) = 30233088 * k + 13112405 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 13112405) = 45349632 * k + 19668608 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 19668608) = 22674816 * k + 9834304 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 9834304) = 11337408 * k + 4917152 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 4917152) = 5668704 * k + 2458576 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2458576) = 2834352 * k + 1229288 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1229288) = 1417176 * k + 614644 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 614644) = 708588 * k + 307322 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 307322) = 354294 * k + 153661 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 153661) = 531441 * k + 230492 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_7537 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (7537 + 16384 * k)) = 531441 * k + 244505 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (7537 + 16384 * k)) - 1) = 531441 * k + 244505 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7537 + 16384 * k) = 37748736 * k + 17367346 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17367346) = 18874368 * k + 8683673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8683673) = 28311552 * k + 13025510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13025510) = 14155776 * k + 6512755 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6512755) = 21233664 * k + 9769133 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9769133) = 31850496 * k + 14653700 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14653700) = 15925248 * k + 7326850 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 7326850) = 7962624 * k + 3663425 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3663425) = 11943936 * k + 5495138 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5495138) = 5971968 * k + 2747569 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2747569) = 8957952 * k + 4121354 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4121354) = 4478976 * k + 2060677 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2060677) = 6718464 * k + 3091016 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3091016) = 3359232 * k + 1545508 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 1545508) = 1679616 * k + 772754 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 772754) = 839808 * k + 386377 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 386377) = 1259712 * k + 579566 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 579566) = 629856 * k + 289783 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 289783) = 944784 * k + 434675 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 434675) = 1417176 * k + 652013 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 652013) = 2125764 * k + 978020 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 978020) = 1062882 * k + 489010 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 489010) = 531441 * k + 244505 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (7537 + 16384 * k)) - 1 = 339738624 * k + 156306113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 156306113) = 509607936 * k + 234459170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 234459170) = 254803968 * k + 117229585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 117229585) = 382205952 * k + 175844378 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 175844378) = 191102976 * k + 87922189 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 87922189) = 286654464 * k + 131883284 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 131883284) = 143327232 * k + 65941642 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 65941642) = 71663616 * k + 32970821 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 32970821) = 107495424 * k + 49456232 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 49456232) = 53747712 * k + 24728116 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24728116) = 26873856 * k + 12364058 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12364058) = 13436928 * k + 6182029 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6182029) = 20155392 * k + 9273044 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9273044) = 10077696 * k + 4636522 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4636522) = 5038848 * k + 2318261 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2318261) = 7558272 * k + 3477392 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3477392) = 3779136 * k + 1738696 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1738696) = 1889568 * k + 869348 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 869348) = 944784 * k + 434674 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 434674) = 472392 * k + 217337 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 217337) = 708588 * k + 326006 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 326006) = 354294 * k + 163003 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 163003) = 531441 * k + 244505 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_7581 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (7581 + 16384 * k)) = 1594323 * k + 737795 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (7581 + 16384 * k)) - 1) = 1594323 * k + 737795 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7581 + 16384 * k) = 37748736 * k + 17468722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 17468722) = 18874368 * k + 8734361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 8734361) = 28311552 * k + 13101542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 13101542) = 14155776 * k + 6550771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 6550771) = 21233664 * k + 9826157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 9826157) = 31850496 * k + 14739236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 14739236) = 15925248 * k + 7369618 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 7369618) = 7962624 * k + 3684809 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 3684809) = 11943936 * k + 5527214 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 5527214) = 5971968 * k + 2763607 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 2763607) = 8957952 * k + 4145411 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4145411) = 13436928 * k + 6218117 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 6218117) = 20155392 * k + 9327176 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9327176) = 10077696 * k + 4663588 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4663588) = 5038848 * k + 2331794 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2331794) = 2519424 * k + 1165897 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1165897) = 3779136 * k + 1748846 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1748846) = 1889568 * k + 874423 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 874423) = 2834352 * k + 1311635 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1311635) = 4251528 * k + 1967453 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 1967453) = 6377292 * k + 2951180 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 2951180) = 3188646 * k + 1475590 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1475590) = 1594323 * k + 737795 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (7581 + 16384 * k)) - 1 = 339738624 * k + 157218497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 157218497) = 509607936 * k + 235827746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 235827746) = 254803968 * k + 117913873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 117913873) = 382205952 * k + 176870810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 176870810) = 191102976 * k + 88435405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 88435405) = 286654464 * k + 132653108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 132653108) = 143327232 * k + 66326554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 66326554) = 71663616 * k + 33163277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 33163277) = 107495424 * k + 49744916 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 49744916) = 53747712 * k + 24872458 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 24872458) = 26873856 * k + 12436229 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 12436229) = 40310784 * k + 18654344 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 18654344) = 20155392 * k + 9327172 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 9327172) = 10077696 * k + 4663586 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 4663586) = 5038848 * k + 2331793 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2331793) = 7558272 * k + 3497690 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3497690) = 3779136 * k + 1748845 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1748845) = 5668704 * k + 2623268 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2623268) = 2834352 * k + 1311634 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1311634) = 1417176 * k + 655817 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 655817) = 2125764 * k + 983726 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 983726) = 1062882 * k + 491863 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 491863) = 1594323 * k + 737795 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_8286 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (8286 + 16384 * k)) = 4782969 * k + 2419193 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (8286 + 16384 * k)) - 1) = 4782969 * k + 2419193 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8286 + 16384 * k) = 37748736 * k + 19093042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19093042) = 18874368 * k + 9546521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9546521) = 28311552 * k + 14319782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14319782) = 14155776 * k + 7159891 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7159891) = 21233664 * k + 10739837 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10739837) = 31850496 * k + 16109756 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16109756) = 15925248 * k + 8054878 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 8054878) = 7962624 * k + 4027439 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4027439) = 11943936 * k + 6041159 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6041159) = 17915904 * k + 9061739 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9061739) = 26873856 * k + 13592609 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13592609) = 40310784 * k + 20388914 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20388914) = 20155392 * k + 10194457 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10194457) = 30233088 * k + 15291686 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15291686) = 15116544 * k + 7645843 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7645843) = 22674816 * k + 11468765 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11468765) = 34012224 * k + 17203148 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 17203148) = 17006112 * k + 8601574 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8601574) = 8503056 * k + 4300787 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4300787) = 12754584 * k + 6451181 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6451181) = 19131876 * k + 9676772 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9676772) = 9565938 * k + 4838386 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4838386) = 4782969 * k + 2419193 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (8286 + 16384 * k)) - 1 = 339738624 * k + 171837377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 171837377) = 509607936 * k + 257756066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 257756066) = 254803968 * k + 128878033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 128878033) = 382205952 * k + 193317050 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 193317050) = 191102976 * k + 96658525 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 96658525) = 286654464 * k + 144987788 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 144987788) = 143327232 * k + 72493894 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 72493894) = 71663616 * k + 36246947 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 36246947) = 107495424 * k + 54370421 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 54370421) = 161243136 * k + 81555632 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 81555632) = 80621568 * k + 40777816 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 40777816) = 40310784 * k + 20388908 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20388908) = 20155392 * k + 10194454 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10194454) = 10077696 * k + 5097227 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5097227) = 15116544 * k + 7645841 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7645841) = 22674816 * k + 11468762 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 11468762) = 11337408 * k + 5734381 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5734381) = 17006112 * k + 8601572 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 8601572) = 8503056 * k + 4300786 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4300786) = 4251528 * k + 2150393 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2150393) = 6377292 * k + 3225590 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3225590) = 3188646 * k + 1612795 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1612795) = 4782969 * k + 2419193 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_8350 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (8350 + 16384 * k)) = 4782969 * k + 2437877 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (8350 + 16384 * k)) - 1) = 4782969 * k + 2437877 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8350 + 16384 * k) = 37748736 * k + 19240498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 19240498) = 18874368 * k + 9620249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 9620249) = 28311552 * k + 14430374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 14430374) = 14155776 * k + 7215187 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7215187) = 21233664 * k + 10822781 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 10822781) = 31850496 * k + 16234172 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 16234172) = 15925248 * k + 8117086 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 8117086) = 7962624 * k + 4058543 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4058543) = 11943936 * k + 6087815 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6087815) = 17915904 * k + 9131723 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9131723) = 26873856 * k + 13697585 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 13697585) = 40310784 * k + 20546378 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20546378) = 20155392 * k + 10273189 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10273189) = 30233088 * k + 15409784 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 15409784) = 15116544 * k + 7704892 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7704892) = 7558272 * k + 3852446 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3852446) = 3779136 * k + 1926223 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 1926223) = 5668704 * k + 2889335 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2889335) = 8503056 * k + 4334003 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 4334003) = 12754584 * k + 6501005 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 6501005) = 19131876 * k + 9751508 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 9751508) = 9565938 * k + 4875754 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 4875754) = 4782969 * k + 2437877 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (8350 + 16384 * k)) - 1 = 339738624 * k + 173164481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 173164481) = 509607936 * k + 259746722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 259746722) = 254803968 * k + 129873361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 129873361) = 382205952 * k + 194810042 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 194810042) = 191102976 * k + 97405021 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 97405021) = 286654464 * k + 146107532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 146107532) = 143327232 * k + 73053766 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 73053766) = 71663616 * k + 36526883 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 36526883) = 107495424 * k + 54790325 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 54790325) = 161243136 * k + 82185488 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 82185488) = 80621568 * k + 41092744 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 41092744) = 40310784 * k + 20546372 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 20546372) = 20155392 * k + 10273186 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 10273186) = 10077696 * k + 5136593 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5136593) = 15116544 * k + 7704890 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 7704890) = 7558272 * k + 3852445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 3852445) = 11337408 * k + 5778668 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 5778668) = 5668704 * k + 2889334 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 2889334) = 2834352 * k + 1444667 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1444667) = 4251528 * k + 2167001 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2167001) = 6377292 * k + 3250502 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3250502) = 3188646 * k + 1625251 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1625251) = 4782969 * k + 2437877 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_8761 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (8761 + 16384 * k)) = 177147 * k + 94736 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (8761 + 16384 * k)) - 1) = 177147 * k + 94736 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8761 + 16384 * k) = 37748736 * k + 20187442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20187442) = 18874368 * k + 10093721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10093721) = 28311552 * k + 15140582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15140582) = 14155776 * k + 7570291 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7570291) = 21233664 * k + 11355437 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11355437) = 31850496 * k + 17033156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17033156) = 15925248 * k + 8516578 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 8516578) = 7962624 * k + 4258289 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4258289) = 11943936 * k + 6387434 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6387434) = 5971968 * k + 3193717 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3193717) = 8957952 * k + 4790576 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 4790576) = 4478976 * k + 2395288 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2395288) = 2239488 * k + 1197644 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1197644) = 1119744 * k + 598822 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 598822) = 559872 * k + 299411 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (559872 * k + 299411) = 839808 * k + 449117 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 449117) = 1259712 * k + 673676 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 673676) = 629856 * k + 336838 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 336838) = 314928 * k + 168419 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 168419) = 472392 * k + 252629 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 252629) = 708588 * k + 378944 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 378944) = 354294 * k + 189472 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 189472) = 177147 * k + 94736 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (8761 + 16384 * k)) - 1 = 339738624 * k + 181686977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 181686977) = 509607936 * k + 272530466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 272530466) = 254803968 * k + 136265233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 136265233) = 382205952 * k + 204397850 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 204397850) = 191102976 * k + 102198925 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 102198925) = 286654464 * k + 153298388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 153298388) = 143327232 * k + 76649194 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 76649194) = 71663616 * k + 38324597 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 38324597) = 107495424 * k + 57486896 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 57486896) = 53747712 * k + 28743448 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 28743448) = 26873856 * k + 14371724 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14371724) = 13436928 * k + 7185862 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 7185862) = 6718464 * k + 3592931 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3592931) = 10077696 * k + 5389397 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5389397) = 15116544 * k + 8084096 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 8084096) = 7558272 * k + 4042048 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4042048) = 3779136 * k + 2021024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2021024) = 1889568 * k + 1010512 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1010512) = 944784 * k + 505256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 505256) = 472392 * k + 252628 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 252628) = 236196 * k + 126314 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 126314) = 118098 * k + 63157 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 63157) = 177147 * k + 94736 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_9022 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (9022 + 16384 * k)) = 531441 * k + 292673 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (9022 + 16384 * k)) - 1) = 531441 * k + 292673 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9022 + 16384 * k) = 37748736 * k + 20788786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 20788786) = 18874368 * k + 10394393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10394393) = 28311552 * k + 15591590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15591590) = 14155776 * k + 7795795 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7795795) = 21233664 * k + 11693693 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11693693) = 31850496 * k + 17540540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17540540) = 15925248 * k + 8770270 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 8770270) = 7962624 * k + 4385135 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4385135) = 11943936 * k + 6577703 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6577703) = 17915904 * k + 9866555 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 9866555) = 26873856 * k + 14799833 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 14799833) = 40310784 * k + 22199750 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22199750) = 20155392 * k + 11099875 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11099875) = 30233088 * k + 16649813 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 16649813) = 45349632 * k + 24974720 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 24974720) = 22674816 * k + 12487360 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 12487360) = 11337408 * k + 6243680 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6243680) = 5668704 * k + 3121840 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3121840) = 2834352 * k + 1560920 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1560920) = 1417176 * k + 780460 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 780460) = 708588 * k + 390230 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 390230) = 354294 * k + 195115 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 195115) = 531441 * k + 292673 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (9022 + 16384 * k)) - 1 = 339738624 * k + 187099073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 187099073) = 509607936 * k + 280648610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 280648610) = 254803968 * k + 140324305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 140324305) = 382205952 * k + 210486458 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 210486458) = 191102976 * k + 105243229 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 105243229) = 286654464 * k + 157864844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 157864844) = 143327232 * k + 78932422 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 78932422) = 71663616 * k + 39466211 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 39466211) = 107495424 * k + 59199317 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 59199317) = 161243136 * k + 88798976 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 88798976) = 80621568 * k + 44399488 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 44399488) = 40310784 * k + 22199744 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22199744) = 20155392 * k + 11099872 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11099872) = 10077696 * k + 5549936 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5549936) = 5038848 * k + 2774968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2774968) = 2519424 * k + 1387484 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1387484) = 1259712 * k + 693742 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 693742) = 629856 * k + 346871 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 346871) = 944784 * k + 520307 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 520307) = 1417176 * k + 780461 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 780461) = 2125764 * k + 1170692 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1170692) = 1062882 * k + 585346 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 585346) = 531441 * k + 292673 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard7
