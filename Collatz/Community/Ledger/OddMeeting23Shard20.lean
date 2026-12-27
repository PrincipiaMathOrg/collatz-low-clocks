import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard20 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard20

open CollatzConjecture.QBDirectMeeting

theorem meet23_29902 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (29902 + 32768 * k)) = 4782969 * k + 4364768 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (29902 + 32768 * k)) - 1) = 4782969 * k + 4364768 := by
  constructor
  · have arg_eq : 2098 + 2304 * (29902 + 32768 * k) = 75497472 * k + 68896306 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 68896306) = 37748736 * k + 34448153 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 34448153) = 56623104 * k + 51672230 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 51672230) = 28311552 * k + 25836115 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 25836115) = 42467328 * k + 38754173 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 38754173) = 63700992 * k + 58131260 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 58131260) = 31850496 * k + 29065630 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 29065630) = 15925248 * k + 14532815 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14532815) = 23887872 * k + 21799223 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 21799223) = 35831808 * k + 32698835 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 32698835) = 53747712 * k + 49048253 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 49048253) = 80621568 * k + 73572380 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 73572380) = 40310784 * k + 36786190 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 36786190) = 20155392 * k + 18393095 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 18393095) = 30233088 * k + 27589643 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 27589643) = 45349632 * k + 41384465 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 41384465) = 68024448 * k + 62076698 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 62076698) = 34012224 * k + 31038349 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 31038349) = 51018336 * k + 46557524 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 46557524) = 25509168 * k + 23278762 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 23278762) = 12754584 * k + 11639381 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11639381) = 19131876 * k + 17459072 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 17459072) = 9565938 * k + 8729536 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8729536) = 4782969 * k + 4364768 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (29902 + 32768 * k)) - 1 = 679477248 * k + 620066753 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 620066753) = 1019215872 * k + 930100130 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 930100130) = 509607936 * k + 465050065 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 465050065) = 764411904 * k + 697575098 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 697575098) = 382205952 * k + 348787549 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 348787549) = 573308928 * k + 523181324 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 523181324) = 286654464 * k + 261590662 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 261590662) = 143327232 * k + 130795331 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 130795331) = 214990848 * k + 196192997 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 196192997) = 322486272 * k + 294289496 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 294289496) = 161243136 * k + 147144748 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 147144748) = 80621568 * k + 73572374 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 73572374) = 40310784 * k + 36786187 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 36786187) = 60466176 * k + 55179281 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 55179281) = 90699264 * k + 82768922 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 82768922) = 45349632 * k + 41384461 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 41384461) = 68024448 * k + 62076692 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 62076692) = 34012224 * k + 31038346 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 31038346) = 17006112 * k + 15519173 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15519173) = 25509168 * k + 23278760 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 23278760) = 12754584 * k + 11639380 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11639380) = 6377292 * k + 5819690 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5819690) = 3188646 * k + 2909845 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2909845) = 4782969 * k + 4364768 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_30369 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (30369 + 32768 * k)) = 4782969 * k + 4432934 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (30369 + 32768 * k)) - 1) = 4782969 * k + 4432934 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30369 + 32768 * k) = 75497472 * k + 69972274 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 69972274) = 37748736 * k + 34986137 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 34986137) = 56623104 * k + 52479206 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 52479206) = 28311552 * k + 26239603 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26239603) = 42467328 * k + 39359405 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 39359405) = 63700992 * k + 59039108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 59039108) = 31850496 * k + 29519554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 29519554) = 15925248 * k + 14759777 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14759777) = 23887872 * k + 22139666 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22139666) = 11943936 * k + 11069833 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11069833) = 17915904 * k + 16604750 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 16604750) = 8957952 * k + 8302375 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 8302375) = 13436928 * k + 12453563 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 12453563) = 20155392 * k + 18680345 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 18680345) = 30233088 * k + 28020518 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28020518) = 15116544 * k + 14010259 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14010259) = 22674816 * k + 21015389 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 21015389) = 34012224 * k + 31523084 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 31523084) = 17006112 * k + 15761542 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15761542) = 8503056 * k + 7880771 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7880771) = 12754584 * k + 11821157 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11821157) = 19131876 * k + 17731736 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 17731736) = 9565938 * k + 8865868 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8865868) = 4782969 * k + 4432934 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (30369 + 32768 * k)) - 1 = 679477248 * k + 629750465 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 629750465) = 1019215872 * k + 944625698 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 944625698) = 509607936 * k + 472312849 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 472312849) = 764411904 * k + 708469274 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 708469274) = 382205952 * k + 354234637 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 354234637) = 573308928 * k + 531351956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 531351956) = 286654464 * k + 265675978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 265675978) = 143327232 * k + 132837989 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 132837989) = 214990848 * k + 199256984 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 199256984) = 107495424 * k + 99628492 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 99628492) = 53747712 * k + 49814246 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 49814246) = 26873856 * k + 24907123 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 24907123) = 40310784 * k + 37360685 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 37360685) = 60466176 * k + 56041028 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 56041028) = 30233088 * k + 28020514 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28020514) = 15116544 * k + 14010257 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14010257) = 22674816 * k + 21015386 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 21015386) = 11337408 * k + 10507693 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10507693) = 17006112 * k + 15761540 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15761540) = 8503056 * k + 7880770 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7880770) = 4251528 * k + 3940385 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3940385) = 6377292 * k + 5910578 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5910578) = 3188646 * k + 2955289 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2955289) = 4782969 * k + 4432934 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_30390 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (30390 + 32768 * k)) = 14348907 * k + 13307996 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (30390 + 32768 * k)) - 1) = 14348907 * k + 13307996 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30390 + 32768 * k) = 75497472 * k + 70020658 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 70020658) = 37748736 * k + 35010329 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 35010329) = 56623104 * k + 52515494 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 52515494) = 28311552 * k + 26257747 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26257747) = 42467328 * k + 39386621 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 39386621) = 63700992 * k + 59079932 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 59079932) = 31850496 * k + 29539966 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 29539966) = 15925248 * k + 14769983 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14769983) = 23887872 * k + 22154975 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22154975) = 35831808 * k + 33232463 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 33232463) = 53747712 * k + 49848695 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 49848695) = 80621568 * k + 74773043 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 74773043) = 120932352 * k + 112159565 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 112159565) = 181398528 * k + 168239348 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 168239348) = 90699264 * k + 84119674 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 84119674) = 45349632 * k + 42059837 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 42059837) = 68024448 * k + 63089756 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 63089756) = 34012224 * k + 31544878 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 31544878) = 17006112 * k + 15772439 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15772439) = 25509168 * k + 23658659 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 23658659) = 38263752 * k + 35487989 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 35487989) = 57395628 * k + 53231984 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 53231984) = 28697814 * k + 26615992 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 26615992) = 14348907 * k + 13307996 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (30390 + 32768 * k)) - 1 = 679477248 * k + 630185921 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 630185921) = 1019215872 * k + 945278882 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 945278882) = 509607936 * k + 472639441 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 472639441) = 764411904 * k + 708959162 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 708959162) = 382205952 * k + 354479581 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 354479581) = 573308928 * k + 531719372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 531719372) = 286654464 * k + 265859686 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 265859686) = 143327232 * k + 132929843 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 132929843) = 214990848 * k + 199394765 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 199394765) = 322486272 * k + 299092148 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 299092148) = 161243136 * k + 149546074 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 149546074) = 80621568 * k + 74773037 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 74773037) = 120932352 * k + 112159556 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 112159556) = 60466176 * k + 56079778 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 56079778) = 30233088 * k + 28039889 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28039889) = 45349632 * k + 42059834 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 42059834) = 22674816 * k + 21029917 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 21029917) = 34012224 * k + 31544876 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 31544876) = 17006112 * k + 15772438 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 15772438) = 8503056 * k + 7886219 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7886219) = 12754584 * k + 11829329 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11829329) = 19131876 * k + 17743994 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 17743994) = 9565938 * k + 8871997 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8871997) = 14348907 * k + 13307996 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_30497 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (30497 + 32768 * k)) = 4782969 * k + 4451618 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (30497 + 32768 * k)) - 1) = 4782969 * k + 4451618 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30497 + 32768 * k) = 75497472 * k + 70267186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 70267186) = 37748736 * k + 35133593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 35133593) = 56623104 * k + 52700390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 52700390) = 28311552 * k + 26350195 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26350195) = 42467328 * k + 39525293 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 39525293) = 63700992 * k + 59287940 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 59287940) = 31850496 * k + 29643970 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 29643970) = 15925248 * k + 14821985 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14821985) = 23887872 * k + 22232978 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22232978) = 11943936 * k + 11116489 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11116489) = 17915904 * k + 16674734 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 16674734) = 8957952 * k + 8337367 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 8337367) = 13436928 * k + 12506051 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 12506051) = 20155392 * k + 18759077 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 18759077) = 30233088 * k + 28138616 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28138616) = 15116544 * k + 14069308 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14069308) = 7558272 * k + 7034654 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7034654) = 3779136 * k + 3517327 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3517327) = 5668704 * k + 5275991 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5275991) = 8503056 * k + 7913987 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7913987) = 12754584 * k + 11870981 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 11870981) = 19131876 * k + 17806472 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 17806472) = 9565938 * k + 8903236 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 8903236) = 4782969 * k + 4451618 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (30497 + 32768 * k)) - 1 = 679477248 * k + 632404673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 632404673) = 1019215872 * k + 948607010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 948607010) = 509607936 * k + 474303505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 474303505) = 764411904 * k + 711455258 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 711455258) = 382205952 * k + 355727629 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 355727629) = 573308928 * k + 533591444 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 533591444) = 286654464 * k + 266795722 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 266795722) = 143327232 * k + 133397861 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 133397861) = 214990848 * k + 200096792 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 200096792) = 107495424 * k + 100048396 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 100048396) = 53747712 * k + 50024198 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 50024198) = 26873856 * k + 25012099 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 25012099) = 40310784 * k + 37518149 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 37518149) = 60466176 * k + 56277224 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 56277224) = 30233088 * k + 28138612 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28138612) = 15116544 * k + 14069306 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14069306) = 7558272 * k + 7034653 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7034653) = 11337408 * k + 10551980 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10551980) = 5668704 * k + 5275990 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5275990) = 2834352 * k + 2637995 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2637995) = 4251528 * k + 3956993 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3956993) = 6377292 * k + 5935490 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5935490) = 3188646 * k + 2967745 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2967745) = 4782969 * k + 4451618 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_30673 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (30673 + 32768 * k)) = 1594323 * k + 1492436 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (30673 + 32768 * k)) - 1) = 1594323 * k + 1492436 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30673 + 32768 * k) = 75497472 * k + 70672690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 70672690) = 37748736 * k + 35336345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 35336345) = 56623104 * k + 53004518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 53004518) = 28311552 * k + 26502259 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26502259) = 42467328 * k + 39753389 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 39753389) = 63700992 * k + 59630084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 59630084) = 31850496 * k + 29815042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 29815042) = 15925248 * k + 14907521 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 14907521) = 23887872 * k + 22361282 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22361282) = 11943936 * k + 11180641 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11180641) = 17915904 * k + 16770962 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 16770962) = 8957952 * k + 8385481 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 8385481) = 13436928 * k + 12578222 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 12578222) = 6718464 * k + 6289111 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 6289111) = 10077696 * k + 9433667 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 9433667) = 15116544 * k + 14150501 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14150501) = 22674816 * k + 21225752 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 21225752) = 11337408 * k + 10612876 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10612876) = 5668704 * k + 5306438 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5306438) = 2834352 * k + 2653219 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2653219) = 4251528 * k + 3979829 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3979829) = 6377292 * k + 5969744 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5969744) = 3188646 * k + 2984872 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2984872) = 1594323 * k + 1492436 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (30673 + 32768 * k)) - 1 = 679477248 * k + 636054209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 636054209) = 1019215872 * k + 954081314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 954081314) = 509607936 * k + 477040657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 477040657) = 764411904 * k + 715560986 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 715560986) = 382205952 * k + 357780493 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 357780493) = 573308928 * k + 536670740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 536670740) = 286654464 * k + 268335370 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 268335370) = 143327232 * k + 134167685 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 134167685) = 214990848 * k + 201251528 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 201251528) = 107495424 * k + 100625764 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 100625764) = 53747712 * k + 50312882 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 50312882) = 26873856 * k + 25156441 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 25156441) = 40310784 * k + 37734662 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 37734662) = 20155392 * k + 18867331 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 18867331) = 30233088 * k + 28300997 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 28300997) = 45349632 * k + 42451496 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 42451496) = 22674816 * k + 21225748 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 21225748) = 11337408 * k + 10612874 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 10612874) = 5668704 * k + 5306437 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5306437) = 8503056 * k + 7959656 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 7959656) = 4251528 * k + 3979828 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3979828) = 2125764 * k + 1989914 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1989914) = 1062882 * k + 994957 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 994957) = 1594323 * k + 1492436 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_30937 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (30937 + 32768 * k)) = 531441 * k + 501761 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (30937 + 32768 * k)) - 1) = 531441 * k + 501761 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30937 + 32768 * k) = 75497472 * k + 71280946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 71280946) = 37748736 * k + 35640473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 35640473) = 56623104 * k + 53460710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 53460710) = 28311552 * k + 26730355 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26730355) = 42467328 * k + 40095533 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 40095533) = 63700992 * k + 60143300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 60143300) = 31850496 * k + 30071650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 30071650) = 15925248 * k + 15035825 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15035825) = 23887872 * k + 22553738 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22553738) = 11943936 * k + 11276869 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11276869) = 17915904 * k + 16915304 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 16915304) = 8957952 * k + 8457652 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 8457652) = 4478976 * k + 4228826 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 4228826) = 2239488 * k + 2114413 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 2114413) = 3359232 * k + 3171620 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 3171620) = 1679616 * k + 1585810 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1585810) = 839808 * k + 792905 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 792905) = 1259712 * k + 1189358 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1189358) = 629856 * k + 594679 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 594679) = 944784 * k + 892019 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 892019) = 1417176 * k + 1338029 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1338029) = 2125764 * k + 2007044 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 2007044) = 1062882 * k + 1003522 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 1003522) = 531441 * k + 501761 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (30937 + 32768 * k)) - 1 = 679477248 * k + 641528513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 641528513) = 1019215872 * k + 962292770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 962292770) = 509607936 * k + 481146385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 481146385) = 764411904 * k + 721719578 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 721719578) = 382205952 * k + 360859789 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 360859789) = 573308928 * k + 541289684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 541289684) = 286654464 * k + 270644842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 270644842) = 143327232 * k + 135322421 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 135322421) = 214990848 * k + 202983632 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 202983632) = 107495424 * k + 101491816 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 101491816) = 53747712 * k + 50745908 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 50745908) = 26873856 * k + 25372954 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 25372954) = 13436928 * k + 12686477 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 12686477) = 20155392 * k + 19029716 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 19029716) = 10077696 * k + 9514858 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 9514858) = 5038848 * k + 4757429 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4757429) = 7558272 * k + 7136144 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7136144) = 3779136 * k + 3568072 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3568072) = 1889568 * k + 1784036 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1784036) = 944784 * k + 892018 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 892018) = 472392 * k + 446009 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 446009) = 708588 * k + 669014 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 669014) = 354294 * k + 334507 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 334507) = 531441 * k + 501761 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_31025 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (31025 + 32768 * k)) = 1594323 * k + 1509563 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (31025 + 32768 * k)) - 1) = 1594323 * k + 1509563 := by
  constructor
  · have arg_eq : 2098 + 2304 * (31025 + 32768 * k) = 75497472 * k + 71483698 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 71483698) = 37748736 * k + 35741849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 35741849) = 56623104 * k + 53612774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 53612774) = 28311552 * k + 26806387 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 26806387) = 42467328 * k + 40209581 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 40209581) = 63700992 * k + 60314372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 60314372) = 31850496 * k + 30157186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 30157186) = 15925248 * k + 15078593 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15078593) = 23887872 * k + 22617890 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 22617890) = 11943936 * k + 11308945 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11308945) = 17915904 * k + 16963418 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 16963418) = 8957952 * k + 8481709 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 8481709) = 13436928 * k + 12722564 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 12722564) = 6718464 * k + 6361282 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 6361282) = 3359232 * k + 3180641 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 3180641) = 5038848 * k + 4770962 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4770962) = 2519424 * k + 2385481 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2385481) = 3779136 * k + 3578222 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3578222) = 1889568 * k + 1789111 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1789111) = 2834352 * k + 2683667 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2683667) = 4251528 * k + 4025501 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 4025501) = 6377292 * k + 6038252 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 6038252) = 3188646 * k + 3019126 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 3019126) = 1594323 * k + 1509563 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (31025 + 32768 * k)) - 1 = 679477248 * k + 643353281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 643353281) = 1019215872 * k + 965029922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 965029922) = 509607936 * k + 482514961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 482514961) = 764411904 * k + 723772442 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 723772442) = 382205952 * k + 361886221 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 361886221) = 573308928 * k + 542829332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 542829332) = 286654464 * k + 271414666 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 271414666) = 143327232 * k + 135707333 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 135707333) = 214990848 * k + 203561000 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 203561000) = 107495424 * k + 101780500 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 101780500) = 53747712 * k + 50890250 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 50890250) = 26873856 * k + 25445125 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 25445125) = 40310784 * k + 38167688 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 38167688) = 20155392 * k + 19083844 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 19083844) = 10077696 * k + 9541922 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 9541922) = 5038848 * k + 4770961 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4770961) = 7558272 * k + 7156442 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7156442) = 3779136 * k + 3578221 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3578221) = 5668704 * k + 5367332 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5367332) = 2834352 * k + 2683666 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2683666) = 1417176 * k + 1341833 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1341833) = 2125764 * k + 2012750 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 2012750) = 1062882 * k + 1006375 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 1006375) = 1594323 * k + 1509563 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_32510 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (32510 + 32768 * k)) = 1594323 * k + 1581815 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (32510 + 32768 * k)) - 1) = 1594323 * k + 1581815 := by
  constructor
  · have arg_eq : 2098 + 2304 * (32510 + 32768 * k) = 75497472 * k + 74905138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 74905138) = 37748736 * k + 37452569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 37452569) = 56623104 * k + 56178854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 56178854) = 28311552 * k + 28089427 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 28089427) = 42467328 * k + 42134141 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 42134141) = 63700992 * k + 63201212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 63201212) = 31850496 * k + 31600606 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 31600606) = 15925248 * k + 15800303 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15800303) = 23887872 * k + 23700455 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 23700455) = 35831808 * k + 35550683 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 35550683) = 53747712 * k + 53326025 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 53326025) = 80621568 * k + 79989038 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 79989038) = 40310784 * k + 39994519 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 39994519) = 60466176 * k + 59991779 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 59991779) = 90699264 * k + 89987669 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 89987669) = 136048896 * k + 134981504 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 134981504) = 68024448 * k + 67490752 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 67490752) = 34012224 * k + 33745376 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 33745376) = 17006112 * k + 16872688 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 16872688) = 8503056 * k + 8436344 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 8436344) = 4251528 * k + 4218172 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 4218172) = 2125764 * k + 2109086 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 2109086) = 1062882 * k + 1054543 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 1054543) = 1594323 * k + 1581815 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (32510 + 32768 * k)) - 1 = 679477248 * k + 674146241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 674146241) = 1019215872 * k + 1011219362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 1011219362) = 509607936 * k + 505609681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 505609681) = 764411904 * k + 758414522 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 758414522) = 382205952 * k + 379207261 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 379207261) = 573308928 * k + 568810892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 568810892) = 286654464 * k + 284405446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 284405446) = 143327232 * k + 142202723 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 142202723) = 214990848 * k + 213304085 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 213304085) = 322486272 * k + 319956128 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 319956128) = 161243136 * k + 159978064 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 159978064) = 80621568 * k + 79989032 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 79989032) = 40310784 * k + 39994516 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 39994516) = 20155392 * k + 19997258 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 19997258) = 10077696 * k + 9998629 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 9998629) = 15116544 * k + 14997944 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 14997944) = 7558272 * k + 7498972 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7498972) = 3779136 * k + 3749486 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3749486) = 1889568 * k + 1874743 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1874743) = 2834352 * k + 2812115 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2812115) = 4251528 * k + 4218173 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 4218173) = 6377292 * k + 6327260 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 6327260) = 3188646 * k + 3163630 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 3163630) = 1594323 * k + 1581815 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_32533 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (32533 + 32768 * k)) = 531441 * k + 527645 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (32533 + 32768 * k)) - 1) = 531441 * k + 527645 := by
  constructor
  · have arg_eq : 2098 + 2304 * (32533 + 32768 * k) = 75497472 * k + 74958130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 74958130) = 37748736 * k + 37479065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 37479065) = 56623104 * k + 56218598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 56218598) = 28311552 * k + 28109299 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 28109299) = 42467328 * k + 42163949 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 42163949) = 63700992 * k + 63245924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 63245924) = 31850496 * k + 31622962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 31622962) = 15925248 * k + 15811481 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15811481) = 23887872 * k + 23717222 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 23717222) = 11943936 * k + 11858611 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11858611) = 17915904 * k + 17787917 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 17787917) = 26873856 * k + 26681876 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 26681876) = 13436928 * k + 13340938 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 13340938) = 6718464 * k + 6670469 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 6670469) = 10077696 * k + 10005704 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 10005704) = 5038848 * k + 5002852 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 5002852) = 2519424 * k + 2501426 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2501426) = 1259712 * k + 1250713 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1250713) = 1889568 * k + 1876070 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1876070) = 944784 * k + 938035 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 938035) = 1417176 * k + 1407053 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1407053) = 2125764 * k + 2110580 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 2110580) = 1062882 * k + 1055290 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 1055290) = 531441 * k + 527645 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (32533 + 32768 * k)) - 1 = 679477248 * k + 674623169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 674623169) = 1019215872 * k + 1011934754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 1011934754) = 509607936 * k + 505967377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 505967377) = 764411904 * k + 758951066 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 758951066) = 382205952 * k + 379475533 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 379475533) = 573308928 * k + 569213300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 569213300) = 286654464 * k + 284606650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 284606650) = 143327232 * k + 142303325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 142303325) = 214990848 * k + 213454988 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 213454988) = 107495424 * k + 106727494 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 106727494) = 53747712 * k + 53363747 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 53363747) = 80621568 * k + 80045621 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 80045621) = 120932352 * k + 120068432 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 120068432) = 60466176 * k + 60034216 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 60034216) = 30233088 * k + 30017108 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 30017108) = 15116544 * k + 15008554 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 15008554) = 7558272 * k + 7504277 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7504277) = 11337408 * k + 11256416 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 11256416) = 5668704 * k + 5628208 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5628208) = 2834352 * k + 2814104 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2814104) = 1417176 * k + 1407052 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1407052) = 708588 * k + 703526 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 703526) = 354294 * k + 351763 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 351763) = 531441 * k + 527645 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_32717 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (32717 + 32768 * k)) = 14348907 * k + 14326976 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (32717 + 32768 * k)) - 1) = 14348907 * k + 14326976 := by
  constructor
  · have arg_eq : 2098 + 2304 * (32717 + 32768 * k) = 75497472 * k + 75382066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 75382066) = 37748736 * k + 37691033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 37691033) = 56623104 * k + 56536550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 56536550) = 28311552 * k + 28268275 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 28268275) = 42467328 * k + 42402413 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 42402413) = 63700992 * k + 63603620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 63603620) = 31850496 * k + 31801810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 31801810) = 15925248 * k + 15900905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15900905) = 23887872 * k + 23851358 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 23851358) = 11943936 * k + 11925679 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 11925679) = 17915904 * k + 17888519 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 17888519) = 26873856 * k + 26832779 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 26832779) = 40310784 * k + 40249169 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 40249169) = 60466176 * k + 60373754 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 60373754) = 30233088 * k + 30186877 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 30186877) = 45349632 * k + 45280316 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 45280316) = 22674816 * k + 22640158 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 22640158) = 11337408 * k + 11320079 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 11320079) = 17006112 * k + 16980119 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 16980119) = 25509168 * k + 25470179 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 25470179) = 38263752 * k + 38205269 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 38205269) = 57395628 * k + 57307904 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 57307904) = 28697814 * k + 28653952 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 28653952) = 14348907 * k + 14326976 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (32717 + 32768 * k)) - 1 = 679477248 * k + 678438593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 678438593) = 1019215872 * k + 1017657890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 1017657890) = 509607936 * k + 508828945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 508828945) = 764411904 * k + 763243418 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 763243418) = 382205952 * k + 381621709 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 381621709) = 573308928 * k + 572432564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 572432564) = 286654464 * k + 286216282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 286216282) = 143327232 * k + 143108141 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 143108141) = 214990848 * k + 214662212 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 214662212) = 107495424 * k + 107331106 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 107331106) = 53747712 * k + 53665553 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 53665553) = 80621568 * k + 80498330 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 80498330) = 40310784 * k + 40249165 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 40249165) = 60466176 * k + 60373748 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 60373748) = 30233088 * k + 30186874 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 30186874) = 15116544 * k + 15093437 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 15093437) = 22674816 * k + 22640156 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 22640156) = 11337408 * k + 11320078 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 11320078) = 5668704 * k + 5660039 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5660039) = 8503056 * k + 8490059 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 8490059) = 12754584 * k + 12735089 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 12735089) = 19131876 * k + 19102634 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 19102634) = 9565938 * k + 9551317 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 9551317) = 14348907 * k + 14326976 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_32730 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (32730 + 32768 * k)) = 531441 * k + 530840 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (32730 + 32768 * k)) - 1) = 531441 * k + 530840 := by
  constructor
  · have arg_eq : 2098 + 2304 * (32730 + 32768 * k) = 75497472 * k + 75412018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 75412018) = 37748736 * k + 37706009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 37706009) = 56623104 * k + 56559014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 56559014) = 28311552 * k + 28279507 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 28279507) = 42467328 * k + 42419261 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 42419261) = 63700992 * k + 63628892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 63628892) = 31850496 * k + 31814446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 31814446) = 15925248 * k + 15907223 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 15907223) = 23887872 * k + 23860835 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 23860835) = 35831808 * k + 35791253 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 35791253) = 53747712 * k + 53686880 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 53686880) = 26873856 * k + 26843440 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 26843440) = 13436928 * k + 13421720 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 13421720) = 6718464 * k + 6710860 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 6710860) = 3359232 * k + 3355430 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 3355430) = 1679616 * k + 1677715 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1677715) = 2519424 * k + 2516573 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2516573) = 3779136 * k + 3774860 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3774860) = 1889568 * k + 1887430 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1887430) = 944784 * k + 943715 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 943715) = 1417176 * k + 1415573 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1415573) = 2125764 * k + 2123360 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 2123360) = 1062882 * k + 1061680 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 1061680) = 531441 * k + 530840 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (32730 + 32768 * k)) - 1 = 679477248 * k + 678708161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 678708161) = 1019215872 * k + 1018062242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 1018062242) = 509607936 * k + 509031121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 509031121) = 764411904 * k + 763546682 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 763546682) = 382205952 * k + 381773341 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 381773341) = 573308928 * k + 572660012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 572660012) = 286654464 * k + 286330006 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 286330006) = 143327232 * k + 143165003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 143165003) = 214990848 * k + 214747505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 214747505) = 322486272 * k + 322121258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 322121258) = 161243136 * k + 161060629 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 161060629) = 241864704 * k + 241590944 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 241590944) = 120932352 * k + 120795472 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 120795472) = 60466176 * k + 60397736 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 60397736) = 30233088 * k + 30198868 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 30198868) = 15116544 * k + 15099434 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 15099434) = 7558272 * k + 7549717 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 7549717) = 11337408 * k + 11324576 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 11324576) = 5668704 * k + 5662288 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 5662288) = 2834352 * k + 2831144 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2831144) = 1417176 * k + 1415572 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1415572) = 708588 * k + 707786 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 707786) = 354294 * k + 353893 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 353893) = 531441 * k + 530840 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard20
