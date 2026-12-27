import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard8 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard8

open CollatzConjecture.QBDirectMeeting

theorem meet22_9203 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (9203 + 16384 * k)) = 177147 * k + 99515 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (9203 + 16384 * k)) - 1) = 177147 * k + 99515 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9203 + 16384 * k) = 37748736 * k + 21205810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21205810) = 18874368 * k + 10602905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10602905) = 28311552 * k + 15904358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 15904358) = 14155776 * k + 7952179 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 7952179) = 21233664 * k + 11928269 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 11928269) = 31850496 * k + 17892404 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 17892404) = 15925248 * k + 8946202 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 8946202) = 7962624 * k + 4473101 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4473101) = 11943936 * k + 6709652 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6709652) = 5971968 * k + 3354826 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3354826) = 2985984 * k + 1677413 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 1677413) = 4478976 * k + 2516120 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2516120) = 2239488 * k + 1258060 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1258060) = 1119744 * k + 629030 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 629030) = 559872 * k + 314515 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (559872 * k + 314515) = 839808 * k + 471773 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 471773) = 1259712 * k + 707660 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 707660) = 629856 * k + 353830 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 353830) = 314928 * k + 176915 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (314928 * k + 176915) = 472392 * k + 265373 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 265373) = 708588 * k + 398060 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 398060) = 354294 * k + 199030 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 199030) = 177147 * k + 99515 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (9203 + 16384 * k)) - 1 = 339738624 * k + 190852289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 190852289) = 509607936 * k + 286278434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 286278434) = 254803968 * k + 143139217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 143139217) = 382205952 * k + 214708826 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 214708826) = 191102976 * k + 107354413 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 107354413) = 286654464 * k + 161031620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 161031620) = 143327232 * k + 80515810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 80515810) = 71663616 * k + 40257905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 40257905) = 107495424 * k + 60386858 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 60386858) = 53747712 * k + 30193429 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 30193429) = 80621568 * k + 45290144 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 45290144) = 40310784 * k + 22645072 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 22645072) = 20155392 * k + 11322536 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 11322536) = 10077696 * k + 5661268 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5661268) = 5038848 * k + 2830634 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2830634) = 2519424 * k + 1415317 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1415317) = 3779136 * k + 2122976 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2122976) = 1889568 * k + 1061488 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1061488) = 944784 * k + 530744 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 530744) = 472392 * k + 265372 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 265372) = 236196 * k + 132686 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (236196 * k + 132686) = 118098 * k + 66343 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (118098 * k + 66343) = 177147 * k + 99515 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_9305 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (9305 + 16384 * k)) = 531441 * k + 301853 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (9305 + 16384 * k)) - 1) = 531441 * k + 301853 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9305 + 16384 * k) = 37748736 * k + 21440818 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 21440818) = 18874368 * k + 10720409 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 10720409) = 28311552 * k + 16080614 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 16080614) = 14155776 * k + 8040307 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8040307) = 21233664 * k + 12060461 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12060461) = 31850496 * k + 18090692 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 18090692) = 15925248 * k + 9045346 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 9045346) = 7962624 * k + 4522673 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4522673) = 11943936 * k + 6784010 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 6784010) = 5971968 * k + 3392005 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3392005) = 8957952 * k + 5088008 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5088008) = 4478976 * k + 2544004 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2544004) = 2239488 * k + 1272002 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1272002) = 1119744 * k + 636001 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1119744 * k + 636001) = 1679616 * k + 954002 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 954002) = 839808 * k + 477001 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (839808 * k + 477001) = 1259712 * k + 715502 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 715502) = 629856 * k + 357751 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (629856 * k + 357751) = 944784 * k + 536627 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 536627) = 1417176 * k + 804941 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 804941) = 2125764 * k + 1207412 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1207412) = 1062882 * k + 603706 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 603706) = 531441 * k + 301853 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (9305 + 16384 * k)) - 1 = 339738624 * k + 192967361 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 192967361) = 509607936 * k + 289451042 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 289451042) = 254803968 * k + 144725521 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 144725521) = 382205952 * k + 217088282 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 217088282) = 191102976 * k + 108544141 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 108544141) = 286654464 * k + 162816212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 162816212) = 143327232 * k + 81408106 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 81408106) = 71663616 * k + 40704053 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 40704053) = 107495424 * k + 61056080 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 61056080) = 53747712 * k + 30528040 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 30528040) = 26873856 * k + 15264020 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 15264020) = 13436928 * k + 7632010 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 7632010) = 6718464 * k + 3816005 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 3816005) = 10077696 * k + 5724008 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 5724008) = 5038848 * k + 2862004 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 2862004) = 2519424 * k + 1431002 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1431002) = 1259712 * k + 715501 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 715501) = 1889568 * k + 1073252 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1073252) = 944784 * k + 536626 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 536626) = 472392 * k + 268313 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (472392 * k + 268313) = 708588 * k + 402470 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 402470) = 354294 * k + 201235 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 201235) = 531441 * k + 301853 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_9910 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (9910 + 16384 * k)) = 4782969 * k + 2893286 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (9910 + 16384 * k)) - 1) = 4782969 * k + 2893286 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9910 + 16384 * k) = 37748736 * k + 22834738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 22834738) = 18874368 * k + 11417369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11417369) = 28311552 * k + 17126054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17126054) = 14155776 * k + 8563027 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8563027) = 21233664 * k + 12844541 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 12844541) = 31850496 * k + 19266812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19266812) = 15925248 * k + 9633406 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 9633406) = 7962624 * k + 4816703 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4816703) = 11943936 * k + 7225055 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7225055) = 17915904 * k + 10837583 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 10837583) = 26873856 * k + 16256375 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16256375) = 40310784 * k + 24384563 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24384563) = 60466176 * k + 36576845 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 36576845) = 90699264 * k + 54865268 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 54865268) = 45349632 * k + 27432634 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27432634) = 22674816 * k + 13716317 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13716317) = 34012224 * k + 20574476 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 20574476) = 17006112 * k + 10287238 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10287238) = 8503056 * k + 5143619 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5143619) = 12754584 * k + 7715429 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 7715429) = 19131876 * k + 11573144 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 11573144) = 9565938 * k + 5786572 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 5786572) = 4782969 * k + 2893286 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (9910 + 16384 * k)) - 1 = 339738624 * k + 205512641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 205512641) = 509607936 * k + 308268962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 308268962) = 254803968 * k + 154134481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 154134481) = 382205952 * k + 231201722 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 231201722) = 191102976 * k + 115600861 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 115600861) = 286654464 * k + 173401292 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 173401292) = 143327232 * k + 86700646 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 86700646) = 71663616 * k + 43350323 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 43350323) = 107495424 * k + 65025485 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 65025485) = 161243136 * k + 97538228 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 97538228) = 80621568 * k + 48769114 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 48769114) = 40310784 * k + 24384557 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24384557) = 60466176 * k + 36576836 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 36576836) = 30233088 * k + 18288418 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18288418) = 15116544 * k + 9144209 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9144209) = 22674816 * k + 13716314 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13716314) = 11337408 * k + 6858157 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6858157) = 17006112 * k + 10287236 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10287236) = 8503056 * k + 5143618 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5143618) = 4251528 * k + 2571809 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2571809) = 6377292 * k + 3857714 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3857714) = 3188646 * k + 1928857 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1928857) = 4782969 * k + 2893286 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10062 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (10062 + 16384 * k)) = 1594323 * k + 979220 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (10062 + 16384 * k)) - 1) = 1594323 * k + 979220 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10062 + 16384 * k) = 37748736 * k + 23184946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23184946) = 18874368 * k + 11592473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11592473) = 28311552 * k + 17388710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17388710) = 14155776 * k + 8694355 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8694355) = 21233664 * k + 13041533 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13041533) = 31850496 * k + 19562300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19562300) = 15925248 * k + 9781150 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 9781150) = 7962624 * k + 4890575 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4890575) = 11943936 * k + 7335863 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7335863) = 17915904 * k + 11003795 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 11003795) = 26873856 * k + 16505693 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16505693) = 40310784 * k + 24758540 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24758540) = 20155392 * k + 12379270 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12379270) = 10077696 * k + 6189635 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6189635) = 15116544 * k + 9284453 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9284453) = 22674816 * k + 13926680 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13926680) = 11337408 * k + 6963340 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6963340) = 5668704 * k + 3481670 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3481670) = 2834352 * k + 1740835 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1740835) = 4251528 * k + 2611253 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2611253) = 6377292 * k + 3916880 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 3916880) = 3188646 * k + 1958440 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 1958440) = 1594323 * k + 979220 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (10062 + 16384 * k)) - 1 = 339738624 * k + 208664513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 208664513) = 509607936 * k + 312996770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 312996770) = 254803968 * k + 156498385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 156498385) = 382205952 * k + 234747578 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 234747578) = 191102976 * k + 117373789 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 117373789) = 286654464 * k + 176060684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 176060684) = 143327232 * k + 88030342 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 88030342) = 71663616 * k + 44015171 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 44015171) = 107495424 * k + 66022757 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 66022757) = 161243136 * k + 99034136 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 99034136) = 80621568 * k + 49517068 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 49517068) = 40310784 * k + 24758534 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 24758534) = 20155392 * k + 12379267 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12379267) = 30233088 * k + 18568901 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 18568901) = 45349632 * k + 27853352 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 27853352) = 22674816 * k + 13926676 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 13926676) = 11337408 * k + 6963338 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 6963338) = 5668704 * k + 3481669 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3481669) = 8503056 * k + 5222504 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5222504) = 4251528 * k + 2611252 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2611252) = 2125764 * k + 1305626 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1305626) = 1062882 * k + 652813 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 652813) = 1594323 * k + 979220 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10281 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (10281 + 16384 * k)) = 1594323 * k + 1000532 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (10281 + 16384 * k)) - 1) = 1594323 * k + 1000532 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10281 + 16384 * k) = 37748736 * k + 23689522 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 23689522) = 18874368 * k + 11844761 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 11844761) = 28311552 * k + 17767142 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 17767142) = 14155776 * k + 8883571 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 8883571) = 21233664 * k + 13325357 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13325357) = 31850496 * k + 19988036 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 19988036) = 15925248 * k + 9994018 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 9994018) = 7962624 * k + 4997009 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 4997009) = 11943936 * k + 7495514 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7495514) = 5971968 * k + 3747757 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3747757) = 8957952 * k + 5621636 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5621636) = 4478976 * k + 2810818 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2810818) = 2239488 * k + 1405409 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1405409) = 3359232 * k + 2108114 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2108114) = 1679616 * k + 1054057 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1054057) = 2519424 * k + 1581086 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1581086) = 1259712 * k + 790543 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 790543) = 1889568 * k + 1185815 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1185815) = 2834352 * k + 1778723 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1778723) = 4251528 * k + 2668085 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2668085) = 6377292 * k + 4002128 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4002128) = 3188646 * k + 2001064 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2001064) = 1594323 * k + 1000532 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (10281 + 16384 * k)) - 1 = 339738624 * k + 213205697 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 213205697) = 509607936 * k + 319808546 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 319808546) = 254803968 * k + 159904273 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 159904273) = 382205952 * k + 239856410 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 239856410) = 191102976 * k + 119928205 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 119928205) = 286654464 * k + 179892308 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 179892308) = 143327232 * k + 89946154 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 89946154) = 71663616 * k + 44973077 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 44973077) = 107495424 * k + 67459616 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 67459616) = 53747712 * k + 33729808 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 33729808) = 26873856 * k + 16864904 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 16864904) = 13436928 * k + 8432452 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8432452) = 6718464 * k + 4216226 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4216226) = 3359232 * k + 2108113 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2108113) = 5038848 * k + 3162170 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3162170) = 2519424 * k + 1581085 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1581085) = 3779136 * k + 2371628 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2371628) = 1889568 * k + 1185814 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1185814) = 944784 * k + 592907 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 592907) = 1417176 * k + 889361 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 889361) = 2125764 * k + 1334042 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1334042) = 1062882 * k + 667021 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 667021) = 1594323 * k + 1000532 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10545 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (10545 + 16384 * k)) = 531441 * k + 342074 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (10545 + 16384 * k)) - 1) = 531441 * k + 342074 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10545 + 16384 * k) = 37748736 * k + 24297778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24297778) = 18874368 * k + 12148889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12148889) = 28311552 * k + 18223334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18223334) = 14155776 * k + 9111667 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9111667) = 21233664 * k + 13667501 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13667501) = 31850496 * k + 20501252 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20501252) = 15925248 * k + 10250626 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 10250626) = 7962624 * k + 5125313 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5125313) = 11943936 * k + 7687970 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7687970) = 5971968 * k + 3843985 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3843985) = 8957952 * k + 5765978 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5765978) = 4478976 * k + 2882989 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 2882989) = 6718464 * k + 4324484 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4324484) = 3359232 * k + 2162242 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2162242) = 1679616 * k + 1081121 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1081121) = 2519424 * k + 1621682 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1621682) = 1259712 * k + 810841 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 810841) = 1889568 * k + 1216262 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1216262) = 944784 * k + 608131 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 608131) = 1417176 * k + 912197 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 912197) = 2125764 * k + 1368296 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1368296) = 1062882 * k + 684148 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 684148) = 531441 * k + 342074 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (10545 + 16384 * k)) - 1 = 339738624 * k + 218680001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 218680001) = 509607936 * k + 328020002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 328020002) = 254803968 * k + 164010001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 164010001) = 382205952 * k + 246015002 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 246015002) = 191102976 * k + 123007501 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 123007501) = 286654464 * k + 184511252 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 184511252) = 143327232 * k + 92255626 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 92255626) = 71663616 * k + 46127813 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 46127813) = 107495424 * k + 69191720 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 69191720) = 53747712 * k + 34595860 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 34595860) = 26873856 * k + 17297930 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17297930) = 13436928 * k + 8648965 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8648965) = 20155392 * k + 12973448 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 12973448) = 10077696 * k + 6486724 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6486724) = 5038848 * k + 3243362 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3243362) = 2519424 * k + 1621681 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1621681) = 3779136 * k + 2432522 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2432522) = 1889568 * k + 1216261 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1216261) = 2834352 * k + 1824392 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1824392) = 1417176 * k + 912196 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 912196) = 708588 * k + 456098 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 456098) = 354294 * k + 228049 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 228049) = 531441 * k + 342074 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10589 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (10589 + 16384 * k)) = 14348907 * k + 9274520 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (10589 + 16384 * k)) - 1) = 14348907 * k + 9274520 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10589 + 16384 * k) = 37748736 * k + 24399154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24399154) = 18874368 * k + 12199577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12199577) = 28311552 * k + 18299366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18299366) = 14155776 * k + 9149683 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9149683) = 21233664 * k + 13724525 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13724525) = 31850496 * k + 20586788 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20586788) = 15925248 * k + 10293394 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 10293394) = 7962624 * k + 5146697 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5146697) = 11943936 * k + 7720046 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7720046) = 5971968 * k + 3860023 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3860023) = 8957952 * k + 5790035 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5790035) = 13436928 * k + 8685053 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8685053) = 20155392 * k + 13027580 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13027580) = 10077696 * k + 6513790 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6513790) = 5038848 * k + 3256895 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3256895) = 7558272 * k + 4885343 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4885343) = 11337408 * k + 7328015 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7328015) = 17006112 * k + 10992023 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 10992023) = 25509168 * k + 16488035 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 16488035) = 38263752 * k + 24732053 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 24732053) = 57395628 * k + 37098080 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 37098080) = 28697814 * k + 18549040 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 18549040) = 14348907 * k + 9274520 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (10589 + 16384 * k)) - 1 = 339738624 * k + 219592385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 219592385) = 509607936 * k + 329388578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 329388578) = 254803968 * k + 164694289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 164694289) = 382205952 * k + 247041434 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 247041434) = 191102976 * k + 123520717 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 123520717) = 286654464 * k + 185281076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 185281076) = 143327232 * k + 92640538 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 92640538) = 71663616 * k + 46320269 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 46320269) = 107495424 * k + 69480404 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 69480404) = 53747712 * k + 34740202 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 34740202) = 26873856 * k + 17370101 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17370101) = 40310784 * k + 26055152 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26055152) = 20155392 * k + 13027576 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13027576) = 10077696 * k + 6513788 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6513788) = 5038848 * k + 3256894 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3256894) = 2519424 * k + 1628447 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1628447) = 3779136 * k + 2442671 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2442671) = 5668704 * k + 3664007 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3664007) = 8503056 * k + 5496011 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5496011) = 12754584 * k + 8244017 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8244017) = 19131876 * k + 12366026 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 12366026) = 9565938 * k + 6183013 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6183013) = 14348907 * k + 9274520 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_10701 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (10701 + 16384 * k)) = 1594323 * k + 1041401 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (10701 + 16384 * k)) - 1) = 1594323 * k + 1041401 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10701 + 16384 * k) = 37748736 * k + 24657202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 24657202) = 18874368 * k + 12328601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12328601) = 28311552 * k + 18492902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 18492902) = 14155776 * k + 9246451 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9246451) = 21233664 * k + 13869677 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 13869677) = 31850496 * k + 20804516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 20804516) = 15925248 * k + 10402258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 10402258) = 7962624 * k + 5201129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5201129) = 11943936 * k + 7801694 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 7801694) = 5971968 * k + 3900847 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 3900847) = 8957952 * k + 5851271 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 5851271) = 13436928 * k + 8776907 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 8776907) = 20155392 * k + 13165361 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13165361) = 30233088 * k + 19748042 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19748042) = 15116544 * k + 9874021 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9874021) = 22674816 * k + 14811032 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 14811032) = 11337408 * k + 7405516 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7405516) = 5668704 * k + 3702758 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3702758) = 2834352 * k + 1851379 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1851379) = 4251528 * k + 2777069 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2777069) = 6377292 * k + 4165604 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4165604) = 3188646 * k + 2082802 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2082802) = 1594323 * k + 1041401 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (10701 + 16384 * k)) - 1 = 339738624 * k + 221914817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 221914817) = 509607936 * k + 332872226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 332872226) = 254803968 * k + 166436113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 166436113) = 382205952 * k + 249654170 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 249654170) = 191102976 * k + 124827085 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 124827085) = 286654464 * k + 187240628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 187240628) = 143327232 * k + 93620314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 93620314) = 71663616 * k + 46810157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 46810157) = 107495424 * k + 70215236 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 70215236) = 53747712 * k + 35107618 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 35107618) = 26873856 * k + 17553809 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 17553809) = 40310784 * k + 26330714 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 26330714) = 20155392 * k + 13165357 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13165357) = 30233088 * k + 19748036 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 19748036) = 15116544 * k + 9874018 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 9874018) = 7558272 * k + 4937009 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 4937009) = 11337408 * k + 7405514 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7405514) = 5668704 * k + 3702757 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3702757) = 8503056 * k + 5554136 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5554136) = 4251528 * k + 2777068 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2777068) = 2125764 * k + 1388534 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1388534) = 1062882 * k + 694267 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 694267) = 1594323 * k + 1041401 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11285 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11285 + 16384 * k)) = 531441 * k + 366077 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11285 + 16384 * k)) - 1) = 531441 * k + 366077 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11285 + 16384 * k) = 37748736 * k + 26002738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26002738) = 18874368 * k + 13001369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13001369) = 28311552 * k + 19502054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19502054) = 14155776 * k + 9751027 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9751027) = 21233664 * k + 14626541 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14626541) = 31850496 * k + 21939812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21939812) = 15925248 * k + 10969906 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 10969906) = 7962624 * k + 5484953 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5484953) = 11943936 * k + 8227430 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8227430) = 5971968 * k + 4113715 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4113715) = 8957952 * k + 6170573 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6170573) = 13436928 * k + 9255860 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9255860) = 6718464 * k + 4627930 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4627930) = 3359232 * k + 2313965 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2313965) = 5038848 * k + 3470948 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3470948) = 2519424 * k + 1735474 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1735474) = 1259712 * k + 867737 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 867737) = 1889568 * k + 1301606 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1301606) = 944784 * k + 650803 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 650803) = 1417176 * k + 976205 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 976205) = 2125764 * k + 1464308 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1464308) = 1062882 * k + 732154 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 732154) = 531441 * k + 366077 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11285 + 16384 * k)) - 1 = 339738624 * k + 234024641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 234024641) = 509607936 * k + 351036962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 351036962) = 254803968 * k + 175518481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 175518481) = 382205952 * k + 263277722 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 263277722) = 191102976 * k + 131638861 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 131638861) = 286654464 * k + 197458292 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 197458292) = 143327232 * k + 98729146 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 98729146) = 71663616 * k + 49364573 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 49364573) = 107495424 * k + 74046860 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 74046860) = 53747712 * k + 37023430 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 37023430) = 26873856 * k + 18511715 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 18511715) = 40310784 * k + 27767573 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27767573) = 60466176 * k + 41651360 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 41651360) = 30233088 * k + 20825680 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20825680) = 15116544 * k + 10412840 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10412840) = 7558272 * k + 5206420 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5206420) = 3779136 * k + 2603210 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2603210) = 1889568 * k + 1301605 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1301605) = 2834352 * k + 1952408 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1952408) = 1417176 * k + 976204 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 976204) = 708588 * k + 488102 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 488102) = 354294 * k + 244051 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 244051) = 531441 * k + 366077 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11334 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11334 + 16384 * k)) = 4782969 * k + 3308993 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11334 + 16384 * k)) - 1) = 4782969 * k + 3308993 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11334 + 16384 * k) = 37748736 * k + 26115634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26115634) = 18874368 * k + 13057817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13057817) = 28311552 * k + 19586726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19586726) = 14155776 * k + 9793363 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9793363) = 21233664 * k + 14690045 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14690045) = 31850496 * k + 22035068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22035068) = 15925248 * k + 11017534 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11017534) = 7962624 * k + 5508767 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5508767) = 11943936 * k + 8263151 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8263151) = 17915904 * k + 12394727 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12394727) = 26873856 * k + 18592091 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 18592091) = 40310784 * k + 27888137 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27888137) = 60466176 * k + 41832206 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 41832206) = 30233088 * k + 20916103 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20916103) = 45349632 * k + 31374155 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 31374155) = 68024448 * k + 47061233 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 47061233) = 102036672 * k + 70591850 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (102036672 * k + 70591850) = 51018336 * k + 35295925 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 35295925) = 76527504 * k + 52943888 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (76527504 * k + 52943888) = 38263752 * k + 26471944 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 26471944) = 19131876 * k + 13235972 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13235972) = 9565938 * k + 6617986 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6617986) = 4782969 * k + 3308993 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11334 + 16384 * k)) - 1 = 339738624 * k + 235040705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 235040705) = 509607936 * k + 352561058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 352561058) = 254803968 * k + 176280529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 176280529) = 382205952 * k + 264420794 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 264420794) = 191102976 * k + 132210397 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 132210397) = 286654464 * k + 198315596 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 198315596) = 143327232 * k + 99157798 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 99157798) = 71663616 * k + 49578899 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 49578899) = 107495424 * k + 74368349 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 74368349) = 161243136 * k + 111552524 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 111552524) = 80621568 * k + 55776262 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 55776262) = 40310784 * k + 27888131 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27888131) = 60466176 * k + 41832197 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 41832197) = 90699264 * k + 62748296 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 62748296) = 45349632 * k + 31374148 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 31374148) = 22674816 * k + 15687074 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 15687074) = 11337408 * k + 7843537 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7843537) = 17006112 * k + 11765306 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11765306) = 8503056 * k + 5882653 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5882653) = 12754584 * k + 8823980 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8823980) = 6377292 * k + 4411990 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4411990) = 3188646 * k + 2205995 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2205995) = 4782969 * k + 3308993 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11386 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11386 + 16384 * k)) = 531441 * k + 369353 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11386 + 16384 * k)) - 1) = 531441 * k + 369353 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11386 + 16384 * k) = 37748736 * k + 26235442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26235442) = 18874368 * k + 13117721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13117721) = 28311552 * k + 19676582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19676582) = 14155776 * k + 9838291 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9838291) = 21233664 * k + 14757437 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14757437) = 31850496 * k + 22136156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22136156) = 15925248 * k + 11068078 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11068078) = 7962624 * k + 5534039 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5534039) = 11943936 * k + 8301059 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8301059) = 17915904 * k + 12451589 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12451589) = 26873856 * k + 18677384 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 18677384) = 13436928 * k + 9338692 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9338692) = 6718464 * k + 4669346 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4669346) = 3359232 * k + 2334673 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2334673) = 5038848 * k + 3502010 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3502010) = 2519424 * k + 1751005 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1751005) = 3779136 * k + 2626508 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2626508) = 1889568 * k + 1313254 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1313254) = 944784 * k + 656627 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (944784 * k + 656627) = 1417176 * k + 984941 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 984941) = 2125764 * k + 1477412 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1477412) = 1062882 * k + 738706 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 738706) = 531441 * k + 369353 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11386 + 16384 * k)) - 1 = 339738624 * k + 236118977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 236118977) = 509607936 * k + 354178466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 354178466) = 254803968 * k + 177089233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 177089233) = 382205952 * k + 265633850 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 265633850) = 191102976 * k + 132816925 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 132816925) = 286654464 * k + 199225388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 199225388) = 143327232 * k + 99612694 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 99612694) = 71663616 * k + 49806347 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 49806347) = 107495424 * k + 74709521 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 74709521) = 161243136 * k + 112064282 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 112064282) = 80621568 * k + 56032141 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 56032141) = 120932352 * k + 84048212 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 84048212) = 60466176 * k + 42024106 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 42024106) = 30233088 * k + 21012053 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21012053) = 45349632 * k + 31518080 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 31518080) = 22674816 * k + 15759040 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 15759040) = 11337408 * k + 7879520 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7879520) = 5668704 * k + 3939760 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3939760) = 2834352 * k + 1969880 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1969880) = 1417176 * k + 984940 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 984940) = 708588 * k + 492470 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (708588 * k + 492470) = 354294 * k + 246235 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (354294 * k + 246235) = 531441 * k + 369353 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11510 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11510 + 16384 * k)) = 14348907 * k + 10081118 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11510 + 16384 * k)) - 1) = 14348907 * k + 10081118 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11510 + 16384 * k) = 37748736 * k + 26521138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26521138) = 18874368 * k + 13260569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13260569) = 28311552 * k + 19890854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19890854) = 14155776 * k + 9945427 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9945427) = 21233664 * k + 14918141 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14918141) = 31850496 * k + 22377212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22377212) = 15925248 * k + 11188606 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11188606) = 7962624 * k + 5594303 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5594303) = 11943936 * k + 8391455 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8391455) = 17915904 * k + 12587183 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12587183) = 26873856 * k + 18880775 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 18880775) = 40310784 * k + 28321163 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28321163) = 60466176 * k + 42481745 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 42481745) = 90699264 * k + 63722618 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 63722618) = 45349632 * k + 31861309 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 31861309) = 68024448 * k + 47791964 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 47791964) = 34012224 * k + 23895982 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 23895982) = 17006112 * k + 11947991 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11947991) = 25509168 * k + 17921987 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 17921987) = 38263752 * k + 26882981 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 26882981) = 57395628 * k + 40324472 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 40324472) = 28697814 * k + 20162236 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 20162236) = 14348907 * k + 10081118 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11510 + 16384 * k)) - 1 = 339738624 * k + 238690241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 238690241) = 509607936 * k + 358035362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 358035362) = 254803968 * k + 179017681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 179017681) = 382205952 * k + 268526522 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 268526522) = 191102976 * k + 134263261 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 134263261) = 286654464 * k + 201394892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 201394892) = 143327232 * k + 100697446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 100697446) = 71663616 * k + 50348723 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 50348723) = 107495424 * k + 75523085 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 75523085) = 161243136 * k + 113284628 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 113284628) = 80621568 * k + 56642314 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 56642314) = 40310784 * k + 28321157 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28321157) = 60466176 * k + 42481736 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 42481736) = 30233088 * k + 21240868 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21240868) = 15116544 * k + 10620434 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10620434) = 7558272 * k + 5310217 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5310217) = 11337408 * k + 7965326 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7965326) = 5668704 * k + 3982663 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3982663) = 8503056 * k + 5973995 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5973995) = 12754584 * k + 8960993 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 8960993) = 19131876 * k + 13441490 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13441490) = 9565938 * k + 6720745 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6720745) = 14348907 * k + 10081118 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11598 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11598 + 16384 * k)) = 4782969 * k + 3386063 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11598 + 16384 * k)) - 1) = 4782969 * k + 3386063 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11598 + 16384 * k) = 37748736 * k + 26723890 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26723890) = 18874368 * k + 13361945 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13361945) = 28311552 * k + 20042918 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20042918) = 14155776 * k + 10021459 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10021459) = 21233664 * k + 15032189 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15032189) = 31850496 * k + 22548284 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22548284) = 15925248 * k + 11274142 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11274142) = 7962624 * k + 5637071 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5637071) = 11943936 * k + 8455607 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8455607) = 17915904 * k + 12683411 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12683411) = 26873856 * k + 19025117 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19025117) = 40310784 * k + 28537676 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28537676) = 20155392 * k + 14268838 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14268838) = 10077696 * k + 7134419 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7134419) = 15116544 * k + 10701629 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10701629) = 22674816 * k + 16052444 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16052444) = 11337408 * k + 8026222 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8026222) = 5668704 * k + 4013111 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4013111) = 8503056 * k + 6019667 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6019667) = 12754584 * k + 9029501 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9029501) = 19131876 * k + 13544252 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13544252) = 9565938 * k + 6772126 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6772126) = 4782969 * k + 3386063 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11598 + 16384 * k)) - 1 = 339738624 * k + 240515009 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 240515009) = 509607936 * k + 360772514 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 360772514) = 254803968 * k + 180386257 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 180386257) = 382205952 * k + 270579386 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 270579386) = 191102976 * k + 135289693 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 135289693) = 286654464 * k + 202934540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 202934540) = 143327232 * k + 101467270 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 101467270) = 71663616 * k + 50733635 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 50733635) = 107495424 * k + 76100453 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 76100453) = 161243136 * k + 114150680 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 114150680) = 80621568 * k + 57075340 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 57075340) = 40310784 * k + 28537670 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28537670) = 20155392 * k + 14268835 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14268835) = 30233088 * k + 21403253 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21403253) = 45349632 * k + 32104880 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 32104880) = 22674816 * k + 16052440 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16052440) = 11337408 * k + 8026220 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8026220) = 5668704 * k + 4013110 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4013110) = 2834352 * k + 2006555 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2006555) = 4251528 * k + 3009833 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3009833) = 6377292 * k + 4514750 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4514750) = 3188646 * k + 2257375 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2257375) = 4782969 * k + 3386063 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11689 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11689 + 16384 * k)) = 4782969 * k + 3412631 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11689 + 16384 * k)) - 1) = 4782969 * k + 3412631 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11689 + 16384 * k) = 37748736 * k + 26933554 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26933554) = 18874368 * k + 13466777 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13466777) = 28311552 * k + 20200166 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20200166) = 14155776 * k + 10100083 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10100083) = 21233664 * k + 15150125 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15150125) = 31850496 * k + 22725188 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22725188) = 15925248 * k + 11362594 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11362594) = 7962624 * k + 5681297 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5681297) = 11943936 * k + 8521946 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8521946) = 5971968 * k + 4260973 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4260973) = 8957952 * k + 6391460 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6391460) = 4478976 * k + 3195730 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3195730) = 2239488 * k + 1597865 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2239488 * k + 1597865) = 3359232 * k + 2396798 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2396798) = 1679616 * k + 1198399 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1679616 * k + 1198399) = 2519424 * k + 1797599 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1797599) = 3779136 * k + 2696399 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2696399) = 5668704 * k + 4044599 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4044599) = 8503056 * k + 6066899 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6066899) = 12754584 * k + 9100349 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9100349) = 19131876 * k + 13650524 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13650524) = 9565938 * k + 6825262 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6825262) = 4782969 * k + 3412631 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11689 + 16384 * k)) - 1 = 339738624 * k + 242401985 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 242401985) = 509607936 * k + 363602978 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 363602978) = 254803968 * k + 181801489 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 181801489) = 382205952 * k + 272702234 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 272702234) = 191102976 * k + 136351117 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 136351117) = 286654464 * k + 204526676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 204526676) = 143327232 * k + 102263338 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 102263338) = 71663616 * k + 51131669 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 51131669) = 107495424 * k + 76697504 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 76697504) = 53747712 * k + 38348752 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 38348752) = 26873856 * k + 19174376 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19174376) = 13436928 * k + 9587188 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9587188) = 6718464 * k + 4793594 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4793594) = 3359232 * k + 2396797 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2396797) = 5038848 * k + 3595196 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3595196) = 2519424 * k + 1797598 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1797598) = 1259712 * k + 898799 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1259712 * k + 898799) = 1889568 * k + 1348199 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1348199) = 2834352 * k + 2022299 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2022299) = 4251528 * k + 3033449 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3033449) = 6377292 * k + 4550174 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4550174) = 3188646 * k + 2275087 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2275087) = 4782969 * k + 3412631 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_11694 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (11694 + 16384 * k)) = 4782969 * k + 3414089 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (11694 + 16384 * k)) - 1) = 4782969 * k + 3414089 := by
  constructor
  · have arg_eq : 2098 + 2304 * (11694 + 16384 * k) = 37748736 * k + 26945074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26945074) = 18874368 * k + 13472537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13472537) = 28311552 * k + 20208806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20208806) = 14155776 * k + 10104403 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10104403) = 21233664 * k + 15156605 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15156605) = 31850496 * k + 22734908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22734908) = 15925248 * k + 11367454 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 11367454) = 7962624 * k + 5683727 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 5683727) = 11943936 * k + 8525591 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8525591) = 17915904 * k + 12788387 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12788387) = 26873856 * k + 19182581 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19182581) = 40310784 * k + 28773872 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28773872) = 20155392 * k + 14386936 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14386936) = 10077696 * k + 7193468 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7193468) = 5038848 * k + 3596734 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3596734) = 2519424 * k + 1798367 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1798367) = 3779136 * k + 2697551 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2697551) = 5668704 * k + 4046327 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4046327) = 8503056 * k + 6069491 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6069491) = 12754584 * k + 9104237 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9104237) = 19131876 * k + 13656356 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13656356) = 9565938 * k + 6828178 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6828178) = 4782969 * k + 3414089 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (11694 + 16384 * k)) - 1 = 339738624 * k + 242505665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 242505665) = 509607936 * k + 363758498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 363758498) = 254803968 * k + 181879249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 181879249) = 382205952 * k + 272818874 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 272818874) = 191102976 * k + 136409437 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 136409437) = 286654464 * k + 204614156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 204614156) = 143327232 * k + 102307078 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 102307078) = 71663616 * k + 51153539 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 51153539) = 107495424 * k + 76730309 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 76730309) = 161243136 * k + 115095464 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 115095464) = 80621568 * k + 57547732 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 57547732) = 40310784 * k + 28773866 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28773866) = 20155392 * k + 14386933 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14386933) = 30233088 * k + 21580400 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21580400) = 15116544 * k + 10790200 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10790200) = 7558272 * k + 5395100 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5395100) = 3779136 * k + 2697550 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2697550) = 1889568 * k + 1348775 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1348775) = 2834352 * k + 2023163 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2023163) = 4251528 * k + 3034745 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3034745) = 6377292 * k + 4552118 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4552118) = 3188646 * k + 2276059 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2276059) = 4782969 * k + 3414089 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard8
