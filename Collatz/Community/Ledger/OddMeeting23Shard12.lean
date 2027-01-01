import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard12 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard12

open CollatzConjecture.QBDirectMeeting

theorem meet23_7433 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (7433 + 32768 * k)) = 531441 * k + 120566 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (7433 + 32768 * k)) - 1) = 531441 * k + 120566 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7433 + 32768 * k) = 75497472 * k + 17127730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 17127730) = 37748736 * k + 8563865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 8563865) = 56623104 * k + 12845798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 12845798) = 28311552 * k + 6422899 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 6422899) = 42467328 * k + 9634349 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 9634349) = 63700992 * k + 14451524 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 14451524) = 31850496 * k + 7225762 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 7225762) = 15925248 * k + 3612881 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3612881) = 23887872 * k + 5419322 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 5419322) = 11943936 * k + 2709661 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 2709661) = 17915904 * k + 4064492 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4064492) = 8957952 * k + 2032246 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2032246) = 4478976 * k + 1016123 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1016123) = 6718464 * k + 1524185 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1524185) = 10077696 * k + 2286278 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 2286278) = 5038848 * k + 1143139 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1143139) = 7558272 * k + 1714709 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1714709) = 11337408 * k + 2572064 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2572064) = 5668704 * k + 1286032 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1286032) = 2834352 * k + 643016 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 643016) = 1417176 * k + 321508 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 321508) = 708588 * k + 160754 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 160754) = 354294 * k + 80377 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 80377) = 531441 * k + 120566 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (7433 + 32768 * k)) - 1 = 679477248 * k + 154149569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 154149569) = 1019215872 * k + 231224354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 231224354) = 509607936 * k + 115612177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 115612177) = 764411904 * k + 173418266 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 173418266) = 382205952 * k + 86709133 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 86709133) = 573308928 * k + 130063700 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 130063700) = 286654464 * k + 65031850 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 65031850) = 143327232 * k + 32515925 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 32515925) = 214990848 * k + 48773888 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 48773888) = 107495424 * k + 24386944 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 24386944) = 53747712 * k + 12193472 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 12193472) = 26873856 * k + 6096736 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 6096736) = 13436928 * k + 3048368 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 3048368) = 6718464 * k + 1524184 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1524184) = 3359232 * k + 762092 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 762092) = 1679616 * k + 381046 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 381046) = 839808 * k + 190523 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 190523) = 1259712 * k + 285785 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 285785) = 1889568 * k + 428678 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 428678) = 944784 * k + 214339 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 214339) = 1417176 * k + 321509 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 321509) = 2125764 * k + 482264 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 482264) = 1062882 * k + 241132 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 241132) = 531441 * k + 120566 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8201 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8201 + 32768 * k)) = 531441 * k + 133022 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8201 + 32768 * k)) - 1) = 531441 * k + 133022 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8201 + 32768 * k) = 75497472 * k + 18897202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 18897202) = 37748736 * k + 9448601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 9448601) = 56623104 * k + 14172902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 14172902) = 28311552 * k + 7086451 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7086451) = 42467328 * k + 10629677 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 10629677) = 63700992 * k + 15944516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 15944516) = 31850496 * k + 7972258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 7972258) = 15925248 * k + 3986129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 3986129) = 23887872 * k + 5979194 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 5979194) = 11943936 * k + 2989597 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 2989597) = 17915904 * k + 4484396 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4484396) = 8957952 * k + 2242198 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2242198) = 4478976 * k + 1121099 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1121099) = 6718464 * k + 1681649 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1681649) = 10077696 * k + 2522474 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 2522474) = 5038848 * k + 1261237 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1261237) = 7558272 * k + 1891856 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 1891856) = 3779136 * k + 945928 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 945928) = 1889568 * k + 472964 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 472964) = 944784 * k + 236482 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 236482) = 472392 * k + 118241 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 118241) = 708588 * k + 177362 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 177362) = 354294 * k + 88681 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 88681) = 531441 * k + 133022 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8201 + 32768 * k)) - 1 = 679477248 * k + 170074817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 170074817) = 1019215872 * k + 255112226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 255112226) = 509607936 * k + 127556113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 127556113) = 764411904 * k + 191334170 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 191334170) = 382205952 * k + 95667085 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 95667085) = 573308928 * k + 143500628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 143500628) = 286654464 * k + 71750314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 71750314) = 143327232 * k + 35875157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 35875157) = 214990848 * k + 53812736 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 53812736) = 107495424 * k + 26906368 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 26906368) = 53747712 * k + 13453184 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 13453184) = 26873856 * k + 6726592 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 6726592) = 13436928 * k + 3363296 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 3363296) = 6718464 * k + 1681648 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1681648) = 3359232 * k + 840824 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 840824) = 1679616 * k + 420412 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 420412) = 839808 * k + 210206 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 210206) = 419904 * k + 105103 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (419904 * k + 105103) = 629856 * k + 157655 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 157655) = 944784 * k + 236483 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 236483) = 1417176 * k + 354725 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 354725) = 2125764 * k + 532088 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 532088) = 1062882 * k + 266044 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 266044) = 531441 * k + 133022 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8240 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8240 + 32768 * k)) = 1594323 * k + 400961 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8240 + 32768 * k)) - 1) = 1594323 * k + 400961 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8240 + 32768 * k) = 75497472 * k + 18987058 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 18987058) = 37748736 * k + 9493529 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 9493529) = 56623104 * k + 14240294 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 14240294) = 28311552 * k + 7120147 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7120147) = 42467328 * k + 10680221 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 10680221) = 63700992 * k + 16020332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 16020332) = 31850496 * k + 8010166 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8010166) = 15925248 * k + 4005083 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4005083) = 23887872 * k + 6007625 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6007625) = 35831808 * k + 9011438 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 9011438) = 17915904 * k + 4505719 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4505719) = 26873856 * k + 6758579 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 6758579) = 40310784 * k + 10137869 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 10137869) = 60466176 * k + 15206804 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 15206804) = 30233088 * k + 7603402 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 7603402) = 15116544 * k + 3801701 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 3801701) = 22674816 * k + 5702552 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 5702552) = 11337408 * k + 2851276 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2851276) = 5668704 * k + 1425638 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1425638) = 2834352 * k + 712819 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 712819) = 4251528 * k + 1069229 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1069229) = 6377292 * k + 1603844 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1603844) = 3188646 * k + 801922 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 801922) = 1594323 * k + 400961 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8240 + 32768 * k)) - 1 = 679477248 * k + 170883521 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 170883521) = 1019215872 * k + 256325282 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 256325282) = 509607936 * k + 128162641 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 128162641) = 764411904 * k + 192243962 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 192243962) = 382205952 * k + 96121981 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 96121981) = 573308928 * k + 144182972 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 144182972) = 286654464 * k + 72091486 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 72091486) = 143327232 * k + 36045743 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 36045743) = 214990848 * k + 54068615 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 54068615) = 322486272 * k + 81102923 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 81102923) = 483729408 * k + 121654385 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 121654385) = 725594112 * k + 182481578 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (725594112 * k + 182481578) = 362797056 * k + 91240789 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 91240789) = 544195584 * k + 136861184 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (544195584 * k + 136861184) = 272097792 * k + 68430592 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 68430592) = 136048896 * k + 34215296 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 34215296) = 68024448 * k + 17107648 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 17107648) = 34012224 * k + 8553824 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 8553824) = 17006112 * k + 4276912 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 4276912) = 8503056 * k + 2138456 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2138456) = 4251528 * k + 1069228 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1069228) = 2125764 * k + 534614 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 534614) = 1062882 * k + 267307 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 267307) = 1594323 * k + 400961 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8524 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8524 + 32768 * k)) = 531441 * k + 138260 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8524 + 32768 * k)) - 1) = 531441 * k + 138260 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8524 + 32768 * k) = 75497472 * k + 19641394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 19641394) = 37748736 * k + 9820697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 9820697) = 56623104 * k + 14731046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 14731046) = 28311552 * k + 7365523 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7365523) = 42467328 * k + 11048285 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 11048285) = 63700992 * k + 16572428 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 16572428) = 31850496 * k + 8286214 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8286214) = 15925248 * k + 4143107 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4143107) = 23887872 * k + 6214661 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6214661) = 35831808 * k + 9321992 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 9321992) = 17915904 * k + 4660996 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4660996) = 8957952 * k + 2330498 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2330498) = 4478976 * k + 1165249 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1165249) = 6718464 * k + 1747874 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1747874) = 3359232 * k + 873937 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 873937) = 5038848 * k + 1310906 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1310906) = 2519424 * k + 655453 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 655453) = 3779136 * k + 983180 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 983180) = 1889568 * k + 491590 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 491590) = 944784 * k + 245795 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 245795) = 1417176 * k + 368693 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 368693) = 2125764 * k + 553040 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 553040) = 1062882 * k + 276520 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 276520) = 531441 * k + 138260 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8524 + 32768 * k)) - 1 = 679477248 * k + 176772545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 176772545) = 1019215872 * k + 265158818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 265158818) = 509607936 * k + 132579409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 132579409) = 764411904 * k + 198869114 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 198869114) = 382205952 * k + 99434557 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 99434557) = 573308928 * k + 149151836 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 149151836) = 286654464 * k + 74575918 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 74575918) = 143327232 * k + 37287959 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 37287959) = 214990848 * k + 55931939 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 55931939) = 322486272 * k + 83897909 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 83897909) = 483729408 * k + 125846864 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 125846864) = 241864704 * k + 62923432 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 62923432) = 120932352 * k + 31461716 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 31461716) = 60466176 * k + 15730858 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 15730858) = 30233088 * k + 7865429 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 7865429) = 45349632 * k + 11798144 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 11798144) = 22674816 * k + 5899072 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 5899072) = 11337408 * k + 2949536 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2949536) = 5668704 * k + 1474768 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1474768) = 2834352 * k + 737384 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 737384) = 1417176 * k + 368692 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 368692) = 708588 * k + 184346 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 184346) = 354294 * k + 92173 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 92173) = 531441 * k + 138260 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8533 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8533 + 32768 * k)) = 1594323 * k + 415217 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8533 + 32768 * k)) - 1) = 1594323 * k + 415217 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8533 + 32768 * k) = 75497472 * k + 19662130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 19662130) = 37748736 * k + 9831065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 9831065) = 56623104 * k + 14746598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 14746598) = 28311552 * k + 7373299 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7373299) = 42467328 * k + 11059949 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 11059949) = 63700992 * k + 16589924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 16589924) = 31850496 * k + 8294962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8294962) = 15925248 * k + 4147481 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4147481) = 23887872 * k + 6221222 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6221222) = 11943936 * k + 3110611 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3110611) = 17915904 * k + 4665917 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4665917) = 26873856 * k + 6998876 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 6998876) = 13436928 * k + 3499438 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 3499438) = 6718464 * k + 1749719 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1749719) = 10077696 * k + 2624579 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 2624579) = 15116544 * k + 3936869 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 3936869) = 22674816 * k + 5905304 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 5905304) = 11337408 * k + 2952652 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2952652) = 5668704 * k + 1476326 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1476326) = 2834352 * k + 738163 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 738163) = 4251528 * k + 1107245 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1107245) = 6377292 * k + 1660868 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1660868) = 3188646 * k + 830434 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 830434) = 1594323 * k + 415217 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8533 + 32768 * k)) - 1 = 679477248 * k + 176959169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 176959169) = 1019215872 * k + 265438754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 265438754) = 509607936 * k + 132719377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 132719377) = 764411904 * k + 199079066 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 199079066) = 382205952 * k + 99539533 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 99539533) = 573308928 * k + 149309300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 149309300) = 286654464 * k + 74654650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 74654650) = 143327232 * k + 37327325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 37327325) = 214990848 * k + 55990988 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 55990988) = 107495424 * k + 27995494 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 27995494) = 53747712 * k + 13997747 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 13997747) = 80621568 * k + 20996621 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 20996621) = 120932352 * k + 31494932 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 31494932) = 60466176 * k + 15747466 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 15747466) = 30233088 * k + 7873733 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 7873733) = 45349632 * k + 11810600 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 11810600) = 22674816 * k + 5905300 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 5905300) = 11337408 * k + 2952650 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 2952650) = 5668704 * k + 1476325 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1476325) = 8503056 * k + 2214488 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2214488) = 4251528 * k + 1107244 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1107244) = 2125764 * k + 553622 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 553622) = 1062882 * k + 276811 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 276811) = 1594323 * k + 415217 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8730 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8730 + 32768 * k)) = 1594323 * k + 424802 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8730 + 32768 * k)) - 1) = 1594323 * k + 424802 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8730 + 32768 * k) = 75497472 * k + 20116018 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 20116018) = 37748736 * k + 10058009 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 10058009) = 56623104 * k + 15087014 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 15087014) = 28311552 * k + 7543507 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7543507) = 42467328 * k + 11315261 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 11315261) = 63700992 * k + 16972892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 16972892) = 31850496 * k + 8486446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8486446) = 15925248 * k + 4243223 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4243223) = 23887872 * k + 6364835 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6364835) = 35831808 * k + 9547253 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 9547253) = 53747712 * k + 14320880 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 14320880) = 26873856 * k + 7160440 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 7160440) = 13436928 * k + 3580220 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 3580220) = 6718464 * k + 1790110 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1790110) = 3359232 * k + 895055 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 895055) = 5038848 * k + 1342583 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1342583) = 7558272 * k + 2013875 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2013875) = 11337408 * k + 3020813 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3020813) = 17006112 * k + 4531220 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 4531220) = 8503056 * k + 2265610 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2265610) = 4251528 * k + 1132805 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1132805) = 6377292 * k + 1699208 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1699208) = 3188646 * k + 849604 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 849604) = 1594323 * k + 424802 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8730 + 32768 * k)) - 1 = 679477248 * k + 181044161 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 181044161) = 1019215872 * k + 271566242 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 271566242) = 509607936 * k + 135783121 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 135783121) = 764411904 * k + 203674682 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 203674682) = 382205952 * k + 101837341 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 101837341) = 573308928 * k + 152756012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 152756012) = 286654464 * k + 76378006 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 76378006) = 143327232 * k + 38189003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 38189003) = 214990848 * k + 57283505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 57283505) = 322486272 * k + 85925258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 85925258) = 161243136 * k + 42962629 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 42962629) = 241864704 * k + 64443944 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 64443944) = 120932352 * k + 32221972 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 32221972) = 60466176 * k + 16110986 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 16110986) = 30233088 * k + 8055493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 8055493) = 45349632 * k + 12083240 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 12083240) = 22674816 * k + 6041620 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 6041620) = 11337408 * k + 3020810 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3020810) = 5668704 * k + 1510405 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1510405) = 8503056 * k + 2265608 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2265608) = 4251528 * k + 1132804 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1132804) = 2125764 * k + 566402 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 566402) = 1062882 * k + 283201 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 283201) = 1594323 * k + 424802 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_8817 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (8817 + 32768 * k)) = 531441 * k + 143012 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (8817 + 32768 * k)) - 1) = 531441 * k + 143012 := by
  constructor
  · have arg_eq : 2098 + 2304 * (8817 + 32768 * k) = 75497472 * k + 20316466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 20316466) = 37748736 * k + 10158233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 10158233) = 56623104 * k + 15237350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 15237350) = 28311552 * k + 7618675 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7618675) = 42467328 * k + 11428013 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 11428013) = 63700992 * k + 17142020 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 17142020) = 31850496 * k + 8571010 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8571010) = 15925248 * k + 4285505 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4285505) = 23887872 * k + 6428258 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6428258) = 11943936 * k + 3214129 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3214129) = 17915904 * k + 4821194 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 4821194) = 8957952 * k + 2410597 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2410597) = 13436928 * k + 3615896 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 3615896) = 6718464 * k + 1807948 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 1807948) = 3359232 * k + 903974 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 903974) = 1679616 * k + 451987 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 451987) = 2519424 * k + 677981 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 677981) = 3779136 * k + 1016972 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1016972) = 1889568 * k + 508486 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 508486) = 944784 * k + 254243 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 254243) = 1417176 * k + 381365 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 381365) = 2125764 * k + 572048 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 572048) = 1062882 * k + 286024 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 286024) = 531441 * k + 143012 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (8817 + 32768 * k)) - 1 = 679477248 * k + 182848193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 182848193) = 1019215872 * k + 274272290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 274272290) = 509607936 * k + 137136145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 137136145) = 764411904 * k + 205704218 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 205704218) = 382205952 * k + 102852109 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 102852109) = 573308928 * k + 154278164 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 154278164) = 286654464 * k + 77139082 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 77139082) = 143327232 * k + 38569541 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 38569541) = 214990848 * k + 57854312 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 57854312) = 107495424 * k + 28927156 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 28927156) = 53747712 * k + 14463578 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 14463578) = 26873856 * k + 7231789 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 7231789) = 40310784 * k + 10847684 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 10847684) = 20155392 * k + 5423842 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 5423842) = 10077696 * k + 2711921 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 2711921) = 15116544 * k + 4067882 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4067882) = 7558272 * k + 2033941 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2033941) = 11337408 * k + 3050912 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3050912) = 5668704 * k + 1525456 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1525456) = 2834352 * k + 762728 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 762728) = 1417176 * k + 381364 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 381364) = 708588 * k + 190682 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 190682) = 354294 * k + 95341 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 95341) = 531441 * k + 143012 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9214 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9214 + 32768 * k)) = 4782969 * k + 1345052 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9214 + 32768 * k)) - 1) = 4782969 * k + 1345052 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9214 + 32768 * k) = 75497472 * k + 21231154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 21231154) = 37748736 * k + 10615577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 10615577) = 56623104 * k + 15923366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 15923366) = 28311552 * k + 7961683 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 7961683) = 42467328 * k + 11942525 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 11942525) = 63700992 * k + 17913788 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 17913788) = 31850496 * k + 8956894 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 8956894) = 15925248 * k + 4478447 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4478447) = 23887872 * k + 6717671 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6717671) = 35831808 * k + 10076507 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 10076507) = 53747712 * k + 15114761 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 15114761) = 80621568 * k + 22672142 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 22672142) = 40310784 * k + 11336071 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 11336071) = 60466176 * k + 17004107 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 17004107) = 90699264 * k + 25506161 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 25506161) = 136048896 * k + 38259242 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 38259242) = 68024448 * k + 19129621 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 19129621) = 102036672 * k + 28694432 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 28694432) = 51018336 * k + 14347216 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 14347216) = 25509168 * k + 7173608 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 7173608) = 12754584 * k + 3586804 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 3586804) = 6377292 * k + 1793402 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1793402) = 3188646 * k + 896701 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 896701) = 4782969 * k + 1345052 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9214 + 32768 * k)) - 1 = 679477248 * k + 191080385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 191080385) = 1019215872 * k + 286620578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 286620578) = 509607936 * k + 143310289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 143310289) = 764411904 * k + 214965434 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 214965434) = 382205952 * k + 107482717 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 107482717) = 573308928 * k + 161224076 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 161224076) = 286654464 * k + 80612038 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 80612038) = 143327232 * k + 40306019 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 40306019) = 214990848 * k + 60459029 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 60459029) = 322486272 * k + 90688544 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 90688544) = 161243136 * k + 45344272 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 45344272) = 80621568 * k + 22672136 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 22672136) = 40310784 * k + 11336068 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 11336068) = 20155392 * k + 5668034 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 5668034) = 10077696 * k + 2834017 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 2834017) = 15116544 * k + 4251026 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4251026) = 7558272 * k + 2125513 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2125513) = 11337408 * k + 3188270 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3188270) = 5668704 * k + 1594135 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1594135) = 8503056 * k + 2391203 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2391203) = 12754584 * k + 3586805 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 3586805) = 19131876 * k + 5380208 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 5380208) = 9565938 * k + 2690104 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 2690104) = 4782969 * k + 1345052 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9486 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9486 + 32768 * k)) = 1594323 * k + 461585 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9486 + 32768 * k)) - 1) = 1594323 * k + 461585 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9486 + 32768 * k) = 75497472 * k + 21857842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 21857842) = 37748736 * k + 10928921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 10928921) = 56623104 * k + 16393382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 16393382) = 28311552 * k + 8196691 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8196691) = 42467328 * k + 12295037 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 12295037) = 63700992 * k + 18442556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 18442556) = 31850496 * k + 9221278 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9221278) = 15925248 * k + 4610639 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4610639) = 23887872 * k + 6915959 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 6915959) = 35831808 * k + 10373939 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 10373939) = 53747712 * k + 15560909 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 15560909) = 80621568 * k + 23341364 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 23341364) = 40310784 * k + 11670682 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 11670682) = 20155392 * k + 5835341 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 5835341) = 30233088 * k + 8753012 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 8753012) = 15116544 * k + 4376506 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4376506) = 7558272 * k + 2188253 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2188253) = 11337408 * k + 3282380 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3282380) = 5668704 * k + 1641190 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1641190) = 2834352 * k + 820595 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 820595) = 4251528 * k + 1230893 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1230893) = 6377292 * k + 1846340 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1846340) = 3188646 * k + 923170 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 923170) = 1594323 * k + 461585 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9486 + 32768 * k)) - 1 = 679477248 * k + 196720577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 196720577) = 1019215872 * k + 295080866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 295080866) = 509607936 * k + 147540433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 147540433) = 764411904 * k + 221310650 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 221310650) = 382205952 * k + 110655325 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 110655325) = 573308928 * k + 165982988 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 165982988) = 286654464 * k + 82991494 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 82991494) = 143327232 * k + 41495747 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 41495747) = 214990848 * k + 62243621 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 62243621) = 322486272 * k + 93365432 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 93365432) = 161243136 * k + 46682716 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 46682716) = 80621568 * k + 23341358 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 23341358) = 40310784 * k + 11670679 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 11670679) = 60466176 * k + 17506019 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 17506019) = 90699264 * k + 26259029 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 26259029) = 136048896 * k + 39388544 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 39388544) = 68024448 * k + 19694272 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 19694272) = 34012224 * k + 9847136 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 9847136) = 17006112 * k + 4923568 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 4923568) = 8503056 * k + 2461784 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2461784) = 4251528 * k + 1230892 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1230892) = 2125764 * k + 615446 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 615446) = 1062882 * k + 307723 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 307723) = 1594323 * k + 461585 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9769 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9769 + 32768 * k)) = 1594323 * k + 475355 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9769 + 32768 * k)) - 1) = 1594323 * k + 475355 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9769 + 32768 * k) = 75497472 * k + 22509874 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 22509874) = 37748736 * k + 11254937 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11254937) = 56623104 * k + 16882406 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 16882406) = 28311552 * k + 8441203 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8441203) = 42467328 * k + 12661805 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 12661805) = 63700992 * k + 18992708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 18992708) = 31850496 * k + 9496354 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9496354) = 15925248 * k + 4748177 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4748177) = 23887872 * k + 7122266 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7122266) = 11943936 * k + 3561133 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3561133) = 17915904 * k + 5341700 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 5341700) = 8957952 * k + 2670850 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2670850) = 4478976 * k + 1335425 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1335425) = 6718464 * k + 2003138 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2003138) = 3359232 * k + 1001569 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1001569) = 5038848 * k + 1502354 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1502354) = 2519424 * k + 751177 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 751177) = 3779136 * k + 1126766 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1126766) = 1889568 * k + 563383 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 563383) = 2834352 * k + 845075 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 845075) = 4251528 * k + 1267613 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1267613) = 6377292 * k + 1901420 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1901420) = 3188646 * k + 950710 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 950710) = 1594323 * k + 475355 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9769 + 32768 * k)) - 1 = 679477248 * k + 202588865 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 202588865) = 1019215872 * k + 303883298 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 303883298) = 509607936 * k + 151941649 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 151941649) = 764411904 * k + 227912474 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 227912474) = 382205952 * k + 113956237 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 113956237) = 573308928 * k + 170934356 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 170934356) = 286654464 * k + 85467178 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 85467178) = 143327232 * k + 42733589 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 42733589) = 214990848 * k + 64100384 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 64100384) = 107495424 * k + 32050192 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 32050192) = 53747712 * k + 16025096 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 16025096) = 26873856 * k + 8012548 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 8012548) = 13436928 * k + 4006274 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 4006274) = 6718464 * k + 2003137 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 2003137) = 10077696 * k + 3004706 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3004706) = 5038848 * k + 1502353 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1502353) = 7558272 * k + 2253530 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2253530) = 3779136 * k + 1126765 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1126765) = 5668704 * k + 1690148 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1690148) = 2834352 * k + 845074 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 845074) = 1417176 * k + 422537 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 422537) = 2125764 * k + 633806 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 633806) = 1062882 * k + 316903 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 316903) = 1594323 * k + 475355 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9774 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9774 + 32768 * k)) = 1594323 * k + 475598 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9774 + 32768 * k)) - 1) = 1594323 * k + 475598 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9774 + 32768 * k) = 75497472 * k + 22521394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 22521394) = 37748736 * k + 11260697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11260697) = 56623104 * k + 16891046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 16891046) = 28311552 * k + 8445523 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8445523) = 42467328 * k + 12668285 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 12668285) = 63700992 * k + 19002428 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 19002428) = 31850496 * k + 9501214 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9501214) = 15925248 * k + 4750607 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4750607) = 23887872 * k + 7125911 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7125911) = 35831808 * k + 10688867 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 10688867) = 53747712 * k + 16033301 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 16033301) = 80621568 * k + 24049952 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 24049952) = 40310784 * k + 12024976 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12024976) = 20155392 * k + 6012488 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6012488) = 10077696 * k + 3006244 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3006244) = 5038848 * k + 1503122 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1503122) = 2519424 * k + 751561 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 751561) = 3779136 * k + 1127342 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1127342) = 1889568 * k + 563671 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 563671) = 2834352 * k + 845507 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 845507) = 4251528 * k + 1268261 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1268261) = 6377292 * k + 1902392 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1902392) = 3188646 * k + 951196 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 951196) = 1594323 * k + 475598 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9774 + 32768 * k)) - 1 = 679477248 * k + 202692545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 202692545) = 1019215872 * k + 304038818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 304038818) = 509607936 * k + 152019409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 152019409) = 764411904 * k + 228029114 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 228029114) = 382205952 * k + 114014557 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 114014557) = 573308928 * k + 171021836 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 171021836) = 286654464 * k + 85510918 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 85510918) = 143327232 * k + 42755459 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 42755459) = 214990848 * k + 64133189 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 64133189) = 322486272 * k + 96199784 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 96199784) = 161243136 * k + 48099892 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 48099892) = 80621568 * k + 24049946 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 24049946) = 40310784 * k + 12024973 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12024973) = 60466176 * k + 18037460 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 18037460) = 30233088 * k + 9018730 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 9018730) = 15116544 * k + 4509365 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4509365) = 22674816 * k + 6764048 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 6764048) = 11337408 * k + 3382024 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3382024) = 5668704 * k + 1691012 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1691012) = 2834352 * k + 845506 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 845506) = 1417176 * k + 422753 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 422753) = 2125764 * k + 634130 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 634130) = 1062882 * k + 317065 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 317065) = 1594323 * k + 475598 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9789 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9789 + 32768 * k)) = 14348907 * k + 4286945 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9789 + 32768 * k)) - 1) = 14348907 * k + 4286945 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9789 + 32768 * k) = 75497472 * k + 22555954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 22555954) = 37748736 * k + 11277977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11277977) = 56623104 * k + 16916966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 16916966) = 28311552 * k + 8458483 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8458483) = 42467328 * k + 12687725 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 12687725) = 63700992 * k + 19031588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 19031588) = 31850496 * k + 9515794 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9515794) = 15925248 * k + 4757897 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4757897) = 23887872 * k + 7136846 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7136846) = 11943936 * k + 3568423 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3568423) = 17915904 * k + 5352635 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 5352635) = 26873856 * k + 8028953 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 8028953) = 40310784 * k + 12043430 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12043430) = 20155392 * k + 6021715 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6021715) = 30233088 * k + 9032573 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 9032573) = 45349632 * k + 13548860 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 13548860) = 22674816 * k + 6774430 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 6774430) = 11337408 * k + 3387215 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3387215) = 17006112 * k + 5080823 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5080823) = 25509168 * k + 7621235 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 7621235) = 38263752 * k + 11431853 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 11431853) = 57395628 * k + 17147780 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 17147780) = 28697814 * k + 8573890 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 8573890) = 14348907 * k + 4286945 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9789 + 32768 * k)) - 1 = 679477248 * k + 203003585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 203003585) = 1019215872 * k + 304505378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 304505378) = 509607936 * k + 152252689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 152252689) = 764411904 * k + 228379034 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 228379034) = 382205952 * k + 114189517 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 114189517) = 573308928 * k + 171284276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 171284276) = 286654464 * k + 85642138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 85642138) = 143327232 * k + 42821069 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 42821069) = 214990848 * k + 64231604 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 64231604) = 107495424 * k + 32115802 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 32115802) = 53747712 * k + 16057901 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 16057901) = 80621568 * k + 24086852 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 24086852) = 40310784 * k + 12043426 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12043426) = 20155392 * k + 6021713 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6021713) = 30233088 * k + 9032570 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 9032570) = 15116544 * k + 4516285 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4516285) = 22674816 * k + 6774428 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 6774428) = 11337408 * k + 3387214 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3387214) = 5668704 * k + 1693607 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1693607) = 8503056 * k + 2540411 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2540411) = 12754584 * k + 3810617 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 3810617) = 19131876 * k + 5715926 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 5715926) = 9565938 * k + 2857963 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 2857963) = 14348907 * k + 4286945 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_9885 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (9885 + 32768 * k)) = 14348907 * k + 4328984 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (9885 + 32768 * k)) - 1) = 14348907 * k + 4328984 := by
  constructor
  · have arg_eq : 2098 + 2304 * (9885 + 32768 * k) = 75497472 * k + 22777138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 22777138) = 37748736 * k + 11388569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11388569) = 56623104 * k + 17082854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 17082854) = 28311552 * k + 8541427 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8541427) = 42467328 * k + 12812141 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 12812141) = 63700992 * k + 19218212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 19218212) = 31850496 * k + 9609106 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9609106) = 15925248 * k + 4804553 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4804553) = 23887872 * k + 7206830 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7206830) = 11943936 * k + 3603415 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3603415) = 17915904 * k + 5405123 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 5405123) = 26873856 * k + 8107685 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 8107685) = 40310784 * k + 12161528 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12161528) = 20155392 * k + 6080764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6080764) = 10077696 * k + 3040382 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3040382) = 5038848 * k + 1520191 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1520191) = 7558272 * k + 2280287 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2280287) = 11337408 * k + 3420431 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3420431) = 17006112 * k + 5130647 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5130647) = 25509168 * k + 7695971 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 7695971) = 38263752 * k + 11543957 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 11543957) = 57395628 * k + 17315936 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 17315936) = 28697814 * k + 8657968 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 8657968) = 14348907 * k + 4328984 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (9885 + 32768 * k)) - 1 = 679477248 * k + 204994241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 204994241) = 1019215872 * k + 307491362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 307491362) = 509607936 * k + 153745681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 153745681) = 764411904 * k + 230618522 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 230618522) = 382205952 * k + 115309261 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 115309261) = 573308928 * k + 172963892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 172963892) = 286654464 * k + 86481946 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 86481946) = 143327232 * k + 43240973 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 43240973) = 214990848 * k + 64861460 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 64861460) = 107495424 * k + 32430730 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 32430730) = 53747712 * k + 16215365 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 16215365) = 80621568 * k + 24323048 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 24323048) = 40310784 * k + 12161524 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12161524) = 20155392 * k + 6080762 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6080762) = 10077696 * k + 3040381 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3040381) = 15116544 * k + 4560572 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4560572) = 7558272 * k + 2280286 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2280286) = 3779136 * k + 1140143 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1140143) = 5668704 * k + 1710215 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1710215) = 8503056 * k + 2565323 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2565323) = 12754584 * k + 3847985 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 3847985) = 19131876 * k + 5771978 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 5771978) = 9565938 * k + 2885989 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 2885989) = 14348907 * k + 4328984 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_10067 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (10067 + 32768 * k)) = 1594323 * k + 489854 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (10067 + 32768 * k)) - 1) = 1594323 * k + 489854 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10067 + 32768 * k) = 75497472 * k + 23196466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 23196466) = 37748736 * k + 11598233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11598233) = 56623104 * k + 17397350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 17397350) = 28311552 * k + 8698675 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8698675) = 42467328 * k + 13048013 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 13048013) = 63700992 * k + 19572020 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 19572020) = 31850496 * k + 9786010 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 9786010) = 15925248 * k + 4893005 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 4893005) = 23887872 * k + 7339508 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7339508) = 11943936 * k + 3669754 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 3669754) = 5971968 * k + 1834877 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 1834877) = 8957952 * k + 2752316 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 2752316) = 4478976 * k + 1376158 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 1376158) = 2239488 * k + 688079 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 688079) = 3359232 * k + 1032119 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1032119) = 5038848 * k + 1548179 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 1548179) = 7558272 * k + 2322269 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2322269) = 11337408 * k + 3483404 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3483404) = 5668704 * k + 1741702 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1741702) = 2834352 * k + 870851 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 870851) = 4251528 * k + 1306277 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1306277) = 6377292 * k + 1959416 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 1959416) = 3188646 * k + 979708 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 979708) = 1594323 * k + 489854 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (10067 + 32768 * k)) - 1 = 679477248 * k + 208768193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 208768193) = 1019215872 * k + 313152290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 313152290) = 509607936 * k + 156576145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 156576145) = 764411904 * k + 234864218 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 234864218) = 382205952 * k + 117432109 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 117432109) = 573308928 * k + 176148164 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 176148164) = 286654464 * k + 88074082 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 88074082) = 143327232 * k + 44037041 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 44037041) = 214990848 * k + 66055562 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 66055562) = 107495424 * k + 33027781 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 33027781) = 161243136 * k + 49541672 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 49541672) = 80621568 * k + 24770836 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 24770836) = 40310784 * k + 12385418 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12385418) = 20155392 * k + 6192709 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6192709) = 30233088 * k + 9289064 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 9289064) = 15116544 * k + 4644532 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4644532) = 7558272 * k + 2322266 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 2322266) = 3779136 * k + 1161133 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1161133) = 5668704 * k + 1741700 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1741700) = 2834352 * k + 870850 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 870850) = 1417176 * k + 435425 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 435425) = 2125764 * k + 653138 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 653138) = 1062882 * k + 326569 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 326569) = 1594323 * k + 489854 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_10306 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (10306 + 32768 * k)) = 1594323 * k + 501482 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (10306 + 32768 * k)) - 1) = 1594323 * k + 501482 := by
  constructor
  · have arg_eq : 2098 + 2304 * (10306 + 32768 * k) = 75497472 * k + 23747122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 23747122) = 37748736 * k + 11873561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 11873561) = 56623104 * k + 17810342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 17810342) = 28311552 * k + 8905171 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 8905171) = 42467328 * k + 13357757 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 13357757) = 63700992 * k + 20036636 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 20036636) = 31850496 * k + 10018318 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 10018318) = 15925248 * k + 5009159 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 5009159) = 23887872 * k + 7513739 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 7513739) = 35831808 * k + 11270609 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 11270609) = 53747712 * k + 16905914 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 16905914) = 26873856 * k + 8452957 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 8452957) = 40310784 * k + 12679436 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 12679436) = 20155392 * k + 6339718 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 6339718) = 10077696 * k + 3169859 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 3169859) = 15116544 * k + 4754789 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 4754789) = 22674816 * k + 7132184 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 7132184) = 11337408 * k + 3566092 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 3566092) = 5668704 * k + 1783046 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 1783046) = 2834352 * k + 891523 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 891523) = 4251528 * k + 1337285 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1337285) = 6377292 * k + 2005928 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 2005928) = 3188646 * k + 1002964 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1002964) = 1594323 * k + 501482 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (10306 + 32768 * k)) - 1 = 679477248 * k + 213724097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 213724097) = 1019215872 * k + 320586146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 320586146) = 509607936 * k + 160293073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 160293073) = 764411904 * k + 240439610 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 240439610) = 382205952 * k + 120219805 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 120219805) = 573308928 * k + 180329708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 180329708) = 286654464 * k + 90164854 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 90164854) = 143327232 * k + 45082427 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 45082427) = 214990848 * k + 67623641 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 67623641) = 322486272 * k + 101435462 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 101435462) = 161243136 * k + 50717731 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 50717731) = 241864704 * k + 76076597 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 76076597) = 362797056 * k + 114114896 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 114114896) = 181398528 * k + 57057448 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 57057448) = 90699264 * k + 28528724 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 28528724) = 45349632 * k + 14264362 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 14264362) = 22674816 * k + 7132181 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 7132181) = 34012224 * k + 10698272 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 10698272) = 17006112 * k + 5349136 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 5349136) = 8503056 * k + 2674568 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 2674568) = 4251528 * k + 1337284 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 1337284) = 2125764 * k + 668642 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 668642) = 1062882 * k + 334321 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 334321) = 1594323 * k + 501482 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard12
