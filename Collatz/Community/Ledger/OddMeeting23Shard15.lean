import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard15 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard15

open CollatzConjecture.QBDirectMeeting

theorem meet23_15785 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15785 + 32768 * k)) = 14348907 * k + 6912560 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15785 + 32768 * k)) - 1) = 14348907 * k + 6912560 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15785 + 32768 * k) = 75497472 * k + 36370738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 36370738) = 37748736 * k + 18185369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18185369) = 56623104 * k + 27278054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27278054) = 28311552 * k + 13639027 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13639027) = 42467328 * k + 20458541 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20458541) = 63700992 * k + 30687812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30687812) = 31850496 * k + 15343906 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15343906) = 15925248 * k + 7671953 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7671953) = 23887872 * k + 11507930 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11507930) = 11943936 * k + 5753965 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5753965) = 17915904 * k + 8630948 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8630948) = 8957952 * k + 4315474 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4315474) = 4478976 * k + 2157737 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2157737) = 6718464 * k + 3236606 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3236606) = 3359232 * k + 1618303 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1618303) = 5038848 * k + 2427455 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2427455) = 7558272 * k + 3641183 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3641183) = 11337408 * k + 5461775 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5461775) = 17006112 * k + 8192663 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8192663) = 25509168 * k + 12288995 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 12288995) = 38263752 * k + 18433493 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 18433493) = 57395628 * k + 27650240 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 27650240) = 28697814 * k + 13825120 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 13825120) = 14348907 * k + 6912560 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15785 + 32768 * k)) - 1 = 679477248 * k + 327336641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 327336641) = 1019215872 * k + 491004962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 491004962) = 509607936 * k + 245502481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 245502481) = 764411904 * k + 368253722 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 368253722) = 382205952 * k + 184126861 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 184126861) = 573308928 * k + 276190292 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 276190292) = 286654464 * k + 138095146 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 138095146) = 143327232 * k + 69047573 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 69047573) = 214990848 * k + 103571360 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 103571360) = 107495424 * k + 51785680 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 51785680) = 53747712 * k + 25892840 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25892840) = 26873856 * k + 12946420 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 12946420) = 13436928 * k + 6473210 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6473210) = 6718464 * k + 3236605 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3236605) = 10077696 * k + 4854908 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4854908) = 5038848 * k + 2427454 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2427454) = 2519424 * k + 1213727 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1213727) = 3779136 * k + 1820591 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1820591) = 5668704 * k + 2730887 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2730887) = 8503056 * k + 4096331 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4096331) = 12754584 * k + 6144497 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6144497) = 19131876 * k + 9216746 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9216746) = 9565938 * k + 4608373 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4608373) = 14348907 * k + 6912560 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15790 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15790 + 32768 * k)) = 14348907 * k + 6914747 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15790 + 32768 * k)) - 1) = 14348907 * k + 6914747 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15790 + 32768 * k) = 75497472 * k + 36382258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 36382258) = 37748736 * k + 18191129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18191129) = 56623104 * k + 27286694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27286694) = 28311552 * k + 13643347 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13643347) = 42467328 * k + 20465021 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20465021) = 63700992 * k + 30697532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30697532) = 31850496 * k + 15348766 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15348766) = 15925248 * k + 7674383 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7674383) = 23887872 * k + 11511575 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11511575) = 35831808 * k + 17267363 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17267363) = 53747712 * k + 25901045 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 25901045) = 80621568 * k + 38851568 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38851568) = 40310784 * k + 19425784 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19425784) = 20155392 * k + 9712892 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9712892) = 10077696 * k + 4856446 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4856446) = 5038848 * k + 2428223 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2428223) = 7558272 * k + 3642335 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3642335) = 11337408 * k + 5463503 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5463503) = 17006112 * k + 8195255 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8195255) = 25509168 * k + 12292883 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 12292883) = 38263752 * k + 18439325 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 18439325) = 57395628 * k + 27658988 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 27658988) = 28697814 * k + 13829494 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 13829494) = 14348907 * k + 6914747 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15790 + 32768 * k)) - 1 = 679477248 * k + 327440321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 327440321) = 1019215872 * k + 491160482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 491160482) = 509607936 * k + 245580241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 245580241) = 764411904 * k + 368370362 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 368370362) = 382205952 * k + 184185181 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 184185181) = 573308928 * k + 276277772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 276277772) = 286654464 * k + 138138886 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 138138886) = 143327232 * k + 69069443 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 69069443) = 214990848 * k + 103604165 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 103604165) = 322486272 * k + 155406248 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 155406248) = 161243136 * k + 77703124 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 77703124) = 80621568 * k + 38851562 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 38851562) = 40310784 * k + 19425781 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19425781) = 60466176 * k + 29138672 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 29138672) = 30233088 * k + 14569336 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14569336) = 15116544 * k + 7284668 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7284668) = 7558272 * k + 3642334 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3642334) = 3779136 * k + 1821167 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1821167) = 5668704 * k + 2731751 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2731751) = 8503056 * k + 4097627 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4097627) = 12754584 * k + 6146441 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6146441) = 19131876 * k + 9219662 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9219662) = 9565938 * k + 4609831 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4609831) = 14348907 * k + 6914747 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_15884 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (15884 + 32768 * k)) = 531441 * k + 257627 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (15884 + 32768 * k)) - 1) = 531441 * k + 257627 := by
  constructor
  · have arg_eq : 2098 + 2304 * (15884 + 32768 * k) = 75497472 * k + 36598834 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 36598834) = 37748736 * k + 18299417 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18299417) = 56623104 * k + 27449126 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27449126) = 28311552 * k + 13724563 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13724563) = 42467328 * k + 20586845 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20586845) = 63700992 * k + 30880268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 30880268) = 31850496 * k + 15440134 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15440134) = 15925248 * k + 7720067 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7720067) = 23887872 * k + 11580101 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11580101) = 35831808 * k + 17370152 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17370152) = 17915904 * k + 8685076 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8685076) = 8957952 * k + 4342538 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4342538) = 4478976 * k + 2171269 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2171269) = 6718464 * k + 3256904 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3256904) = 3359232 * k + 1628452 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1628452) = 1679616 * k + 814226 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 814226) = 839808 * k + 407113 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 407113) = 1259712 * k + 610670 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 610670) = 629856 * k + 305335 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 305335) = 944784 * k + 458003 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 458003) = 1417176 * k + 687005 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 687005) = 2125764 * k + 1030508 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1030508) = 1062882 * k + 515254 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 515254) = 531441 * k + 257627 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (15884 + 32768 * k)) - 1 = 679477248 * k + 329389505 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 329389505) = 1019215872 * k + 494084258 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 494084258) = 509607936 * k + 247042129 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 247042129) = 764411904 * k + 370563194 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 370563194) = 382205952 * k + 185281597 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 185281597) = 573308928 * k + 277922396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 277922396) = 286654464 * k + 138961198 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 138961198) = 143327232 * k + 69480599 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 69480599) = 214990848 * k + 104220899 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 104220899) = 322486272 * k + 156331349 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 156331349) = 483729408 * k + 234497024 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 234497024) = 241864704 * k + 117248512 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 117248512) = 120932352 * k + 58624256 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 58624256) = 60466176 * k + 29312128 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 29312128) = 30233088 * k + 14656064 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14656064) = 15116544 * k + 7328032 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7328032) = 7558272 * k + 3664016 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3664016) = 3779136 * k + 1832008 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1832008) = 1889568 * k + 916004 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 916004) = 944784 * k + 458002 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 458002) = 472392 * k + 229001 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (472392 * k + 229001) = 708588 * k + 343502 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 343502) = 354294 * k + 171751 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 171751) = 531441 * k + 257627 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16110 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16110 + 32768 * k)) = 1594323 * k + 783875 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16110 + 32768 * k)) - 1) = 1594323 * k + 783875 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16110 + 32768 * k) = 75497472 * k + 37119538 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 37119538) = 37748736 * k + 18559769 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18559769) = 56623104 * k + 27839654 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 27839654) = 28311552 * k + 13919827 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 13919827) = 42467328 * k + 20879741 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 20879741) = 63700992 * k + 31319612 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 31319612) = 31850496 * k + 15659806 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15659806) = 15925248 * k + 7829903 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7829903) = 23887872 * k + 11744855 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11744855) = 35831808 * k + 17617283 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17617283) = 53747712 * k + 26425925 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 26425925) = 80621568 * k + 39638888 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 39638888) = 40310784 * k + 19819444 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19819444) = 20155392 * k + 9909722 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9909722) = 10077696 * k + 4954861 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4954861) = 15116544 * k + 7432292 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7432292) = 7558272 * k + 3716146 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3716146) = 3779136 * k + 1858073 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1858073) = 5668704 * k + 2787110 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2787110) = 2834352 * k + 1393555 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1393555) = 4251528 * k + 2090333 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2090333) = 6377292 * k + 3135500 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3135500) = 3188646 * k + 1567750 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1567750) = 1594323 * k + 783875 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16110 + 32768 * k)) - 1 = 679477248 * k + 334075841 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 334075841) = 1019215872 * k + 501113762 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 501113762) = 509607936 * k + 250556881 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 250556881) = 764411904 * k + 375835322 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 375835322) = 382205952 * k + 187917661 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 187917661) = 573308928 * k + 281876492 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 281876492) = 286654464 * k + 140938246 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 140938246) = 143327232 * k + 70469123 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 70469123) = 214990848 * k + 105703685 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 105703685) = 322486272 * k + 158555528 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 158555528) = 161243136 * k + 79277764 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 79277764) = 80621568 * k + 39638882 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 39638882) = 40310784 * k + 19819441 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 19819441) = 60466176 * k + 29729162 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 29729162) = 30233088 * k + 14864581 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 14864581) = 45349632 * k + 22296872 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 22296872) = 22674816 * k + 11148436 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11148436) = 11337408 * k + 5574218 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5574218) = 5668704 * k + 2787109 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2787109) = 8503056 * k + 4180664 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4180664) = 4251528 * k + 2090332 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2090332) = 2125764 * k + 1045166 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1045166) = 1062882 * k + 522583 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 522583) = 1594323 * k + 783875 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16217 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16217 + 32768 * k)) = 4782969 * k + 2367245 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16217 + 32768 * k)) - 1) = 4782969 * k + 2367245 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16217 + 32768 * k) = 75497472 * k + 37366066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 37366066) = 37748736 * k + 18683033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18683033) = 56623104 * k + 28024550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 28024550) = 28311552 * k + 14012275 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14012275) = 42467328 * k + 21018413 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 21018413) = 63700992 * k + 31527620 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 31527620) = 31850496 * k + 15763810 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15763810) = 15925248 * k + 7881905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7881905) = 23887872 * k + 11822858 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11822858) = 11943936 * k + 5911429 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5911429) = 17915904 * k + 8867144 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8867144) = 8957952 * k + 4433572 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4433572) = 4478976 * k + 2216786 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2216786) = 2239488 * k + 1108393 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1108393) = 3359232 * k + 1662590 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1662590) = 1679616 * k + 831295 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 831295) = 2519424 * k + 1246943 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1246943) = 3779136 * k + 1870415 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1870415) = 5668704 * k + 2805623 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2805623) = 8503056 * k + 4208435 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4208435) = 12754584 * k + 6312653 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6312653) = 19131876 * k + 9468980 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9468980) = 9565938 * k + 4734490 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4734490) = 4782969 * k + 2367245 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16217 + 32768 * k)) - 1 = 679477248 * k + 336294593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 336294593) = 1019215872 * k + 504441890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 504441890) = 509607936 * k + 252220945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 252220945) = 764411904 * k + 378331418 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 378331418) = 382205952 * k + 189165709 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 189165709) = 573308928 * k + 283748564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 283748564) = 286654464 * k + 141874282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 141874282) = 143327232 * k + 70937141 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 70937141) = 214990848 * k + 106405712 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 106405712) = 107495424 * k + 53202856 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 53202856) = 53747712 * k + 26601428 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 26601428) = 26873856 * k + 13300714 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 13300714) = 13436928 * k + 6650357 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6650357) = 20155392 * k + 9975536 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 9975536) = 10077696 * k + 4987768 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 4987768) = 5038848 * k + 2493884 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2493884) = 2519424 * k + 1246942 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1246942) = 1259712 * k + 623471 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 623471) = 1889568 * k + 935207 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 935207) = 2834352 * k + 1402811 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1402811) = 4251528 * k + 2104217 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2104217) = 6377292 * k + 3156326 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3156326) = 3188646 * k + 1578163 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1578163) = 4782969 * k + 2367245 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16298 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16298 + 32768 * k)) = 531441 * k + 264341 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16298 + 32768 * k)) - 1) = 531441 * k + 264341 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16298 + 32768 * k) = 75497472 * k + 37552690 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 37552690) = 37748736 * k + 18776345 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18776345) = 56623104 * k + 28164518 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 28164518) = 28311552 * k + 14082259 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14082259) = 42467328 * k + 21123389 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 21123389) = 63700992 * k + 31685084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 31685084) = 31850496 * k + 15842542 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15842542) = 15925248 * k + 7921271 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7921271) = 23887872 * k + 11881907 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11881907) = 35831808 * k + 17822861 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 17822861) = 53747712 * k + 26734292 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 26734292) = 26873856 * k + 13367146 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 13367146) = 13436928 * k + 6683573 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 6683573) = 20155392 * k + 10025360 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10025360) = 10077696 * k + 5012680 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5012680) = 5038848 * k + 2506340 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2506340) = 2519424 * k + 1253170 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1253170) = 1259712 * k + 626585 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 626585) = 1889568 * k + 939878 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 939878) = 944784 * k + 469939 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 469939) = 1417176 * k + 704909 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 704909) = 2125764 * k + 1057364 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1057364) = 1062882 * k + 528682 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 528682) = 531441 * k + 264341 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16298 + 32768 * k)) - 1 = 679477248 * k + 337974209 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 337974209) = 1019215872 * k + 506961314 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 506961314) = 509607936 * k + 253480657 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 253480657) = 764411904 * k + 380220986 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 380220986) = 382205952 * k + 190110493 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 190110493) = 573308928 * k + 285165740 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 285165740) = 286654464 * k + 142582870 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 142582870) = 143327232 * k + 71291435 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 71291435) = 214990848 * k + 106937153 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 106937153) = 322486272 * k + 160405730 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 160405730) = 161243136 * k + 80202865 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 80202865) = 241864704 * k + 120304298 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 120304298) = 120932352 * k + 60152149 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 60152149) = 181398528 * k + 90228224 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 90228224) = 90699264 * k + 45114112 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 45114112) = 45349632 * k + 22557056 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 22557056) = 22674816 * k + 11278528 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11278528) = 11337408 * k + 5639264 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5639264) = 5668704 * k + 2819632 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2819632) = 2834352 * k + 1409816 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1409816) = 1417176 * k + 704908 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 704908) = 708588 * k + 352454 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 352454) = 354294 * k + 176227 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 176227) = 531441 * k + 264341 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16397 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16397 + 32768 * k)) = 4782969 * k + 2393516 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16397 + 32768 * k)) - 1) = 4782969 * k + 2393516 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16397 + 32768 * k) = 75497472 * k + 37780786 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 37780786) = 37748736 * k + 18890393 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 18890393) = 56623104 * k + 28335590 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 28335590) = 28311552 * k + 14167795 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14167795) = 42467328 * k + 21251693 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 21251693) = 63700992 * k + 31877540 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 31877540) = 31850496 * k + 15938770 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 15938770) = 15925248 * k + 7969385 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 7969385) = 23887872 * k + 11954078 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 11954078) = 11943936 * k + 5977039 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 5977039) = 17915904 * k + 8965559 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 8965559) = 26873856 * k + 13448339 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 13448339) = 40310784 * k + 20172509 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20172509) = 60466176 * k + 30258764 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 30258764) = 30233088 * k + 15129382 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15129382) = 15116544 * k + 7564691 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7564691) = 22674816 * k + 11347037 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11347037) = 34012224 * k + 17020556 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 17020556) = 17006112 * k + 8510278 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8510278) = 8503056 * k + 4255139 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4255139) = 12754584 * k + 6382709 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6382709) = 19131876 * k + 9574064 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9574064) = 9565938 * k + 4787032 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4787032) = 4782969 * k + 2393516 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16397 + 32768 * k)) - 1 = 679477248 * k + 340027073 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 340027073) = 1019215872 * k + 510040610 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 510040610) = 509607936 * k + 255020305 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 255020305) = 764411904 * k + 382530458 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 382530458) = 382205952 * k + 191265229 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 191265229) = 573308928 * k + 286897844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 286897844) = 286654464 * k + 143448922 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 143448922) = 143327232 * k + 71724461 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 71724461) = 214990848 * k + 107586692 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 107586692) = 107495424 * k + 53793346 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 53793346) = 53747712 * k + 26896673 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 26896673) = 80621568 * k + 40345010 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 40345010) = 40310784 * k + 20172505 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20172505) = 60466176 * k + 30258758 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 30258758) = 30233088 * k + 15129379 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15129379) = 45349632 * k + 22694069 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 22694069) = 68024448 * k + 34041104 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 34041104) = 34012224 * k + 17020552 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 17020552) = 17006112 * k + 8510276 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8510276) = 8503056 * k + 4255138 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4255138) = 4251528 * k + 2127569 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2127569) = 6377292 * k + 3191354 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3191354) = 3188646 * k + 1595677 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1595677) = 4782969 * k + 2393516 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16525 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16525 + 32768 * k)) = 4782969 * k + 2412200 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16525 + 32768 * k)) - 1) = 4782969 * k + 2412200 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16525 + 32768 * k) = 75497472 * k + 38075698 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 38075698) = 37748736 * k + 19037849 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 19037849) = 56623104 * k + 28556774 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 28556774) = 28311552 * k + 14278387 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14278387) = 42467328 * k + 21417581 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 21417581) = 63700992 * k + 32126372 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 32126372) = 31850496 * k + 16063186 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 16063186) = 15925248 * k + 8031593 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8031593) = 23887872 * k + 12047390 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12047390) = 11943936 * k + 6023695 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6023695) = 17915904 * k + 9035543 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 9035543) = 26873856 * k + 13553315 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 13553315) = 40310784 * k + 20329973 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20329973) = 60466176 * k + 30494960 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 30494960) = 30233088 * k + 15247480 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15247480) = 15116544 * k + 7623740 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7623740) = 7558272 * k + 3811870 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3811870) = 3779136 * k + 1905935 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1905935) = 5668704 * k + 2858903 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2858903) = 8503056 * k + 4288355 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4288355) = 12754584 * k + 6432533 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6432533) = 19131876 * k + 9648800 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 9648800) = 9565938 * k + 4824400 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 4824400) = 4782969 * k + 2412200 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16525 + 32768 * k)) - 1 = 679477248 * k + 342681281 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 342681281) = 1019215872 * k + 514021922 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 514021922) = 509607936 * k + 257010961 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 257010961) = 764411904 * k + 385516442 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 385516442) = 382205952 * k + 192758221 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 192758221) = 573308928 * k + 289137332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 289137332) = 286654464 * k + 144568666 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 144568666) = 143327232 * k + 72284333 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 72284333) = 214990848 * k + 108426500 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 108426500) = 107495424 * k + 54213250 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 54213250) = 53747712 * k + 27106625 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 27106625) = 80621568 * k + 40659938 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 40659938) = 40310784 * k + 20329969 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20329969) = 60466176 * k + 30494954 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 30494954) = 30233088 * k + 15247477 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15247477) = 45349632 * k + 22871216 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 22871216) = 22674816 * k + 11435608 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11435608) = 11337408 * k + 5717804 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5717804) = 5668704 * k + 2858902 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2858902) = 2834352 * k + 1429451 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1429451) = 4251528 * k + 2144177 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2144177) = 6377292 * k + 3216266 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3216266) = 3188646 * k + 1608133 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1608133) = 4782969 * k + 2412200 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_16797 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (16797 + 32768 * k)) = 1594323 * k + 817301 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (16797 + 32768 * k)) - 1) = 1594323 * k + 817301 := by
  constructor
  · have arg_eq : 2098 + 2304 * (16797 + 32768 * k) = 75497472 * k + 38702386 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 38702386) = 37748736 * k + 19351193 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 19351193) = 56623104 * k + 29026790 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 29026790) = 28311552 * k + 14513395 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14513395) = 42467328 * k + 21770093 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 21770093) = 63700992 * k + 32655140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 32655140) = 31850496 * k + 16327570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 16327570) = 15925248 * k + 8163785 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8163785) = 23887872 * k + 12245678 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12245678) = 11943936 * k + 6122839 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6122839) = 17915904 * k + 9184259 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 9184259) = 26873856 * k + 13776389 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 13776389) = 40310784 * k + 20664584 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20664584) = 20155392 * k + 10332292 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10332292) = 10077696 * k + 5166146 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5166146) = 5038848 * k + 2583073 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2583073) = 7558272 * k + 3874610 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3874610) = 3779136 * k + 1937305 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1937305) = 5668704 * k + 2905958 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2905958) = 2834352 * k + 1452979 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1452979) = 4251528 * k + 2179469 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2179469) = 6377292 * k + 3269204 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3269204) = 3188646 * k + 1634602 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1634602) = 1594323 * k + 817301 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (16797 + 32768 * k)) - 1 = 679477248 * k + 348321473 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 348321473) = 1019215872 * k + 522482210 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 522482210) = 509607936 * k + 261241105 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 261241105) = 764411904 * k + 391861658 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 391861658) = 382205952 * k + 195930829 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 195930829) = 573308928 * k + 293896244 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 293896244) = 286654464 * k + 146948122 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 146948122) = 143327232 * k + 73474061 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 73474061) = 214990848 * k + 110211092 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 110211092) = 107495424 * k + 55105546 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 55105546) = 53747712 * k + 27552773 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 27552773) = 80621568 * k + 41329160 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 41329160) = 40310784 * k + 20664580 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 20664580) = 20155392 * k + 10332290 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10332290) = 10077696 * k + 5166145 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5166145) = 15116544 * k + 7749218 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7749218) = 7558272 * k + 3874609 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3874609) = 11337408 * k + 5811914 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5811914) = 5668704 * k + 2905957 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 2905957) = 8503056 * k + 4358936 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4358936) = 4251528 * k + 2179468 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2179468) = 2125764 * k + 1089734 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1089734) = 1062882 * k + 544867 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 544867) = 1594323 * k + 817301 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_17177 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (17177 + 32768 * k)) = 531441 * k + 278597 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (17177 + 32768 * k)) - 1) = 531441 * k + 278597 := by
  constructor
  · have arg_eq : 2098 + 2304 * (17177 + 32768 * k) = 75497472 * k + 39577906 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 39577906) = 37748736 * k + 19788953 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 19788953) = 56623104 * k + 29683430 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 29683430) = 28311552 * k + 14841715 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14841715) = 42467328 * k + 22262573 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 22262573) = 63700992 * k + 33393860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 33393860) = 31850496 * k + 16696930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 16696930) = 15925248 * k + 8348465 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8348465) = 23887872 * k + 12522698 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12522698) = 11943936 * k + 6261349 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6261349) = 17915904 * k + 9392024 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 9392024) = 8957952 * k + 4696012 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4696012) = 4478976 * k + 2348006 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2348006) = 2239488 * k + 1174003 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1174003) = 3359232 * k + 1761005 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1761005) = 5038848 * k + 2641508 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2641508) = 2519424 * k + 1320754 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1320754) = 1259712 * k + 660377 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 660377) = 1889568 * k + 990566 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 990566) = 944784 * k + 495283 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 495283) = 1417176 * k + 742925 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 742925) = 2125764 * k + 1114388 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1114388) = 1062882 * k + 557194 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 557194) = 531441 * k + 278597 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (17177 + 32768 * k)) - 1 = 679477248 * k + 356201153 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 356201153) = 1019215872 * k + 534301730 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 534301730) = 509607936 * k + 267150865 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 267150865) = 764411904 * k + 400726298 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 400726298) = 382205952 * k + 200363149 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 200363149) = 573308928 * k + 300544724 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 300544724) = 286654464 * k + 150272362 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 150272362) = 143327232 * k + 75136181 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 75136181) = 214990848 * k + 112704272 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 112704272) = 107495424 * k + 56352136 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 56352136) = 53747712 * k + 28176068 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 28176068) = 26873856 * k + 14088034 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 14088034) = 13436928 * k + 7044017 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 7044017) = 20155392 * k + 10566026 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10566026) = 10077696 * k + 5283013 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5283013) = 15116544 * k + 7924520 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 7924520) = 7558272 * k + 3962260 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 3962260) = 3779136 * k + 1981130 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 1981130) = 1889568 * k + 990565 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 990565) = 2834352 * k + 1485848 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1485848) = 1417176 * k + 742924 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 742924) = 708588 * k + 371462 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 371462) = 354294 * k + 185731 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 185731) = 531441 * k + 278597 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_17249 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (17249 + 32768 * k)) = 4782969 * k + 2517878 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (17249 + 32768 * k)) - 1) = 4782969 * k + 2517878 := by
  constructor
  · have arg_eq : 2098 + 2304 * (17249 + 32768 * k) = 75497472 * k + 39743794 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 39743794) = 37748736 * k + 19871897 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 19871897) = 56623104 * k + 29807846 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 29807846) = 28311552 * k + 14903923 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 14903923) = 42467328 * k + 22355885 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 22355885) = 63700992 * k + 33533828 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 33533828) = 31850496 * k + 16766914 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 16766914) = 15925248 * k + 8383457 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8383457) = 23887872 * k + 12575186 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12575186) = 11943936 * k + 6287593 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6287593) = 17915904 * k + 9431390 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 9431390) = 8957952 * k + 4715695 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4715695) = 13436928 * k + 7073543 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 7073543) = 20155392 * k + 10610315 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10610315) = 30233088 * k + 15915473 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15915473) = 45349632 * k + 23873210 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 23873210) = 22674816 * k + 11936605 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11936605) = 34012224 * k + 17904908 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 17904908) = 17006112 * k + 8952454 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8952454) = 8503056 * k + 4476227 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4476227) = 12754584 * k + 6714341 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6714341) = 19131876 * k + 10071512 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 10071512) = 9565938 * k + 5035756 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5035756) = 4782969 * k + 2517878 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (17249 + 32768 * k)) - 1 = 679477248 * k + 357694145 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 357694145) = 1019215872 * k + 536541218 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 536541218) = 509607936 * k + 268270609 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 268270609) = 764411904 * k + 402405914 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 402405914) = 382205952 * k + 201202957 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 201202957) = 573308928 * k + 301804436 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 301804436) = 286654464 * k + 150902218 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 150902218) = 143327232 * k + 75451109 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 75451109) = 214990848 * k + 113176664 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 113176664) = 107495424 * k + 56588332 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 56588332) = 53747712 * k + 28294166 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 28294166) = 26873856 * k + 14147083 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 14147083) = 40310784 * k + 21220625 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 21220625) = 60466176 * k + 31830938 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 31830938) = 30233088 * k + 15915469 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 15915469) = 45349632 * k + 23873204 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 23873204) = 22674816 * k + 11936602 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 11936602) = 11337408 * k + 5968301 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 5968301) = 17006112 * k + 8952452 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 8952452) = 8503056 * k + 4476226 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 4476226) = 4251528 * k + 2238113 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2238113) = 6377292 * k + 3357170 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3357170) = 3188646 * k + 1678585 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1678585) = 4782969 * k + 2517878 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_17379 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (17379 + 32768 * k)) = 531441 * k + 281873 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (17379 + 32768 * k)) - 1) = 531441 * k + 281873 := by
  constructor
  · have arg_eq : 2098 + 2304 * (17379 + 32768 * k) = 75497472 * k + 40043314 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 40043314) = 37748736 * k + 20021657 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 20021657) = 56623104 * k + 30032486 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 30032486) = 28311552 * k + 15016243 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 15016243) = 42467328 * k + 22524365 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 22524365) = 63700992 * k + 33786548 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 33786548) = 31850496 * k + 16893274 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 16893274) = 15925248 * k + 8446637 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8446637) = 23887872 * k + 12669956 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12669956) = 11943936 * k + 6334978 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6334978) = 5971968 * k + 3167489 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3167489) = 8957952 * k + 4751234 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4751234) = 4478976 * k + 2375617 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2375617) = 6718464 * k + 3563426 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3563426) = 3359232 * k + 1781713 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1781713) = 5038848 * k + 2672570 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2672570) = 2519424 * k + 1336285 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1336285) = 3779136 * k + 2004428 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2004428) = 1889568 * k + 1002214 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1002214) = 944784 * k + 501107 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 501107) = 1417176 * k + 751661 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 751661) = 2125764 * k + 1127492 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1127492) = 1062882 * k + 563746 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 563746) = 531441 * k + 281873 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (17379 + 32768 * k)) - 1 = 679477248 * k + 360389825 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 360389825) = 1019215872 * k + 540584738 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 540584738) = 509607936 * k + 270292369 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 270292369) = 764411904 * k + 405438554 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 405438554) = 382205952 * k + 202719277 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 202719277) = 573308928 * k + 304078916 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 304078916) = 286654464 * k + 152039458 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 152039458) = 143327232 * k + 76019729 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 76019729) = 214990848 * k + 114029594 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 114029594) = 107495424 * k + 57014797 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 57014797) = 161243136 * k + 85522196 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 85522196) = 80621568 * k + 42761098 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 42761098) = 40310784 * k + 21380549 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 21380549) = 60466176 * k + 32070824 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 32070824) = 30233088 * k + 16035412 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 16035412) = 15116544 * k + 8017706 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8017706) = 7558272 * k + 4008853 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4008853) = 11337408 * k + 6013280 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6013280) = 5668704 * k + 3006640 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3006640) = 2834352 * k + 1503320 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1503320) = 1417176 * k + 751660 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 751660) = 708588 * k + 375830 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 375830) = 354294 * k + 187915 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 187915) = 531441 * k + 281873 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_17523 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (17523 + 32768 * k)) = 1594323 * k + 852626 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (17523 + 32768 * k)) - 1) = 1594323 * k + 852626 := by
  constructor
  · have arg_eq : 2098 + 2304 * (17523 + 32768 * k) = 75497472 * k + 40375090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 40375090) = 37748736 * k + 20187545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 20187545) = 56623104 * k + 30281318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 30281318) = 28311552 * k + 15140659 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 15140659) = 42467328 * k + 22710989 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 22710989) = 63700992 * k + 34066484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 34066484) = 31850496 * k + 17033242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 17033242) = 15925248 * k + 8516621 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8516621) = 23887872 * k + 12774932 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 12774932) = 11943936 * k + 6387466 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6387466) = 5971968 * k + 3193733 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5971968 * k + 3193733) = 8957952 * k + 4790600 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 4790600) = 4478976 * k + 2395300 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2395300) = 2239488 * k + 1197650 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1197650) = 1119744 * k + 598825 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1119744 * k + 598825) = 1679616 * k + 898238 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 898238) = 839808 * k + 449119 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (839808 * k + 449119) = 1259712 * k + 673679 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 673679) = 1889568 * k + 1010519 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1010519) = 2834352 * k + 1515779 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1515779) = 4251528 * k + 2273669 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2273669) = 6377292 * k + 3410504 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3410504) = 3188646 * k + 1705252 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1705252) = 1594323 * k + 852626 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (17523 + 32768 * k)) - 1 = 679477248 * k + 363375809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 363375809) = 1019215872 * k + 545063714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 545063714) = 509607936 * k + 272531857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 272531857) = 764411904 * k + 408797786 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 408797786) = 382205952 * k + 204398893 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 204398893) = 573308928 * k + 306598340 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 306598340) = 286654464 * k + 153299170 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 153299170) = 143327232 * k + 76649585 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 76649585) = 214990848 * k + 114974378 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 114974378) = 107495424 * k + 57487189 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 57487189) = 161243136 * k + 86230784 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 86230784) = 80621568 * k + 43115392 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 43115392) = 40310784 * k + 21557696 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 21557696) = 20155392 * k + 10778848 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 10778848) = 10077696 * k + 5389424 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5389424) = 5038848 * k + 2694712 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2694712) = 2519424 * k + 1347356 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1347356) = 1259712 * k + 673678 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 673678) = 629856 * k + 336839 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (629856 * k + 336839) = 944784 * k + 505259 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 505259) = 1417176 * k + 757889 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 757889) = 2125764 * k + 1136834 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1136834) = 1062882 * k + 568417 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 568417) = 1594323 * k + 852626 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_17886 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (17886 + 32768 * k)) = 4782969 * k + 2610857 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (17886 + 32768 * k)) - 1) = 4782969 * k + 2610857 := by
  constructor
  · have arg_eq : 2098 + 2304 * (17886 + 32768 * k) = 75497472 * k + 41211442 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 41211442) = 37748736 * k + 20605721 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 20605721) = 56623104 * k + 30908582 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 30908582) = 28311552 * k + 15454291 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 15454291) = 42467328 * k + 23181437 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 23181437) = 63700992 * k + 34772156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 34772156) = 31850496 * k + 17386078 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 17386078) = 15925248 * k + 8693039 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 8693039) = 23887872 * k + 13039559 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 13039559) = 35831808 * k + 19559339 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 19559339) = 53747712 * k + 29339009 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 29339009) = 80621568 * k + 44008514 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 44008514) = 40310784 * k + 22004257 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 22004257) = 60466176 * k + 33006386 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 33006386) = 30233088 * k + 16503193 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 16503193) = 45349632 * k + 24754790 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 24754790) = 22674816 * k + 12377395 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 12377395) = 34012224 * k + 18566093 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 18566093) = 51018336 * k + 27849140 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 27849140) = 25509168 * k + 13924570 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 13924570) = 12754584 * k + 6962285 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6962285) = 19131876 * k + 10443428 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 10443428) = 9565938 * k + 5221714 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 5221714) = 4782969 * k + 2610857 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (17886 + 32768 * k)) - 1 = 679477248 * k + 370902977 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 370902977) = 1019215872 * k + 556354466 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 556354466) = 509607936 * k + 278177233 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 278177233) = 764411904 * k + 417265850 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 417265850) = 382205952 * k + 208632925 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 208632925) = 573308928 * k + 312949388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 312949388) = 286654464 * k + 156474694 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 156474694) = 143327232 * k + 78237347 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 78237347) = 214990848 * k + 117356021 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 117356021) = 322486272 * k + 176034032 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 176034032) = 161243136 * k + 88017016 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 88017016) = 80621568 * k + 44008508 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 44008508) = 40310784 * k + 22004254 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 22004254) = 20155392 * k + 11002127 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 11002127) = 30233088 * k + 16503191 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 16503191) = 45349632 * k + 24754787 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 24754787) = 68024448 * k + 37132181 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 37132181) = 102036672 * k + 55698272 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 55698272) = 51018336 * k + 27849136 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 27849136) = 25509168 * k + 13924568 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 13924568) = 12754584 * k + 6962284 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 6962284) = 6377292 * k + 3481142 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 3481142) = 3188646 * k + 1740571 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 1740571) = 4782969 * k + 2610857 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_18889 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (18889 + 32768 * k)) = 43046721 * k + 24815342 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (18889 + 32768 * k)) - 1) = 43046721 * k + 24815342 := by
  constructor
  · have arg_eq : 2098 + 2304 * (18889 + 32768 * k) = 75497472 * k + 43522354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 43522354) = 37748736 * k + 21761177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 21761177) = 56623104 * k + 32641766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 32641766) = 28311552 * k + 16320883 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 16320883) = 42467328 * k + 24481325 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 24481325) = 63700992 * k + 36721988 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 36721988) = 31850496 * k + 18360994 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 18360994) = 15925248 * k + 9180497 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 9180497) = 23887872 * k + 13770746 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 13770746) = 11943936 * k + 6885373 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 6885373) = 17915904 * k + 10328060 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 10328060) = 8957952 * k + 5164030 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5164030) = 4478976 * k + 2582015 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 2582015) = 6718464 * k + 3873023 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3873023) = 10077696 * k + 5809535 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 5809535) = 15116544 * k + 8714303 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 8714303) = 22674816 * k + 13071455 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 13071455) = 34012224 * k + 19607183 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 19607183) = 51018336 * k + 29410775 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 29410775) = 76527504 * k + 44116163 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 44116163) = 114791256 * k + 66174245 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (114791256 * k + 66174245) = 172186884 * k + 99261368 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (172186884 * k + 99261368) = 86093442 * k + 49630684 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (86093442 * k + 49630684) = 43046721 * k + 24815342 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (18889 + 32768 * k)) - 1 = 679477248 * k + 391701185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 391701185) = 1019215872 * k + 587551778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 587551778) = 509607936 * k + 293775889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 293775889) = 764411904 * k + 440663834 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 440663834) = 382205952 * k + 220331917 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 220331917) = 573308928 * k + 330497876 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 330497876) = 286654464 * k + 165248938 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 165248938) = 143327232 * k + 82624469 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 82624469) = 214990848 * k + 123936704 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 123936704) = 107495424 * k + 61968352 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 61968352) = 53747712 * k + 30984176 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 30984176) = 26873856 * k + 15492088 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 15492088) = 13436928 * k + 7746044 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 7746044) = 6718464 * k + 3873022 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 3873022) = 3359232 * k + 1936511 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 1936511) = 5038848 * k + 2904767 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 2904767) = 7558272 * k + 4357151 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 4357151) = 11337408 * k + 6535727 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 6535727) = 17006112 * k + 9803591 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 9803591) = 25509168 * k + 14705387 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 14705387) = 38263752 * k + 22058081 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 22058081) = 57395628 * k + 33087122 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 33087122) = 28697814 * k + 16543561 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 16543561) = 43046721 * k + 24815342 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard15
