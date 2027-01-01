import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, B: new classes mod 32768

lean-e, 2026-12-16. Shard B of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21B

open CollatzConjecture.QBDirectMeeting

theorem meet21_3981 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (3981 + 32768 * k)) = 531441 * k + 64568 ∧
    shortcutStep^[21] (9 * (82 + 576 * (3981 + 32768 * k)) - 1) = 531441 * k + 64568 := by
  constructor
  · have arg_eq : 82 + 576 * (3981 + 32768 * k) = 18874368 * k + 2293138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2293138) = 9437184 * k + 1146569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1146569) = 14155776 * k + 1719854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1719854) = 7077888 * k + 859927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 859927) = 10616832 * k + 1289891 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1289891) = 15925248 * k + 1934837 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1934837) = 23887872 * k + 2902256 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2902256) = 11943936 * k + 1451128 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1451128) = 5971968 * k + 725564 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 725564) = 2985984 * k + 362782 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 362782) = 1492992 * k + 181391 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 181391) = 2239488 * k + 272087 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 272087) = 3359232 * k + 408131 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 408131) = 5038848 * k + 612197 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 612197) = 7558272 * k + 918296 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 918296) = 3779136 * k + 459148 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 459148) = 1889568 * k + 229574 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 229574) = 944784 * k + 114787 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 114787) = 1417176 * k + 172181 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 172181) = 2125764 * k + 258272 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 258272) = 1062882 * k + 129136 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 129136) = 531441 * k + 64568 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (3981 + 32768 * k)) - 1 = 169869312 * k + 20638241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 20638241) = 254803968 * k + 30957362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 30957362) = 127401984 * k + 15478681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 15478681) = 191102976 * k + 23218022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 23218022) = 95551488 * k + 11609011 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 11609011) = 143327232 * k + 17413517 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 17413517) = 214990848 * k + 26120276 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 26120276) = 107495424 * k + 13060138 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 13060138) = 53747712 * k + 6530069 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 6530069) = 80621568 * k + 9795104 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 9795104) = 40310784 * k + 4897552 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 4897552) = 20155392 * k + 2448776 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 2448776) = 10077696 * k + 1224388 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1224388) = 5038848 * k + 612194 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 612194) = 2519424 * k + 306097 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 306097) = 3779136 * k + 459146 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 459146) = 1889568 * k + 229573 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 229573) = 2834352 * k + 344360 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 344360) = 1417176 * k + 172180 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 172180) = 708588 * k + 86090 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 86090) = 354294 * k + 43045 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 43045) = 531441 * k + 64568 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4059 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (4059 + 32768 * k)) = 1594323 * k + 197498 ∧
    shortcutStep^[21] (9 * (82 + 576 * (4059 + 32768 * k)) - 1) = 1594323 * k + 197498 := by
  constructor
  · have arg_eq : 82 + 576 * (4059 + 32768 * k) = 18874368 * k + 2338066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2338066) = 9437184 * k + 1169033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1169033) = 14155776 * k + 1753550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 1753550) = 7077888 * k + 876775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 876775) = 10616832 * k + 1315163 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1315163) = 15925248 * k + 1972745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 1972745) = 23887872 * k + 2959118 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 2959118) = 11943936 * k + 1479559 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1479559) = 17915904 * k + 2219339 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 2219339) = 26873856 * k + 3329009 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 3329009) = 40310784 * k + 4993514 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 4993514) = 20155392 * k + 2496757 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 2496757) = 30233088 * k + 3745136 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 3745136) = 15116544 * k + 1872568 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1872568) = 7558272 * k + 936284 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 936284) = 3779136 * k + 468142 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 468142) = 1889568 * k + 234071 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 234071) = 2834352 * k + 351107 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 351107) = 4251528 * k + 526661 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 526661) = 6377292 * k + 789992 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 789992) = 3188646 * k + 394996 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 394996) = 1594323 * k + 197498 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (4059 + 32768 * k)) - 1 = 169869312 * k + 21042593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 21042593) = 254803968 * k + 31563890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 31563890) = 127401984 * k + 15781945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 15781945) = 191102976 * k + 23672918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 23672918) = 95551488 * k + 11836459 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 11836459) = 143327232 * k + 17754689 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 17754689) = 214990848 * k + 26632034 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 26632034) = 107495424 * k + 13316017 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 13316017) = 161243136 * k + 19974026 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 19974026) = 80621568 * k + 9987013 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 9987013) = 120932352 * k + 14980520 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 14980520) = 60466176 * k + 7490260 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 7490260) = 30233088 * k + 3745130 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 3745130) = 15116544 * k + 1872565 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 1872565) = 22674816 * k + 2808848 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 2808848) = 11337408 * k + 1404424 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1404424) = 5668704 * k + 702212 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 702212) = 2834352 * k + 351106 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 351106) = 1417176 * k + 175553 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 175553) = 2125764 * k + 263330 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 263330) = 1062882 * k + 131665 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 131665) = 1594323 * k + 197498 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_4953 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (4953 + 32768 * k)) = 14348907 * k + 2168957 ∧
    shortcutStep^[21] (9 * (82 + 576 * (4953 + 32768 * k)) - 1) = 14348907 * k + 2168957 := by
  constructor
  · have arg_eq : 82 + 576 * (4953 + 32768 * k) = 18874368 * k + 2853010 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2853010) = 9437184 * k + 1426505 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1426505) = 14155776 * k + 2139758 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2139758) = 7077888 * k + 1069879 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1069879) = 10616832 * k + 1604819 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1604819) = 15925248 * k + 2407229 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2407229) = 23887872 * k + 3610844 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3610844) = 11943936 * k + 1805422 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1805422) = 5971968 * k + 902711 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 902711) = 8957952 * k + 1354067 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1354067) = 13436928 * k + 2031101 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2031101) = 20155392 * k + 3046652 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3046652) = 10077696 * k + 1523326 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1523326) = 5038848 * k + 761663 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 761663) = 7558272 * k + 1142495 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1142495) = 11337408 * k + 1713743 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1713743) = 17006112 * k + 2570615 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 2570615) = 25509168 * k + 3855923 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 3855923) = 38263752 * k + 5783885 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 5783885) = 57395628 * k + 8675828 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (57395628 * k + 8675828) = 28697814 * k + 4337914 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (28697814 * k + 4337914) = 14348907 * k + 2168957 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (4953 + 32768 * k)) - 1 = 169869312 * k + 25677089 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 25677089) = 254803968 * k + 38515634 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 38515634) = 127401984 * k + 19257817 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 19257817) = 191102976 * k + 28886726 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 28886726) = 95551488 * k + 14443363 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 14443363) = 143327232 * k + 21665045 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 21665045) = 214990848 * k + 32497568 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 32497568) = 107495424 * k + 16248784 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 16248784) = 53747712 * k + 8124392 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 8124392) = 26873856 * k + 4062196 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4062196) = 13436928 * k + 2031098 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2031098) = 6718464 * k + 1015549 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1015549) = 10077696 * k + 1523324 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1523324) = 5038848 * k + 761662 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 761662) = 2519424 * k + 380831 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 380831) = 3779136 * k + 571247 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 571247) = 5668704 * k + 856871 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 856871) = 8503056 * k + 1285307 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1285307) = 12754584 * k + 1927961 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 1927961) = 19131876 * k + 2891942 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 2891942) = 9565938 * k + 1445971 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1445971) = 14348907 * k + 2168957 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5097 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5097 + 32768 * k)) = 4782969 * k + 744005 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5097 + 32768 * k)) - 1) = 4782969 * k + 744005 := by
  constructor
  · have arg_eq : 82 + 576 * (5097 + 32768 * k) = 18874368 * k + 2935954 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 2935954) = 9437184 * k + 1467977 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1467977) = 14155776 * k + 2201966 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2201966) = 7077888 * k + 1100983 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1100983) = 10616832 * k + 1651475 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1651475) = 15925248 * k + 2477213 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2477213) = 23887872 * k + 3715820 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3715820) = 11943936 * k + 1857910 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1857910) = 5971968 * k + 928955 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 928955) = 8957952 * k + 1393433 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1393433) = 13436928 * k + 2090150 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2090150) = 6718464 * k + 1045075 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1045075) = 10077696 * k + 1567613 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1567613) = 15116544 * k + 2351420 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2351420) = 7558272 * k + 1175710 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1175710) = 3779136 * k + 587855 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 587855) = 5668704 * k + 881783 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 881783) = 8503056 * k + 1322675 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1322675) = 12754584 * k + 1984013 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 1984013) = 19131876 * k + 2976020 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 2976020) = 9565938 * k + 1488010 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1488010) = 4782969 * k + 744005 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5097 + 32768 * k)) - 1 = 169869312 * k + 26423585 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 26423585) = 254803968 * k + 39635378 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 39635378) = 127401984 * k + 19817689 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 19817689) = 191102976 * k + 29726534 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 29726534) = 95551488 * k + 14863267 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 14863267) = 143327232 * k + 22294901 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 22294901) = 214990848 * k + 33442352 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 33442352) = 107495424 * k + 16721176 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 16721176) = 53747712 * k + 8360588 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 8360588) = 26873856 * k + 4180294 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4180294) = 13436928 * k + 2090147 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2090147) = 20155392 * k + 3135221 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3135221) = 30233088 * k + 4702832 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 4702832) = 15116544 * k + 2351416 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2351416) = 7558272 * k + 1175708 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1175708) = 3779136 * k + 587854 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 587854) = 1889568 * k + 293927 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 293927) = 2834352 * k + 440891 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 440891) = 4251528 * k + 661337 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 661337) = 6377292 * k + 992006 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 992006) = 3188646 * k + 496003 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 496003) = 4782969 * k + 744005 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5278 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5278 + 32768 * k)) = 1594323 * k + 256808 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5278 + 32768 * k)) - 1) = 1594323 * k + 256808 := by
  constructor
  · have arg_eq : 82 + 576 * (5278 + 32768 * k) = 18874368 * k + 3040210 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3040210) = 9437184 * k + 1520105 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1520105) = 14155776 * k + 2280158 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2280158) = 7077888 * k + 1140079 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1140079) = 10616832 * k + 1710119 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1710119) = 15925248 * k + 2565179 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2565179) = 23887872 * k + 3847769 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3847769) = 35831808 * k + 5771654 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 5771654) = 17915904 * k + 2885827 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 2885827) = 26873856 * k + 4328741 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4328741) = 40310784 * k + 6493112 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 6493112) = 20155392 * k + 3246556 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3246556) = 10077696 * k + 1623278 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1623278) = 5038848 * k + 811639 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 811639) = 7558272 * k + 1217459 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1217459) = 11337408 * k + 1826189 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1826189) = 17006112 * k + 2739284 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 2739284) = 8503056 * k + 1369642 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1369642) = 4251528 * k + 684821 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 684821) = 6377292 * k + 1027232 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1027232) = 3188646 * k + 513616 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 513616) = 1594323 * k + 256808 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5278 + 32768 * k)) - 1 = 169869312 * k + 27361889 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 27361889) = 254803968 * k + 41042834 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 41042834) = 127401984 * k + 20521417 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 20521417) = 191102976 * k + 30782126 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 30782126) = 95551488 * k + 15391063 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 15391063) = 143327232 * k + 23086595 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 23086595) = 214990848 * k + 34629893 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 34629893) = 322486272 * k + 51944840 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 51944840) = 161243136 * k + 25972420 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 25972420) = 80621568 * k + 12986210 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 12986210) = 40310784 * k + 6493105 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 6493105) = 60466176 * k + 9739658 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 9739658) = 30233088 * k + 4869829 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 4869829) = 45349632 * k + 7304744 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 7304744) = 22674816 * k + 3652372 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 3652372) = 11337408 * k + 1826186 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1826186) = 5668704 * k + 913093 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 913093) = 8503056 * k + 1369640 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1369640) = 4251528 * k + 684820 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 684820) = 2125764 * k + 342410 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 342410) = 1062882 * k + 171205 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 171205) = 1594323 * k + 256808 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5385 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5385 + 32768 * k)) = 4782969 * k + 786044 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5385 + 32768 * k)) - 1) = 4782969 * k + 786044 := by
  constructor
  · have arg_eq : 82 + 576 * (5385 + 32768 * k) = 18874368 * k + 3101842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3101842) = 9437184 * k + 1550921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1550921) = 14155776 * k + 2326382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2326382) = 7077888 * k + 1163191 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1163191) = 10616832 * k + 1744787 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1744787) = 15925248 * k + 2617181 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2617181) = 23887872 * k + 3925772 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3925772) = 11943936 * k + 1962886 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1962886) = 5971968 * k + 981443 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 981443) = 8957952 * k + 1472165 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1472165) = 13436928 * k + 2208248 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2208248) = 6718464 * k + 1104124 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1104124) = 3359232 * k + 552062 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 552062) = 1679616 * k + 276031 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 276031) = 2519424 * k + 414047 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 414047) = 3779136 * k + 621071 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 621071) = 5668704 * k + 931607 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 931607) = 8503056 * k + 1397411 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1397411) = 12754584 * k + 2096117 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 2096117) = 19131876 * k + 3144176 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 3144176) = 9565938 * k + 1572088 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 1572088) = 4782969 * k + 786044 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5385 + 32768 * k)) - 1 = 169869312 * k + 27916577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 27916577) = 254803968 * k + 41874866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 41874866) = 127401984 * k + 20937433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 20937433) = 191102976 * k + 31406150 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 31406150) = 95551488 * k + 15703075 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 15703075) = 143327232 * k + 23554613 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 23554613) = 214990848 * k + 35331920 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 35331920) = 107495424 * k + 17665960 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 17665960) = 53747712 * k + 8832980 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 8832980) = 26873856 * k + 4416490 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4416490) = 13436928 * k + 2208245 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2208245) = 20155392 * k + 3312368 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3312368) = 10077696 * k + 1656184 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1656184) = 5038848 * k + 828092 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 828092) = 2519424 * k + 414046 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 414046) = 1259712 * k + 207023 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 207023) = 1889568 * k + 310535 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 310535) = 2834352 * k + 465803 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 465803) = 4251528 * k + 698705 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 698705) = 6377292 * k + 1048058 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1048058) = 3188646 * k + 524029 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 524029) = 4782969 * k + 786044 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5466 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5466 + 32768 * k)) = 531441 * k + 88652 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5466 + 32768 * k)) - 1) = 531441 * k + 88652 := by
  constructor
  · have arg_eq : 82 + 576 * (5466 + 32768 * k) = 18874368 * k + 3148498 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3148498) = 9437184 * k + 1574249 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1574249) = 14155776 * k + 2361374 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2361374) = 7077888 * k + 1180687 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1180687) = 10616832 * k + 1771031 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1771031) = 15925248 * k + 2656547 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2656547) = 23887872 * k + 3984821 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3984821) = 35831808 * k + 5977232 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 5977232) = 17915904 * k + 2988616 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 2988616) = 8957952 * k + 1494308 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1494308) = 4478976 * k + 747154 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 747154) = 2239488 * k + 373577 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 373577) = 3359232 * k + 560366 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 560366) = 1679616 * k + 280183 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 280183) = 2519424 * k + 420275 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 420275) = 3779136 * k + 630413 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 630413) = 5668704 * k + 945620 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 945620) = 2834352 * k + 472810 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 472810) = 1417176 * k + 236405 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 236405) = 2125764 * k + 354608 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 354608) = 1062882 * k + 177304 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 177304) = 531441 * k + 88652 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5466 + 32768 * k)) - 1 = 169869312 * k + 28336481 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 28336481) = 254803968 * k + 42504722 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 42504722) = 127401984 * k + 21252361 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 21252361) = 191102976 * k + 31878542 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 31878542) = 95551488 * k + 15939271 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 15939271) = 143327232 * k + 23908907 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 23908907) = 214990848 * k + 35863361 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 35863361) = 322486272 * k + 53795042 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 53795042) = 161243136 * k + 26897521 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 26897521) = 241864704 * k + 40346282 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 40346282) = 120932352 * k + 20173141 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 20173141) = 181398528 * k + 30259712 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 30259712) = 90699264 * k + 15129856 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 15129856) = 45349632 * k + 7564928 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 7564928) = 22674816 * k + 3782464 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 3782464) = 11337408 * k + 1891232 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1891232) = 5668704 * k + 945616 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 945616) = 2834352 * k + 472808 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 472808) = 1417176 * k + 236404 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 236404) = 708588 * k + 118202 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 118202) = 354294 * k + 59101 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 59101) = 531441 * k + 88652 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5475 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5475 + 32768 * k)) = 1594323 * k + 266393 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5475 + 32768 * k)) - 1) = 1594323 * k + 266393 := by
  constructor
  · have arg_eq : 82 + 576 * (5475 + 32768 * k) = 18874368 * k + 3153682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3153682) = 9437184 * k + 1576841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1576841) = 14155776 * k + 2365262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2365262) = 7077888 * k + 1182631 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1182631) = 10616832 * k + 1773947 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1773947) = 15925248 * k + 2660921 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2660921) = 23887872 * k + 3991382 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 3991382) = 11943936 * k + 1995691 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 1995691) = 17915904 * k + 2993537 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 2993537) = 26873856 * k + 4490306 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4490306) = 13436928 * k + 2245153 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2245153) = 20155392 * k + 3367730 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3367730) = 10077696 * k + 1683865 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1683865) = 15116544 * k + 2525798 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2525798) = 7558272 * k + 1262899 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1262899) = 11337408 * k + 1894349 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1894349) = 17006112 * k + 2841524 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 2841524) = 8503056 * k + 1420762 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1420762) = 4251528 * k + 710381 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 710381) = 6377292 * k + 1065572 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1065572) = 3188646 * k + 532786 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 532786) = 1594323 * k + 266393 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5475 + 32768 * k)) - 1 = 169869312 * k + 28383137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 28383137) = 254803968 * k + 42574706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 42574706) = 127401984 * k + 21287353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 21287353) = 191102976 * k + 31931030 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 31931030) = 95551488 * k + 15965515 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 15965515) = 143327232 * k + 23948273 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 23948273) = 214990848 * k + 35922410 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 35922410) = 107495424 * k + 17961205 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 17961205) = 161243136 * k + 26941808 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 26941808) = 80621568 * k + 13470904 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 13470904) = 40310784 * k + 6735452 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 6735452) = 20155392 * k + 3367726 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3367726) = 10077696 * k + 1683863 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1683863) = 15116544 * k + 2525795 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2525795) = 22674816 * k + 3788693 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 3788693) = 34012224 * k + 5683040 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 5683040) = 17006112 * k + 2841520 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 2841520) = 8503056 * k + 1420760 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1420760) = 4251528 * k + 710380 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 710380) = 2125764 * k + 355190 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 355190) = 1062882 * k + 177595 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 177595) = 1594323 * k + 266393 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5731 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (5731 + 32768 * k)) = 1594323 * k + 278849 ∧
    shortcutStep^[21] (9 * (82 + 576 * (5731 + 32768 * k)) - 1) = 1594323 * k + 278849 := by
  constructor
  · have arg_eq : 82 + 576 * (5731 + 32768 * k) = 18874368 * k + 3301138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3301138) = 9437184 * k + 1650569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1650569) = 14155776 * k + 2475854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2475854) = 7077888 * k + 1237927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1237927) = 10616832 * k + 1856891 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 1856891) = 15925248 * k + 2785337 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 2785337) = 23887872 * k + 4178006 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 4178006) = 11943936 * k + 2089003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 2089003) = 17915904 * k + 3133505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 3133505) = 26873856 * k + 4700258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 4700258) = 13436928 * k + 2350129 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2350129) = 20155392 * k + 3525194 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3525194) = 10077696 * k + 1762597 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1762597) = 15116544 * k + 2643896 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2643896) = 7558272 * k + 1321948 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1321948) = 3779136 * k + 660974 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 660974) = 1889568 * k + 330487 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 330487) = 2834352 * k + 495731 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 495731) = 4251528 * k + 743597 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 743597) = 6377292 * k + 1115396 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1115396) = 3188646 * k + 557698 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 557698) = 1594323 * k + 278849 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (5731 + 32768 * k)) - 1 = 169869312 * k + 29710241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 29710241) = 254803968 * k + 44565362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 44565362) = 127401984 * k + 22282681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 22282681) = 191102976 * k + 33424022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 33424022) = 95551488 * k + 16712011 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 16712011) = 143327232 * k + 25068017 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 25068017) = 214990848 * k + 37602026 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 37602026) = 107495424 * k + 18801013 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 18801013) = 161243136 * k + 28201520 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 28201520) = 80621568 * k + 14100760 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 14100760) = 40310784 * k + 7050380 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 7050380) = 20155392 * k + 3525190 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3525190) = 10077696 * k + 1762595 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1762595) = 15116544 * k + 2643893 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2643893) = 22674816 * k + 3965840 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 3965840) = 11337408 * k + 1982920 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 1982920) = 5668704 * k + 991460 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 991460) = 2834352 * k + 495730 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 495730) = 1417176 * k + 247865 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 247865) = 2125764 * k + 371798 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 371798) = 1062882 * k + 185899 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 185899) = 1594323 * k + 278849 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6345 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (6345 + 32768 * k)) = 531441 * k + 102908 ∧
    shortcutStep^[21] (9 * (82 + 576 * (6345 + 32768 * k)) - 1) = 531441 * k + 102908 := by
  constructor
  · have arg_eq : 82 + 576 * (6345 + 32768 * k) = 18874368 * k + 3654802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3654802) = 9437184 * k + 1827401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1827401) = 14155776 * k + 2741102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2741102) = 7077888 * k + 1370551 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1370551) = 10616832 * k + 2055827 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2055827) = 15925248 * k + 3083741 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3083741) = 23887872 * k + 4625612 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 4625612) = 11943936 * k + 2312806 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 2312806) = 5971968 * k + 1156403 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1156403) = 8957952 * k + 1734605 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1734605) = 13436928 * k + 2601908 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2601908) = 6718464 * k + 1300954 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1300954) = 3359232 * k + 650477 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 650477) = 5038848 * k + 975716 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 975716) = 2519424 * k + 487858 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 487858) = 1259712 * k + 243929 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 243929) = 1889568 * k + 365894 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 365894) = 944784 * k + 182947 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 182947) = 1417176 * k + 274421 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 274421) = 2125764 * k + 411632 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 411632) = 1062882 * k + 205816 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 205816) = 531441 * k + 102908 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (6345 + 32768 * k)) - 1 = 169869312 * k + 32893217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 32893217) = 254803968 * k + 49339826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 49339826) = 127401984 * k + 24669913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 24669913) = 191102976 * k + 37004870 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 37004870) = 95551488 * k + 18502435 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 18502435) = 143327232 * k + 27753653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 27753653) = 214990848 * k + 41630480 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 41630480) = 107495424 * k + 20815240 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 20815240) = 53747712 * k + 10407620 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 10407620) = 26873856 * k + 5203810 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 5203810) = 13436928 * k + 2601905 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2601905) = 20155392 * k + 3902858 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 3902858) = 10077696 * k + 1951429 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 1951429) = 15116544 * k + 2927144 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 2927144) = 7558272 * k + 1463572 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1463572) = 3779136 * k + 731786 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 731786) = 1889568 * k + 365893 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 365893) = 2834352 * k + 548840 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 548840) = 1417176 * k + 274420 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 274420) = 708588 * k + 137210 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 137210) = 354294 * k + 68605 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 68605) = 531441 * k + 102908 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6547 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (6547 + 32768 * k)) = 531441 * k + 106184 ∧
    shortcutStep^[21] (9 * (82 + 576 * (6547 + 32768 * k)) - 1) = 531441 * k + 106184 := by
  constructor
  · have arg_eq : 82 + 576 * (6547 + 32768 * k) = 18874368 * k + 3771154 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3771154) = 9437184 * k + 1885577 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1885577) = 14155776 * k + 2828366 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2828366) = 7077888 * k + 1414183 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1414183) = 10616832 * k + 2121275 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2121275) = 15925248 * k + 3181913 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3181913) = 23887872 * k + 4772870 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 4772870) = 11943936 * k + 2386435 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 2386435) = 17915904 * k + 3579653 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 3579653) = 26873856 * k + 5369480 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 5369480) = 13436928 * k + 2684740 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2684740) = 6718464 * k + 1342370 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1342370) = 3359232 * k + 671185 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 671185) = 5038848 * k + 1006778 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1006778) = 2519424 * k + 503389 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 503389) = 3779136 * k + 755084 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 755084) = 1889568 * k + 377542 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 377542) = 944784 * k + 188771 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 188771) = 1417176 * k + 283157 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 283157) = 2125764 * k + 424736 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 424736) = 1062882 * k + 212368 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 212368) = 531441 * k + 106184 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (6547 + 32768 * k)) - 1 = 169869312 * k + 33940385 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 33940385) = 254803968 * k + 50910578 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 50910578) = 127401984 * k + 25455289 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 25455289) = 191102976 * k + 38182934 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 38182934) = 95551488 * k + 19091467 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 19091467) = 143327232 * k + 28637201 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 28637201) = 214990848 * k + 42955802 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 42955802) = 107495424 * k + 21477901 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 21477901) = 161243136 * k + 32216852 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 32216852) = 80621568 * k + 16108426 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 16108426) = 40310784 * k + 8054213 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 8054213) = 60466176 * k + 12081320 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 12081320) = 30233088 * k + 6040660 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 6040660) = 15116544 * k + 3020330 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3020330) = 7558272 * k + 1510165 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1510165) = 11337408 * k + 2265248 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2265248) = 5668704 * k + 1132624 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1132624) = 2834352 * k + 566312 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 566312) = 1417176 * k + 283156 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 283156) = 708588 * k + 141578 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 141578) = 354294 * k + 70789 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 70789) = 531441 * k + 106184 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6602 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (6602 + 32768 * k)) = 1594323 * k + 321227 ∧
    shortcutStep^[21] (9 * (82 + 576 * (6602 + 32768 * k)) - 1) = 1594323 * k + 321227 := by
  constructor
  · have arg_eq : 82 + 576 * (6602 + 32768 * k) = 18874368 * k + 3802834 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3802834) = 9437184 * k + 1901417 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1901417) = 14155776 * k + 2852126 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2852126) = 7077888 * k + 1426063 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1426063) = 10616832 * k + 2139095 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2139095) = 15925248 * k + 3208643 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3208643) = 23887872 * k + 4812965 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 4812965) = 35831808 * k + 7219448 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 7219448) = 17915904 * k + 3609724 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 3609724) = 8957952 * k + 1804862 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 1804862) = 4478976 * k + 902431 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 902431) = 6718464 * k + 1353647 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1353647) = 10077696 * k + 2030471 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2030471) = 15116544 * k + 3045707 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3045707) = 22674816 * k + 4568561 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 4568561) = 34012224 * k + 6852842 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 6852842) = 17006112 * k + 3426421 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 3426421) = 25509168 * k + 5139632 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 5139632) = 12754584 * k + 2569816 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 2569816) = 6377292 * k + 1284908 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1284908) = 3188646 * k + 642454 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 642454) = 1594323 * k + 321227 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (6602 + 32768 * k)) - 1 = 169869312 * k + 34225505 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 34225505) = 254803968 * k + 51338258 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 51338258) = 127401984 * k + 25669129 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 25669129) = 191102976 * k + 38503694 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 38503694) = 95551488 * k + 19251847 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 19251847) = 143327232 * k + 28877771 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 28877771) = 214990848 * k + 43316657 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 43316657) = 322486272 * k + 64974986 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 64974986) = 161243136 * k + 32487493 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 32487493) = 241864704 * k + 48731240 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 48731240) = 120932352 * k + 24365620 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 24365620) = 60466176 * k + 12182810 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 12182810) = 30233088 * k + 6091405 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 6091405) = 45349632 * k + 9137108 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 9137108) = 22674816 * k + 4568554 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 4568554) = 11337408 * k + 2284277 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2284277) = 17006112 * k + 3426416 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 3426416) = 8503056 * k + 1713208 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1713208) = 4251528 * k + 856604 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 856604) = 2125764 * k + 428302 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 428302) = 1062882 * k + 214151 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 214151) = 1594323 * k + 321227 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6909 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (6909 + 32768 * k)) = 177147 * k + 37352 ∧
    shortcutStep^[21] (9 * (82 + 576 * (6909 + 32768 * k)) - 1) = 177147 * k + 37352 := by
  constructor
  · have arg_eq : 82 + 576 * (6909 + 32768 * k) = 18874368 * k + 3979666 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 3979666) = 9437184 * k + 1989833 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 1989833) = 14155776 * k + 2984750 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 2984750) = 7077888 * k + 1492375 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1492375) = 10616832 * k + 2238563 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2238563) = 15925248 * k + 3357845 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3357845) = 23887872 * k + 5036768 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 5036768) = 11943936 * k + 2518384 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 2518384) = 5971968 * k + 1259192 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1259192) = 2985984 * k + 629596 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 629596) = 1492992 * k + 314798 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 314798) = 746496 * k + 157399 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (746496 * k + 157399) = 1119744 * k + 236099 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 236099) = 1679616 * k + 354149 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 354149) = 2519424 * k + 531224 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 531224) = 1259712 * k + 265612 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 265612) = 629856 * k + 132806 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 132806) = 314928 * k + 66403 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 66403) = 472392 * k + 99605 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 99605) = 708588 * k + 149408 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 149408) = 354294 * k + 74704 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 74704) = 177147 * k + 37352 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (6909 + 32768 * k)) - 1 = 169869312 * k + 35816993 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 35816993) = 254803968 * k + 53725490 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 53725490) = 127401984 * k + 26862745 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 26862745) = 191102976 * k + 40294118 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 40294118) = 95551488 * k + 20147059 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 20147059) = 143327232 * k + 30220589 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 30220589) = 214990848 * k + 45330884 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 45330884) = 107495424 * k + 22665442 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 22665442) = 53747712 * k + 11332721 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 11332721) = 80621568 * k + 16999082 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 16999082) = 40310784 * k + 8499541 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 8499541) = 60466176 * k + 12749312 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 12749312) = 30233088 * k + 6374656 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 6374656) = 15116544 * k + 3187328 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3187328) = 7558272 * k + 1593664 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1593664) = 3779136 * k + 796832 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 796832) = 1889568 * k + 398416 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 398416) = 944784 * k + 199208 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 199208) = 472392 * k + 99604 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 99604) = 236196 * k + 49802 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 49802) = 118098 * k + 24901 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 24901) = 177147 * k + 37352 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6950 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (6950 + 32768 * k)) = 1594323 * k + 338159 ∧
    shortcutStep^[21] (9 * (82 + 576 * (6950 + 32768 * k)) - 1) = 1594323 * k + 338159 := by
  constructor
  · have arg_eq : 82 + 576 * (6950 + 32768 * k) = 18874368 * k + 4003282 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4003282) = 9437184 * k + 2001641 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2001641) = 14155776 * k + 3002462 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3002462) = 7077888 * k + 1501231 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1501231) = 10616832 * k + 2251847 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2251847) = 15925248 * k + 3377771 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3377771) = 23887872 * k + 5066657 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 5066657) = 35831808 * k + 7599986 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 7599986) = 17915904 * k + 3799993 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 3799993) = 26873856 * k + 5699990 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 5699990) = 13436928 * k + 2849995 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 2849995) = 20155392 * k + 4274993 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 4274993) = 30233088 * k + 6412490 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 6412490) = 15116544 * k + 3206245 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3206245) = 22674816 * k + 4809368 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 4809368) = 11337408 * k + 2404684 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2404684) = 5668704 * k + 1202342 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1202342) = 2834352 * k + 601171 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 601171) = 4251528 * k + 901757 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 901757) = 6377292 * k + 1352636 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1352636) = 3188646 * k + 676318 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 676318) = 1594323 * k + 338159 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (6950 + 32768 * k)) - 1 = 169869312 * k + 36029537 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 36029537) = 254803968 * k + 54044306 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 54044306) = 127401984 * k + 27022153 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 27022153) = 191102976 * k + 40533230 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 40533230) = 95551488 * k + 20266615 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 20266615) = 143327232 * k + 30399923 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 30399923) = 214990848 * k + 45599885 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 45599885) = 322486272 * k + 68399828 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 68399828) = 161243136 * k + 34199914 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 34199914) = 80621568 * k + 17099957 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 17099957) = 120932352 * k + 25649936 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 25649936) = 60466176 * k + 12824968 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 12824968) = 30233088 * k + 6412484 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 6412484) = 15116544 * k + 3206242 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3206242) = 7558272 * k + 1603121 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1603121) = 11337408 * k + 2404682 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2404682) = 5668704 * k + 1202341 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1202341) = 8503056 * k + 1803512 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1803512) = 4251528 * k + 901756 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 901756) = 2125764 * k + 450878 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 450878) = 1062882 * k + 225439 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 225439) = 1594323 * k + 338159 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7260 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (7260 + 32768 * k)) = 4782969 * k + 1059725 ∧
    shortcutStep^[21] (9 * (82 + 576 * (7260 + 32768 * k)) - 1) = 4782969 * k + 1059725 := by
  constructor
  · have arg_eq : 82 + 576 * (7260 + 32768 * k) = 18874368 * k + 4181842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4181842) = 9437184 * k + 2090921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2090921) = 14155776 * k + 3136382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3136382) = 7077888 * k + 1568191 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1568191) = 10616832 * k + 2352287 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2352287) = 15925248 * k + 3528431 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3528431) = 23887872 * k + 5292647 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 5292647) = 35831808 * k + 7938971 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 7938971) = 53747712 * k + 11908457 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 11908457) = 80621568 * k + 17862686 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 17862686) = 40310784 * k + 8931343 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 8931343) = 60466176 * k + 13397015 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 13397015) = 90699264 * k + 20095523 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 20095523) = 136048896 * k + 30143285 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 30143285) = 204073344 * k + 45214928 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (204073344 * k + 45214928) = 102036672 * k + 22607464 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (102036672 * k + 22607464) = 51018336 * k + 11303732 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 11303732) = 25509168 * k + 5651866 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 5651866) = 12754584 * k + 2825933 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 2825933) = 19131876 * k + 4238900 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 4238900) = 9565938 * k + 2119450 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 2119450) = 4782969 * k + 1059725 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (7260 + 32768 * k)) - 1 = 169869312 * k + 37636577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 37636577) = 254803968 * k + 56454866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 56454866) = 127401984 * k + 28227433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 28227433) = 191102976 * k + 42341150 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 42341150) = 95551488 * k + 21170575 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 21170575) = 143327232 * k + 31755863 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 31755863) = 214990848 * k + 47633795 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 47633795) = 322486272 * k + 71450693 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 71450693) = 483729408 * k + 107176040 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 107176040) = 241864704 * k + 53588020 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 53588020) = 120932352 * k + 26794010 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 26794010) = 60466176 * k + 13397005 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 13397005) = 90699264 * k + 20095508 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 20095508) = 45349632 * k + 10047754 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 10047754) = 22674816 * k + 5023877 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 5023877) = 34012224 * k + 7535816 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 7535816) = 17006112 * k + 3767908 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 3767908) = 8503056 * k + 1883954 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 1883954) = 4251528 * k + 941977 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 941977) = 6377292 * k + 1412966 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1412966) = 3188646 * k + 706483 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 706483) = 4782969 * k + 1059725 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21B
