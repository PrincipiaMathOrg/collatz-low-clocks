import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, F: new classes mod 32768

lean-e, 2026-12-16. Shard F of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21F

open CollatzConjecture.QBDirectMeeting

theorem meet21_18819 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (18819 + 32768 * k)) = 1594323 * k + 915644 ∧
    shortcutStep^[21] (9 * (82 + 576 * (18819 + 32768 * k)) - 1) = 1594323 * k + 915644 := by
  constructor
  · have arg_eq : 82 + 576 * (18819 + 32768 * k) = 18874368 * k + 10839826 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 10839826) = 9437184 * k + 5419913 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5419913) = 14155776 * k + 8129870 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8129870) = 7077888 * k + 4064935 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4064935) = 10616832 * k + 6097403 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6097403) = 15925248 * k + 9146105 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9146105) = 23887872 * k + 13719158 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 13719158) = 11943936 * k + 6859579 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 6859579) = 17915904 * k + 10289369 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 10289369) = 26873856 * k + 15434054 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15434054) = 13436928 * k + 7717027 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7717027) = 20155392 * k + 11575541 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11575541) = 30233088 * k + 17363312 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 17363312) = 15116544 * k + 8681656 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8681656) = 7558272 * k + 4340828 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4340828) = 3779136 * k + 2170414 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2170414) = 1889568 * k + 1085207 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1085207) = 2834352 * k + 1627811 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1627811) = 4251528 * k + 2441717 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2441717) = 6377292 * k + 3662576 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3662576) = 3188646 * k + 1831288 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1831288) = 1594323 * k + 915644 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (18819 + 32768 * k)) - 1 = 169869312 * k + 97558433 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 97558433) = 254803968 * k + 146337650 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 146337650) = 127401984 * k + 73168825 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 73168825) = 191102976 * k + 109753238 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 109753238) = 95551488 * k + 54876619 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 54876619) = 143327232 * k + 82314929 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 82314929) = 214990848 * k + 123472394 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 123472394) = 107495424 * k + 61736197 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 61736197) = 161243136 * k + 92604296 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 92604296) = 80621568 * k + 46302148 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 46302148) = 40310784 * k + 23151074 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 23151074) = 20155392 * k + 11575537 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11575537) = 30233088 * k + 17363306 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 17363306) = 15116544 * k + 8681653 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 8681653) = 22674816 * k + 13022480 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 13022480) = 11337408 * k + 6511240 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6511240) = 5668704 * k + 3255620 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3255620) = 2834352 * k + 1627810 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1627810) = 1417176 * k + 813905 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 813905) = 2125764 * k + 1220858 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1220858) = 1062882 * k + 610429 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 610429) = 1594323 * k + 915644 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_19241 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (19241 + 32768 * k)) = 531441 * k + 312059 ∧
    shortcutStep^[21] (9 * (82 + 576 * (19241 + 32768 * k)) - 1) = 531441 * k + 312059 := by
  constructor
  · have arg_eq : 82 + 576 * (19241 + 32768 * k) = 18874368 * k + 11082898 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11082898) = 9437184 * k + 5541449 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5541449) = 14155776 * k + 8312174 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8312174) = 7077888 * k + 4156087 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4156087) = 10616832 * k + 6234131 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6234131) = 15925248 * k + 9351197 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9351197) = 23887872 * k + 14026796 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14026796) = 11943936 * k + 7013398 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7013398) = 5971968 * k + 3506699 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3506699) = 8957952 * k + 5260049 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5260049) = 13436928 * k + 7890074 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7890074) = 6718464 * k + 3945037 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 3945037) = 10077696 * k + 5917556 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 5917556) = 5038848 * k + 2958778 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 2958778) = 2519424 * k + 1479389 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1479389) = 3779136 * k + 2219084 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2219084) = 1889568 * k + 1109542 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1109542) = 944784 * k + 554771 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 554771) = 1417176 * k + 832157 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 832157) = 2125764 * k + 1248236 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1248236) = 1062882 * k + 624118 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 624118) = 531441 * k + 312059 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (19241 + 32768 * k)) - 1 = 169869312 * k + 99746081 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 99746081) = 254803968 * k + 149619122 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 149619122) = 127401984 * k + 74809561 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 74809561) = 191102976 * k + 112214342 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 112214342) = 95551488 * k + 56107171 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 56107171) = 143327232 * k + 84160757 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 84160757) = 214990848 * k + 126241136 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 126241136) = 107495424 * k + 63120568 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 63120568) = 53747712 * k + 31560284 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 31560284) = 26873856 * k + 15780142 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 15780142) = 13436928 * k + 7890071 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 7890071) = 20155392 * k + 11835107 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 11835107) = 30233088 * k + 17752661 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 17752661) = 45349632 * k + 26628992 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 26628992) = 22674816 * k + 13314496 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 13314496) = 11337408 * k + 6657248 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6657248) = 5668704 * k + 3328624 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3328624) = 2834352 * k + 1664312 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1664312) = 1417176 * k + 832156 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 832156) = 708588 * k + 416078 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 416078) = 354294 * k + 208039 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 208039) = 531441 * k + 312059 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_19937 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (19937 + 32768 * k)) = 1594323 * k + 970040 ∧
    shortcutStep^[21] (9 * (82 + 576 * (19937 + 32768 * k)) - 1) = 1594323 * k + 970040 := by
  constructor
  · have arg_eq : 82 + 576 * (19937 + 32768 * k) = 18874368 * k + 11483794 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11483794) = 9437184 * k + 5741897 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5741897) = 14155776 * k + 8612846 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8612846) = 7077888 * k + 4306423 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4306423) = 10616832 * k + 6459635 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6459635) = 15925248 * k + 9689453 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9689453) = 23887872 * k + 14534180 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14534180) = 11943936 * k + 7267090 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7267090) = 5971968 * k + 3633545 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3633545) = 8957952 * k + 5450318 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5450318) = 4478976 * k + 2725159 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2725159) = 6718464 * k + 4087739 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4087739) = 10077696 * k + 6131609 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6131609) = 15116544 * k + 9197414 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 9197414) = 7558272 * k + 4598707 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4598707) = 11337408 * k + 6898061 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6898061) = 17006112 * k + 10347092 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 10347092) = 8503056 * k + 5173546 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5173546) = 4251528 * k + 2586773 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2586773) = 6377292 * k + 3880160 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3880160) = 3188646 * k + 1940080 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1940080) = 1594323 * k + 970040 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (19937 + 32768 * k)) - 1 = 169869312 * k + 103354145 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 103354145) = 254803968 * k + 155031218 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 155031218) = 127401984 * k + 77515609 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 77515609) = 191102976 * k + 116273414 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 116273414) = 95551488 * k + 58136707 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 58136707) = 143327232 * k + 87205061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 87205061) = 214990848 * k + 130807592 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 130807592) = 107495424 * k + 65403796 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 65403796) = 53747712 * k + 32701898 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 32701898) = 26873856 * k + 16350949 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 16350949) = 40310784 * k + 24526424 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 24526424) = 20155392 * k + 12263212 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 12263212) = 10077696 * k + 6131606 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6131606) = 5038848 * k + 3065803 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3065803) = 7558272 * k + 4598705 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4598705) = 11337408 * k + 6898058 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6898058) = 5668704 * k + 3449029 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3449029) = 8503056 * k + 5173544 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5173544) = 4251528 * k + 2586772 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2586772) = 2125764 * k + 1293386 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1293386) = 1062882 * k + 646693 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 646693) = 1594323 * k + 970040 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_20059 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (20059 + 32768 * k)) = 4782969 * k + 2927927 ∧
    shortcutStep^[21] (9 * (82 + 576 * (20059 + 32768 * k)) - 1) = 4782969 * k + 2927927 := by
  constructor
  · have arg_eq : 82 + 576 * (20059 + 32768 * k) = 18874368 * k + 11554066 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11554066) = 9437184 * k + 5777033 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5777033) = 14155776 * k + 8665550 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8665550) = 7077888 * k + 4332775 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4332775) = 10616832 * k + 6499163 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6499163) = 15925248 * k + 9748745 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9748745) = 23887872 * k + 14623118 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14623118) = 11943936 * k + 7311559 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7311559) = 17915904 * k + 10967339 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 10967339) = 26873856 * k + 16451009 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 16451009) = 40310784 * k + 24676514 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 24676514) = 20155392 * k + 12338257 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 12338257) = 30233088 * k + 18507386 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 18507386) = 15116544 * k + 9253693 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 9253693) = 22674816 * k + 13880540 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 13880540) = 11337408 * k + 6940270 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6940270) = 5668704 * k + 3470135 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3470135) = 8503056 * k + 5205203 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5205203) = 12754584 * k + 7807805 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 7807805) = 19131876 * k + 11711708 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 11711708) = 9565938 * k + 5855854 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 5855854) = 4782969 * k + 2927927 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (20059 + 32768 * k)) - 1 = 169869312 * k + 103986593 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 103986593) = 254803968 * k + 155979890 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 155979890) = 127401984 * k + 77989945 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 77989945) = 191102976 * k + 116984918 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 116984918) = 95551488 * k + 58492459 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 58492459) = 143327232 * k + 87738689 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 87738689) = 214990848 * k + 131608034 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 131608034) = 107495424 * k + 65804017 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 65804017) = 161243136 * k + 98706026 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 98706026) = 80621568 * k + 49353013 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 49353013) = 120932352 * k + 74029520 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 74029520) = 60466176 * k + 37014760 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 37014760) = 30233088 * k + 18507380 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 18507380) = 15116544 * k + 9253690 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 9253690) = 7558272 * k + 4626845 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4626845) = 11337408 * k + 6940268 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 6940268) = 5668704 * k + 3470134 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3470134) = 2834352 * k + 1735067 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1735067) = 4251528 * k + 2602601 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2602601) = 6377292 * k + 3903902 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3903902) = 3188646 * k + 1951951 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1951951) = 4782969 * k + 2927927 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_20105 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (20105 + 32768 * k)) = 531441 * k + 326072 ∧
    shortcutStep^[21] (9 * (82 + 576 * (20105 + 32768 * k)) - 1) = 531441 * k + 326072 := by
  constructor
  · have arg_eq : 82 + 576 * (20105 + 32768 * k) = 18874368 * k + 11580562 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11580562) = 9437184 * k + 5790281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5790281) = 14155776 * k + 8685422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8685422) = 7077888 * k + 4342711 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4342711) = 10616832 * k + 6514067 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6514067) = 15925248 * k + 9771101 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9771101) = 23887872 * k + 14656652 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14656652) = 11943936 * k + 7328326 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7328326) = 5971968 * k + 3664163 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3664163) = 8957952 * k + 5496245 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5496245) = 13436928 * k + 8244368 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8244368) = 6718464 * k + 4122184 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4122184) = 3359232 * k + 2061092 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2061092) = 1679616 * k + 1030546 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1030546) = 839808 * k + 515273 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 515273) = 1259712 * k + 772910 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 772910) = 629856 * k + 386455 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 386455) = 944784 * k + 579683 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 579683) = 1417176 * k + 869525 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 869525) = 2125764 * k + 1304288 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1304288) = 1062882 * k + 652144 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 652144) = 531441 * k + 326072 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (20105 + 32768 * k)) - 1 = 169869312 * k + 104225057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 104225057) = 254803968 * k + 156337586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 156337586) = 127401984 * k + 78168793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 78168793) = 191102976 * k + 117253190 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 117253190) = 95551488 * k + 58626595 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 58626595) = 143327232 * k + 87939893 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 87939893) = 214990848 * k + 131909840 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 131909840) = 107495424 * k + 65954920 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 65954920) = 53747712 * k + 32977460 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 32977460) = 26873856 * k + 16488730 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 16488730) = 13436928 * k + 8244365 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8244365) = 20155392 * k + 12366548 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 12366548) = 10077696 * k + 6183274 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6183274) = 5038848 * k + 3091637 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3091637) = 7558272 * k + 4637456 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4637456) = 3779136 * k + 2318728 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2318728) = 1889568 * k + 1159364 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1159364) = 944784 * k + 579682 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 579682) = 472392 * k + 289841 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 289841) = 708588 * k + 434762 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 434762) = 354294 * k + 217381 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 217381) = 531441 * k + 326072 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_20193 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (20193 + 32768 * k)) = 1594323 * k + 982496 ∧
    shortcutStep^[21] (9 * (82 + 576 * (20193 + 32768 * k)) - 1) = 1594323 * k + 982496 := by
  constructor
  · have arg_eq : 82 + 576 * (20193 + 32768 * k) = 18874368 * k + 11631250 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11631250) = 9437184 * k + 5815625 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5815625) = 14155776 * k + 8723438 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8723438) = 7077888 * k + 4361719 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4361719) = 10616832 * k + 6542579 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6542579) = 15925248 * k + 9813869 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9813869) = 23887872 * k + 14720804 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14720804) = 11943936 * k + 7360402 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7360402) = 5971968 * k + 3680201 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3680201) = 8957952 * k + 5520302 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5520302) = 4478976 * k + 2760151 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2760151) = 6718464 * k + 4140227 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4140227) = 10077696 * k + 6210341 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6210341) = 15116544 * k + 9315512 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 9315512) = 7558272 * k + 4657756 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4657756) = 3779136 * k + 2328878 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2328878) = 1889568 * k + 1164439 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1164439) = 2834352 * k + 1746659 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1746659) = 4251528 * k + 2619989 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2619989) = 6377292 * k + 3929984 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3929984) = 3188646 * k + 1964992 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1964992) = 1594323 * k + 982496 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (20193 + 32768 * k)) - 1 = 169869312 * k + 104681249 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 104681249) = 254803968 * k + 157021874 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 157021874) = 127401984 * k + 78510937 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 78510937) = 191102976 * k + 117766406 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 117766406) = 95551488 * k + 58883203 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 58883203) = 143327232 * k + 88324805 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 88324805) = 214990848 * k + 132487208 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 132487208) = 107495424 * k + 66243604 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 66243604) = 53747712 * k + 33121802 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 33121802) = 26873856 * k + 16560901 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 16560901) = 40310784 * k + 24841352 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 24841352) = 20155392 * k + 12420676 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 12420676) = 10077696 * k + 6210338 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6210338) = 5038848 * k + 3105169 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3105169) = 7558272 * k + 4657754 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 4657754) = 3779136 * k + 2328877 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2328877) = 5668704 * k + 3493316 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3493316) = 2834352 * k + 1746658 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1746658) = 1417176 * k + 873329 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 873329) = 2125764 * k + 1309994 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1309994) = 1062882 * k + 654997 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 654997) = 1594323 * k + 982496 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_20516 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (20516 + 32768 * k)) = 4782969 * k + 2994632 ∧
    shortcutStep^[21] (9 * (82 + 576 * (20516 + 32768 * k)) - 1) = 4782969 * k + 2994632 := by
  constructor
  · have arg_eq : 82 + 576 * (20516 + 32768 * k) = 18874368 * k + 11817298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11817298) = 9437184 * k + 5908649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5908649) = 14155776 * k + 8862974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8862974) = 7077888 * k + 4431487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4431487) = 10616832 * k + 6647231 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6647231) = 15925248 * k + 9970847 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9970847) = 23887872 * k + 14956271 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 14956271) = 35831808 * k + 22434407 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 22434407) = 53747712 * k + 33651611 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 33651611) = 80621568 * k + 50477417 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 50477417) = 120932352 * k + 75716126 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 75716126) = 60466176 * k + 37858063 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 37858063) = 90699264 * k + 56787095 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 56787095) = 136048896 * k + 85180643 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 85180643) = 204073344 * k + 127770965 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (204073344 * k + 127770965) = 306110016 * k + 191656448 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (306110016 * k + 191656448) = 153055008 * k + 95828224 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (153055008 * k + 95828224) = 76527504 * k + 47914112 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (76527504 * k + 47914112) = 38263752 * k + 23957056 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 23957056) = 19131876 * k + 11978528 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 11978528) = 9565938 * k + 5989264 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 5989264) = 4782969 * k + 2994632 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (20516 + 32768 * k)) - 1 = 169869312 * k + 106355681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 106355681) = 254803968 * k + 159533522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 159533522) = 127401984 * k + 79766761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 79766761) = 191102976 * k + 119650142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 119650142) = 95551488 * k + 59825071 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 59825071) = 143327232 * k + 89737607 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 89737607) = 214990848 * k + 134606411 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 134606411) = 322486272 * k + 201909617 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 201909617) = 483729408 * k + 302864426 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (483729408 * k + 302864426) = 241864704 * k + 151432213 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 151432213) = 362797056 * k + 227148320 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 227148320) = 181398528 * k + 113574160 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 113574160) = 90699264 * k + 56787080 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 56787080) = 45349632 * k + 28393540 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 28393540) = 22674816 * k + 14196770 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 14196770) = 11337408 * k + 7098385 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7098385) = 17006112 * k + 10647578 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 10647578) = 8503056 * k + 5323789 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5323789) = 12754584 * k + 7985684 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 7985684) = 6377292 * k + 3992842 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 3992842) = 3188646 * k + 1996421 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1996421) = 4782969 * k + 2994632 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_20838 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (20838 + 32768 * k)) = 4782969 * k + 3041633 ∧
    shortcutStep^[21] (9 * (82 + 576 * (20838 + 32768 * k)) - 1) = 4782969 * k + 3041633 := by
  constructor
  · have arg_eq : 82 + 576 * (20838 + 32768 * k) = 18874368 * k + 12002770 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12002770) = 9437184 * k + 6001385 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6001385) = 14155776 * k + 9002078 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9002078) = 7077888 * k + 4501039 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4501039) = 10616832 * k + 6751559 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6751559) = 15925248 * k + 10127339 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10127339) = 23887872 * k + 15191009 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 15191009) = 35831808 * k + 22786514 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 22786514) = 17915904 * k + 11393257 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 11393257) = 26873856 * k + 17089886 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 17089886) = 13436928 * k + 8544943 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8544943) = 20155392 * k + 12817415 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 12817415) = 30233088 * k + 19226123 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 19226123) = 45349632 * k + 28839185 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 28839185) = 68024448 * k + 43258778 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 43258778) = 34012224 * k + 21629389 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 21629389) = 51018336 * k + 32444084 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 32444084) = 25509168 * k + 16222042 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 16222042) = 12754584 * k + 8111021 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8111021) = 19131876 * k + 12166532 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 12166532) = 9565938 * k + 6083266 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 6083266) = 4782969 * k + 3041633 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (20838 + 32768 * k)) - 1 = 169869312 * k + 108024929 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 108024929) = 254803968 * k + 162037394 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 162037394) = 127401984 * k + 81018697 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 81018697) = 191102976 * k + 121528046 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 121528046) = 95551488 * k + 60764023 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 60764023) = 143327232 * k + 91146035 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 91146035) = 214990848 * k + 136719053 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 136719053) = 322486272 * k + 205078580 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 205078580) = 161243136 * k + 102539290 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 102539290) = 80621568 * k + 51269645 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 51269645) = 120932352 * k + 76904468 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 76904468) = 60466176 * k + 38452234 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 38452234) = 30233088 * k + 19226117 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 19226117) = 45349632 * k + 28839176 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 28839176) = 22674816 * k + 14419588 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 14419588) = 11337408 * k + 7209794 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7209794) = 5668704 * k + 3604897 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3604897) = 8503056 * k + 5407346 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5407346) = 4251528 * k + 2703673 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2703673) = 6377292 * k + 4055510 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4055510) = 3188646 * k + 2027755 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2027755) = 4782969 * k + 3041633 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_21035 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (21035 + 32768 * k)) = 4782969 * k + 3070388 ∧
    shortcutStep^[21] (9 * (82 + 576 * (21035 + 32768 * k)) - 1) = 4782969 * k + 3070388 := by
  constructor
  · have arg_eq : 82 + 576 * (21035 + 32768 * k) = 18874368 * k + 12116242 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12116242) = 9437184 * k + 6058121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6058121) = 14155776 * k + 9087182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9087182) = 7077888 * k + 4543591 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4543591) = 10616832 * k + 6815387 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6815387) = 15925248 * k + 10223081 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10223081) = 23887872 * k + 15334622 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 15334622) = 11943936 * k + 7667311 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7667311) = 17915904 * k + 11500967 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 11500967) = 26873856 * k + 17251451 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 17251451) = 40310784 * k + 25877177 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 25877177) = 60466176 * k + 38815766 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 38815766) = 30233088 * k + 19407883 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 19407883) = 45349632 * k + 29111825 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 29111825) = 68024448 * k + 43667738 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 43667738) = 34012224 * k + 21833869 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 21833869) = 51018336 * k + 32750804 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 32750804) = 25509168 * k + 16375402 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 16375402) = 12754584 * k + 8187701 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8187701) = 19131876 * k + 12281552 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 12281552) = 9565938 * k + 6140776 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 6140776) = 4782969 * k + 3070388 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (21035 + 32768 * k)) - 1 = 169869312 * k + 109046177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 109046177) = 254803968 * k + 163569266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 163569266) = 127401984 * k + 81784633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 81784633) = 191102976 * k + 122676950 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 122676950) = 95551488 * k + 61338475 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 61338475) = 143327232 * k + 92007713 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 92007713) = 214990848 * k + 138011570 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 138011570) = 107495424 * k + 69005785 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 69005785) = 161243136 * k + 103508678 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 103508678) = 80621568 * k + 51754339 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 51754339) = 120932352 * k + 77631509 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 77631509) = 181398528 * k + 116447264 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 116447264) = 90699264 * k + 58223632 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 58223632) = 45349632 * k + 29111816 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 29111816) = 22674816 * k + 14555908 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 14555908) = 11337408 * k + 7277954 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7277954) = 5668704 * k + 3638977 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3638977) = 8503056 * k + 5458466 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5458466) = 4251528 * k + 2729233 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2729233) = 6377292 * k + 4093850 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4093850) = 3188646 * k + 2046925 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2046925) = 4782969 * k + 3070388 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_21731 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (21731 + 32768 * k)) = 4782969 * k + 3171980 ∧
    shortcutStep^[21] (9 * (82 + 576 * (21731 + 32768 * k)) - 1) = 4782969 * k + 3171980 := by
  constructor
  · have arg_eq : 82 + 576 * (21731 + 32768 * k) = 18874368 * k + 12517138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12517138) = 9437184 * k + 6258569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6258569) = 14155776 * k + 9387854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9387854) = 7077888 * k + 4693927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4693927) = 10616832 * k + 7040891 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7040891) = 15925248 * k + 10561337 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10561337) = 23887872 * k + 15842006 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 15842006) = 11943936 * k + 7921003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7921003) = 17915904 * k + 11881505 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 11881505) = 26873856 * k + 17822258 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 17822258) = 13436928 * k + 8911129 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8911129) = 20155392 * k + 13366694 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13366694) = 10077696 * k + 6683347 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6683347) = 15116544 * k + 10025021 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10025021) = 22674816 * k + 15037532 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 15037532) = 11337408 * k + 7518766 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7518766) = 5668704 * k + 3759383 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3759383) = 8503056 * k + 5639075 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5639075) = 12754584 * k + 8458613 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8458613) = 19131876 * k + 12687920 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 12687920) = 9565938 * k + 6343960 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 6343960) = 4782969 * k + 3171980 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (21731 + 32768 * k)) - 1 = 169869312 * k + 112654241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 112654241) = 254803968 * k + 168981362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 168981362) = 127401984 * k + 84490681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 84490681) = 191102976 * k + 126736022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 126736022) = 95551488 * k + 63368011 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 63368011) = 143327232 * k + 95052017 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 95052017) = 214990848 * k + 142578026 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 142578026) = 107495424 * k + 71289013 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 71289013) = 161243136 * k + 106933520 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 106933520) = 80621568 * k + 53466760 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 53466760) = 40310784 * k + 26733380 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 26733380) = 20155392 * k + 13366690 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13366690) = 10077696 * k + 6683345 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6683345) = 15116544 * k + 10025018 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10025018) = 7558272 * k + 5012509 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5012509) = 11337408 * k + 7518764 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7518764) = 5668704 * k + 3759382 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3759382) = 2834352 * k + 1879691 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1879691) = 4251528 * k + 2819537 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2819537) = 6377292 * k + 4229306 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4229306) = 3188646 * k + 2114653 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2114653) = 4782969 * k + 3171980 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_21898 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (21898 + 32768 * k)) = 531441 * k + 355151 ∧
    shortcutStep^[21] (9 * (82 + 576 * (21898 + 32768 * k)) - 1) = 531441 * k + 355151 := by
  constructor
  · have arg_eq : 82 + 576 * (21898 + 32768 * k) = 18874368 * k + 12613330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12613330) = 9437184 * k + 6306665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6306665) = 14155776 * k + 9459998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9459998) = 7077888 * k + 4729999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4729999) = 10616832 * k + 7094999 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7094999) = 15925248 * k + 10642499 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10642499) = 23887872 * k + 15963749 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 15963749) = 35831808 * k + 23945624 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 23945624) = 17915904 * k + 11972812 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 11972812) = 8957952 * k + 5986406 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5986406) = 4478976 * k + 2993203 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2993203) = 6718464 * k + 4489805 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4489805) = 10077696 * k + 6734708 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6734708) = 5038848 * k + 3367354 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3367354) = 2519424 * k + 1683677 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1683677) = 3779136 * k + 2525516 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2525516) = 1889568 * k + 1262758 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1262758) = 944784 * k + 631379 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 631379) = 1417176 * k + 947069 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 947069) = 2125764 * k + 1420604 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1420604) = 1062882 * k + 710302 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 710302) = 531441 * k + 355151 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (21898 + 32768 * k)) - 1 = 169869312 * k + 113519969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 113519969) = 254803968 * k + 170279954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 170279954) = 127401984 * k + 85139977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 85139977) = 191102976 * k + 127709966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 127709966) = 95551488 * k + 63854983 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 63854983) = 143327232 * k + 95782475 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 95782475) = 214990848 * k + 143673713 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 143673713) = 322486272 * k + 215510570 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 215510570) = 161243136 * k + 107755285 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 107755285) = 241864704 * k + 161632928 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 161632928) = 120932352 * k + 80816464 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 80816464) = 60466176 * k + 40408232 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 40408232) = 30233088 * k + 20204116 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 20204116) = 15116544 * k + 10102058 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10102058) = 7558272 * k + 5051029 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5051029) = 11337408 * k + 7576544 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7576544) = 5668704 * k + 3788272 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3788272) = 2834352 * k + 1894136 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1894136) = 1417176 * k + 947068 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 947068) = 708588 * k + 473534 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 473534) = 354294 * k + 236767 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 236767) = 531441 * k + 355151 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_21923 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (21923 + 32768 * k)) = 4782969 * k + 3200006 ∧
    shortcutStep^[21] (9 * (82 + 576 * (21923 + 32768 * k)) - 1) = 4782969 * k + 3200006 := by
  constructor
  · have arg_eq : 82 + 576 * (21923 + 32768 * k) = 18874368 * k + 12627730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12627730) = 9437184 * k + 6313865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6313865) = 14155776 * k + 9470798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9470798) = 7077888 * k + 4735399 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4735399) = 10616832 * k + 7103099 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7103099) = 15925248 * k + 10654649 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10654649) = 23887872 * k + 15981974 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 15981974) = 11943936 * k + 7990987 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 7990987) = 17915904 * k + 11986481 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 11986481) = 26873856 * k + 17979722 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 17979722) = 13436928 * k + 8989861 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8989861) = 20155392 * k + 13484792 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13484792) = 10077696 * k + 6742396 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6742396) = 5038848 * k + 3371198 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3371198) = 2519424 * k + 1685599 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1685599) = 3779136 * k + 2528399 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2528399) = 5668704 * k + 3792599 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3792599) = 8503056 * k + 5688899 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5688899) = 12754584 * k + 8533349 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8533349) = 19131876 * k + 12800024 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 12800024) = 9565938 * k + 6400012 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 6400012) = 4782969 * k + 3200006 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (21923 + 32768 * k)) - 1 = 169869312 * k + 113649569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 113649569) = 254803968 * k + 170474354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 170474354) = 127401984 * k + 85237177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 85237177) = 191102976 * k + 127855766 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 127855766) = 95551488 * k + 63927883 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 63927883) = 143327232 * k + 95891825 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 95891825) = 214990848 * k + 143837738 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 143837738) = 107495424 * k + 71918869 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 71918869) = 161243136 * k + 107878304 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 107878304) = 80621568 * k + 53939152 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 53939152) = 40310784 * k + 26969576 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 26969576) = 20155392 * k + 13484788 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13484788) = 10077696 * k + 6742394 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6742394) = 5038848 * k + 3371197 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3371197) = 7558272 * k + 5056796 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5056796) = 3779136 * k + 2528398 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2528398) = 1889568 * k + 1264199 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1264199) = 2834352 * k + 1896299 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1896299) = 4251528 * k + 2844449 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2844449) = 6377292 * k + 4266674 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4266674) = 3188646 * k + 2133337 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2133337) = 4782969 * k + 3200006 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_22446 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (22446 + 32768 * k)) = 4782969 * k + 3276344 ∧
    shortcutStep^[21] (9 * (82 + 576 * (22446 + 32768 * k)) - 1) = 4782969 * k + 3276344 := by
  constructor
  · have arg_eq : 82 + 576 * (22446 + 32768 * k) = 18874368 * k + 12928978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12928978) = 9437184 * k + 6464489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6464489) = 14155776 * k + 9696734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9696734) = 7077888 * k + 4848367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4848367) = 10616832 * k + 7272551 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7272551) = 15925248 * k + 10908827 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10908827) = 23887872 * k + 16363241 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 16363241) = 35831808 * k + 24544862 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 24544862) = 17915904 * k + 12272431 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 12272431) = 26873856 * k + 18408647 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 18408647) = 40310784 * k + 27612971 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 27612971) = 60466176 * k + 41419457 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 41419457) = 90699264 * k + 62129186 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 62129186) = 45349632 * k + 31064593 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 31064593) = 68024448 * k + 46596890 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 46596890) = 34012224 * k + 23298445 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 23298445) = 51018336 * k + 34947668 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 34947668) = 25509168 * k + 17473834 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 17473834) = 12754584 * k + 8736917 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8736917) = 19131876 * k + 13105376 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 13105376) = 9565938 * k + 6552688 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 6552688) = 4782969 * k + 3276344 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (22446 + 32768 * k)) - 1 = 169869312 * k + 116360801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 116360801) = 254803968 * k + 174541202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 174541202) = 127401984 * k + 87270601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 87270601) = 191102976 * k + 130905902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 130905902) = 95551488 * k + 65452951 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 65452951) = 143327232 * k + 98179427 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 98179427) = 214990848 * k + 147269141 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 147269141) = 322486272 * k + 220903712 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 220903712) = 161243136 * k + 110451856 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 110451856) = 80621568 * k + 55225928 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 55225928) = 40310784 * k + 27612964 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 27612964) = 20155392 * k + 13806482 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13806482) = 10077696 * k + 6903241 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6903241) = 15116544 * k + 10354862 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10354862) = 7558272 * k + 5177431 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5177431) = 11337408 * k + 7766147 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7766147) = 17006112 * k + 11649221 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 11649221) = 25509168 * k + 17473832 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 17473832) = 12754584 * k + 8736916 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 8736916) = 6377292 * k + 4368458 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4368458) = 3188646 * k + 2184229 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2184229) = 4782969 * k + 3276344 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_22777 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (22777 + 32768 * k)) = 531441 * k + 369407 ∧
    shortcutStep^[21] (9 * (82 + 576 * (22777 + 32768 * k)) - 1) = 531441 * k + 369407 := by
  constructor
  · have arg_eq : 82 + 576 * (22777 + 32768 * k) = 18874368 * k + 13119634 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 13119634) = 9437184 * k + 6559817 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6559817) = 14155776 * k + 9839726 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9839726) = 7077888 * k + 4919863 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4919863) = 10616832 * k + 7379795 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7379795) = 15925248 * k + 11069693 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 11069693) = 23887872 * k + 16604540 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 16604540) = 11943936 * k + 8302270 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 8302270) = 5971968 * k + 4151135 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4151135) = 8957952 * k + 6226703 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6226703) = 13436928 * k + 9340055 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9340055) = 20155392 * k + 14010083 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 14010083) = 30233088 * k + 21015125 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 21015125) = 45349632 * k + 31522688 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 31522688) = 22674816 * k + 15761344 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 15761344) = 11337408 * k + 7880672 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7880672) = 5668704 * k + 3940336 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3940336) = 2834352 * k + 1970168 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1970168) = 1417176 * k + 985084 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 985084) = 708588 * k + 492542 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 492542) = 354294 * k + 246271 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 246271) = 531441 * k + 369407 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (22777 + 32768 * k)) - 1 = 169869312 * k + 118076705 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 118076705) = 254803968 * k + 177115058 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 177115058) = 127401984 * k + 88557529 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 88557529) = 191102976 * k + 132836294 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 132836294) = 95551488 * k + 66418147 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 66418147) = 143327232 * k + 99627221 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 99627221) = 214990848 * k + 149440832 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 149440832) = 107495424 * k + 74720416 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 74720416) = 53747712 * k + 37360208 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 37360208) = 26873856 * k + 18680104 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 18680104) = 13436928 * k + 9340052 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9340052) = 6718464 * k + 4670026 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4670026) = 3359232 * k + 2335013 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2335013) = 5038848 * k + 3502520 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3502520) = 2519424 * k + 1751260 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1751260) = 1259712 * k + 875630 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 875630) = 629856 * k + 437815 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 437815) = 944784 * k + 656723 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 656723) = 1417176 * k + 985085 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 985085) = 2125764 * k + 1477628 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1477628) = 1062882 * k + 738814 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 738814) = 531441 * k + 369407 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_24127 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (24127 + 32768 * k)) = 4782969 * k + 3521711 ∧
    shortcutStep^[21] (9 * (82 + 576 * (24127 + 32768 * k)) - 1) = 4782969 * k + 3521711 := by
  constructor
  · have arg_eq : 82 + 576 * (24127 + 32768 * k) = 18874368 * k + 13897234 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 13897234) = 9437184 * k + 6948617 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6948617) = 14155776 * k + 10422926 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10422926) = 7077888 * k + 5211463 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5211463) = 10616832 * k + 7817195 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7817195) = 15925248 * k + 11725793 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 11725793) = 23887872 * k + 17588690 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 17588690) = 11943936 * k + 8794345 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 8794345) = 17915904 * k + 13191518 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 13191518) = 8957952 * k + 6595759 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6595759) = 13436928 * k + 9893639 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9893639) = 20155392 * k + 14840459 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 14840459) = 30233088 * k + 22260689 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 22260689) = 45349632 * k + 33391034 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 33391034) = 22674816 * k + 16695517 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 16695517) = 34012224 * k + 25043276 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 25043276) = 17006112 * k + 12521638 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 12521638) = 8503056 * k + 6260819 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 6260819) = 12754584 * k + 9391229 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 9391229) = 19131876 * k + 14086844 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 14086844) = 9565938 * k + 7043422 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 7043422) = 4782969 * k + 3521711 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (24127 + 32768 * k)) - 1 = 169869312 * k + 125075105 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 125075105) = 254803968 * k + 187612658 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 187612658) = 127401984 * k + 93806329 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 93806329) = 191102976 * k + 140709494 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 140709494) = 95551488 * k + 70354747 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 70354747) = 143327232 * k + 105532121 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 105532121) = 214990848 * k + 158298182 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 158298182) = 107495424 * k + 79149091 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 79149091) = 161243136 * k + 118723637 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 118723637) = 241864704 * k + 178085456 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 178085456) = 120932352 * k + 89042728 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 89042728) = 60466176 * k + 44521364 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 44521364) = 30233088 * k + 22260682 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 22260682) = 15116544 * k + 11130341 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11130341) = 22674816 * k + 16695512 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 16695512) = 11337408 * k + 8347756 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8347756) = 5668704 * k + 4173878 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4173878) = 2834352 * k + 2086939 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2086939) = 4251528 * k + 3130409 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3130409) = 6377292 * k + 4695614 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4695614) = 3188646 * k + 2347807 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2347807) = 4782969 * k + 3521711 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21F
