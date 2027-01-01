import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 20, C: new classes mod 16384

lean-e, 2026-12-16. Shard C of the 59 new exactly-20 classes
mod 16384 (223 total with t<=19 lifts; completeness script-only
audit/gen_lean_e_paid20.py + n-3d8fd8764c, not asserted in Lean).
Each class meets at t=20 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty20 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting20C

open CollatzConjecture.QBDirectMeeting

theorem meet20_8550 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (8550 + 16384 * k)) = 1594323 * k + 832013 ∧
    shortcutStep^[20] (9 * (82 + 576 * (8550 + 16384 * k)) - 1) = 1594323 * k + 832013 := by
  constructor
  · have arg_eq : 82 + 576 * (8550 + 16384 * k) = 9437184 * k + 4924882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4924882) = 4718592 * k + 2462441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2462441) = 7077888 * k + 3693662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3693662) = 3538944 * k + 1846831 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1846831) = 5308416 * k + 2770247 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2770247) = 7962624 * k + 4155371 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4155371) = 11943936 * k + 6233057 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6233057) = 17915904 * k + 9349586 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 9349586) = 8957952 * k + 4674793 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 4674793) = 13436928 * k + 7012190 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7012190) = 6718464 * k + 3506095 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3506095) = 10077696 * k + 5259143 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5259143) = 15116544 * k + 7888715 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7888715) = 22674816 * k + 11833073 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 11833073) = 34012224 * k + 17749610 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 17749610) = 17006112 * k + 8874805 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 8874805) = 25509168 * k + 13312208 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 13312208) = 12754584 * k + 6656104 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 6656104) = 6377292 * k + 3328052 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3328052) = 3188646 * k + 1664026 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1664026) = 1594323 * k + 832013 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (8550 + 16384 * k)) - 1 = 84934656 * k + 44323937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 44323937) = 127401984 * k + 66485906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 66485906) = 63700992 * k + 33242953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 33242953) = 95551488 * k + 49864430 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 49864430) = 47775744 * k + 24932215 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 24932215) = 71663616 * k + 37398323 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 37398323) = 107495424 * k + 56097485 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 56097485) = 161243136 * k + 84146228 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 84146228) = 80621568 * k + 42073114 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 42073114) = 40310784 * k + 21036557 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 21036557) = 60466176 * k + 31554836 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 31554836) = 30233088 * k + 15777418 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 15777418) = 15116544 * k + 7888709 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7888709) = 22674816 * k + 11833064 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 11833064) = 11337408 * k + 5916532 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5916532) = 5668704 * k + 2958266 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2958266) = 2834352 * k + 1479133 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1479133) = 4251528 * k + 2218700 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2218700) = 2125764 * k + 1109350 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1109350) = 1062882 * k + 554675 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 554675) = 1594323 * k + 832013 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_8636 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (8636 + 16384 * k)) = 4782969 * k + 2521145 ∧
    shortcutStep^[20] (9 * (82 + 576 * (8636 + 16384 * k)) - 1) = 4782969 * k + 2521145 := by
  constructor
  · have arg_eq : 82 + 576 * (8636 + 16384 * k) = 9437184 * k + 4974418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 4974418) = 4718592 * k + 2487209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2487209) = 7077888 * k + 3730814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3730814) = 3538944 * k + 1865407 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1865407) = 5308416 * k + 2798111 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2798111) = 7962624 * k + 4197167 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4197167) = 11943936 * k + 6295751 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6295751) = 17915904 * k + 9443627 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 9443627) = 26873856 * k + 14165441 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 14165441) = 40310784 * k + 21248162 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 21248162) = 20155392 * k + 10624081 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 10624081) = 30233088 * k + 15936122 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 15936122) = 15116544 * k + 7968061 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7968061) = 22674816 * k + 11952092 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 11952092) = 11337408 * k + 5976046 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 5976046) = 5668704 * k + 2988023 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 2988023) = 8503056 * k + 4482035 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 4482035) = 12754584 * k + 6723053 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 6723053) = 19131876 * k + 10084580 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (19131876 * k + 10084580) = 9565938 * k + 5042290 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (9565938 * k + 5042290) = 4782969 * k + 2521145 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (8636 + 16384 * k)) - 1 = 84934656 * k + 44769761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 44769761) = 127401984 * k + 67154642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 67154642) = 63700992 * k + 33577321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 33577321) = 95551488 * k + 50365982 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 50365982) = 47775744 * k + 25182991 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 25182991) = 71663616 * k + 37774487 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 37774487) = 107495424 * k + 56661731 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 56661731) = 161243136 * k + 84992597 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 84992597) = 241864704 * k + 127488896 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (241864704 * k + 127488896) = 120932352 * k + 63744448 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (120932352 * k + 63744448) = 60466176 * k + 31872224 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 31872224) = 30233088 * k + 15936112 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 15936112) = 15116544 * k + 7968056 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 7968056) = 7558272 * k + 3984028 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 3984028) = 3779136 * k + 1992014 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 1992014) = 1889568 * k + 996007 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 996007) = 2834352 * k + 1494011 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1494011) = 4251528 * k + 2241017 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2241017) = 6377292 * k + 3361526 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3361526) = 3188646 * k + 1680763 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1680763) = 4782969 * k + 2521145 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_8747 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (8747 + 16384 * k)) = 1594323 * k + 851183 ∧
    shortcutStep^[20] (9 * (82 + 576 * (8747 + 16384 * k)) - 1) = 1594323 * k + 851183 := by
  constructor
  · have arg_eq : 82 + 576 * (8747 + 16384 * k) = 9437184 * k + 5038354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5038354) = 4718592 * k + 2519177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2519177) = 7077888 * k + 3778766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3778766) = 3538944 * k + 1889383 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1889383) = 5308416 * k + 2834075 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2834075) = 7962624 * k + 4251113 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4251113) = 11943936 * k + 6376670 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6376670) = 5971968 * k + 3188335 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3188335) = 8957952 * k + 4782503 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 4782503) = 13436928 * k + 7173755 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7173755) = 20155392 * k + 10760633 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 10760633) = 30233088 * k + 16140950 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 16140950) = 15116544 * k + 8070475 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 8070475) = 22674816 * k + 12105713 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 12105713) = 34012224 * k + 18158570 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 18158570) = 17006112 * k + 9079285 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 9079285) = 25509168 * k + 13618928 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (25509168 * k + 13618928) = 12754584 * k + 6809464 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 6809464) = 6377292 * k + 3404732 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3404732) = 3188646 * k + 1702366 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1702366) = 1594323 * k + 851183 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (8747 + 16384 * k)) - 1 = 84934656 * k + 45345185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 45345185) = 127401984 * k + 68017778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 68017778) = 63700992 * k + 34008889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 34008889) = 95551488 * k + 51013334 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 51013334) = 47775744 * k + 25506667 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 25506667) = 71663616 * k + 38260001 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 38260001) = 107495424 * k + 57390002 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 57390002) = 53747712 * k + 28695001 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 28695001) = 80621568 * k + 43042502 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 43042502) = 40310784 * k + 21521251 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 21521251) = 60466176 * k + 32281877 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (60466176 * k + 32281877) = 90699264 * k + 48422816 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (90699264 * k + 48422816) = 45349632 * k + 24211408 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 24211408) = 22674816 * k + 12105704 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 12105704) = 11337408 * k + 6052852 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 6052852) = 5668704 * k + 3026426 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3026426) = 2834352 * k + 1513213 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1513213) = 4251528 * k + 2269820 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2269820) = 2125764 * k + 1134910 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1134910) = 1062882 * k + 567455 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 567455) = 1594323 * k + 851183 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_9101 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (9101 + 16384 * k)) = 531441 * k + 295211 ∧
    shortcutStep^[20] (9 * (82 + 576 * (9101 + 16384 * k)) - 1) = 531441 * k + 295211 := by
  constructor
  · have arg_eq : 82 + 576 * (9101 + 16384 * k) = 9437184 * k + 5242258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5242258) = 4718592 * k + 2621129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2621129) = 7077888 * k + 3931694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3931694) = 3538944 * k + 1965847 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1965847) = 5308416 * k + 2948771 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2948771) = 7962624 * k + 4423157 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4423157) = 11943936 * k + 6634736 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6634736) = 5971968 * k + 3317368 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3317368) = 2985984 * k + 1658684 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1658684) = 1492992 * k + 829342 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1492992 * k + 829342) = 746496 * k + 414671 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (746496 * k + 414671) = 1119744 * k + 622007 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1119744 * k + 622007) = 1679616 * k + 933011 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 933011) = 2519424 * k + 1399517 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1399517) = 3779136 * k + 2099276 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2099276) = 1889568 * k + 1049638 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1049638) = 944784 * k + 524819 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 524819) = 1417176 * k + 787229 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 787229) = 2125764 * k + 1180844 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1180844) = 1062882 * k + 590422 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 590422) = 531441 * k + 295211 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (9101 + 16384 * k)) - 1 = 84934656 * k + 47180321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 47180321) = 127401984 * k + 70770482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 70770482) = 63700992 * k + 35385241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 35385241) = 95551488 * k + 53077862 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 53077862) = 47775744 * k + 26538931 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 26538931) = 71663616 * k + 39808397 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 39808397) = 107495424 * k + 59712596 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 59712596) = 53747712 * k + 29856298 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 29856298) = 26873856 * k + 14928149 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 14928149) = 40310784 * k + 22392224 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 22392224) = 20155392 * k + 11196112 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 11196112) = 10077696 * k + 5598056 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5598056) = 5038848 * k + 2799028 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2799028) = 2519424 * k + 1399514 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1399514) = 1259712 * k + 699757 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 699757) = 1889568 * k + 1049636 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1049636) = 944784 * k + 524818 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 524818) = 472392 * k + 262409 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (472392 * k + 262409) = 708588 * k + 393614 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 393614) = 354294 * k + 196807 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 196807) = 531441 * k + 295211 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_9193 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (9193 + 16384 * k)) = 1594323 * k + 894584 ∧
    shortcutStep^[20] (9 * (82 + 576 * (9193 + 16384 * k)) - 1) = 1594323 * k + 894584 := by
  constructor
  · have arg_eq : 82 + 576 * (9193 + 16384 * k) = 9437184 * k + 5295250 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5295250) = 4718592 * k + 2647625 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2647625) = 7077888 * k + 3971438 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 3971438) = 3538944 * k + 1985719 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 1985719) = 5308416 * k + 2978579 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 2978579) = 7962624 * k + 4467869 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4467869) = 11943936 * k + 6701804 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6701804) = 5971968 * k + 3350902 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3350902) = 2985984 * k + 1675451 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1675451) = 4478976 * k + 2513177 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2513177) = 6718464 * k + 3769766 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3769766) = 3359232 * k + 1884883 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1884883) = 5038848 * k + 2827325 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2827325) = 7558272 * k + 4240988 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4240988) = 3779136 * k + 2120494 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2120494) = 1889568 * k + 1060247 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1060247) = 2834352 * k + 1590371 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1590371) = 4251528 * k + 2385557 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2385557) = 6377292 * k + 3578336 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3578336) = 3188646 * k + 1789168 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1789168) = 1594323 * k + 894584 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (9193 + 16384 * k)) - 1 = 84934656 * k + 47657249 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 47657249) = 127401984 * k + 71485874 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 71485874) = 63700992 * k + 35742937 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 35742937) = 95551488 * k + 53614406 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 53614406) = 47775744 * k + 26807203 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 26807203) = 71663616 * k + 40210805 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 40210805) = 107495424 * k + 60316208 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 60316208) = 53747712 * k + 30158104 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 30158104) = 26873856 * k + 15079052 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 15079052) = 13436928 * k + 7539526 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7539526) = 6718464 * k + 3769763 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3769763) = 10077696 * k + 5654645 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5654645) = 15116544 * k + 8481968 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 8481968) = 7558272 * k + 4240984 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4240984) = 3779136 * k + 2120492 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2120492) = 1889568 * k + 1060246 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1060246) = 944784 * k + 530123 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 530123) = 1417176 * k + 795185 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 795185) = 2125764 * k + 1192778 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1192778) = 1062882 * k + 596389 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 596389) = 1594323 * k + 894584 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_9443 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (9443 + 16384 * k)) = 1594323 * k + 918911 ∧
    shortcutStep^[20] (9 * (82 + 576 * (9443 + 16384 * k)) - 1) = 1594323 * k + 918911 := by
  constructor
  · have arg_eq : 82 + 576 * (9443 + 16384 * k) = 9437184 * k + 5439250 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5439250) = 4718592 * k + 2719625 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2719625) = 7077888 * k + 4079438 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4079438) = 3538944 * k + 2039719 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2039719) = 5308416 * k + 3059579 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3059579) = 7962624 * k + 4589369 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4589369) = 11943936 * k + 6884054 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6884054) = 5971968 * k + 3442027 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3442027) = 8957952 * k + 5163041 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 5163041) = 13436928 * k + 7744562 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7744562) = 6718464 * k + 3872281 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3872281) = 10077696 * k + 5808422 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5808422) = 5038848 * k + 2904211 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2904211) = 7558272 * k + 4356317 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4356317) = 11337408 * k + 6534476 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 6534476) = 5668704 * k + 3267238 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3267238) = 2834352 * k + 1633619 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1633619) = 4251528 * k + 2450429 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2450429) = 6377292 * k + 3675644 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3675644) = 3188646 * k + 1837822 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1837822) = 1594323 * k + 918911 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (9443 + 16384 * k)) - 1 = 84934656 * k + 48953249 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 48953249) = 127401984 * k + 73429874 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 73429874) = 63700992 * k + 36714937 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 36714937) = 95551488 * k + 55072406 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 55072406) = 47775744 * k + 27536203 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 27536203) = 71663616 * k + 41304305 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 41304305) = 107495424 * k + 61956458 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 61956458) = 53747712 * k + 30978229 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 30978229) = 80621568 * k + 46467344 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 46467344) = 40310784 * k + 23233672 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 23233672) = 20155392 * k + 11616836 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 11616836) = 10077696 * k + 5808418 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5808418) = 5038848 * k + 2904209 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2904209) = 7558272 * k + 4356314 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4356314) = 3779136 * k + 2178157 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2178157) = 5668704 * k + 3267236 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3267236) = 2834352 * k + 1633618 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1633618) = 1417176 * k + 816809 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 816809) = 2125764 * k + 1225214 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1225214) = 1062882 * k + 612607 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 612607) = 1594323 * k + 918911 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_9481 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (9481 + 16384 * k)) = 1594323 * k + 922610 ∧
    shortcutStep^[20] (9 * (82 + 576 * (9481 + 16384 * k)) - 1) = 1594323 * k + 922610 := by
  constructor
  · have arg_eq : 82 + 576 * (9481 + 16384 * k) = 9437184 * k + 5461138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5461138) = 4718592 * k + 2730569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2730569) = 7077888 * k + 4095854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4095854) = 3538944 * k + 2047927 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2047927) = 5308416 * k + 3071891 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3071891) = 7962624 * k + 4607837 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4607837) = 11943936 * k + 6911756 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 6911756) = 5971968 * k + 3455878 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3455878) = 2985984 * k + 1727939 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 1727939) = 4478976 * k + 2591909 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 2591909) = 6718464 * k + 3887864 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3887864) = 3359232 * k + 1943932 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 1943932) = 1679616 * k + 971966 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 971966) = 839808 * k + 485983 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 485983) = 1259712 * k + 728975 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 728975) = 1889568 * k + 1093463 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1093463) = 2834352 * k + 1640195 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1640195) = 4251528 * k + 2460293 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2460293) = 6377292 * k + 3690440 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3690440) = 3188646 * k + 1845220 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1845220) = 1594323 * k + 922610 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (9481 + 16384 * k)) - 1 = 84934656 * k + 49150241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 49150241) = 127401984 * k + 73725362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 73725362) = 63700992 * k + 36862681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 36862681) = 95551488 * k + 55294022 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 55294022) = 47775744 * k + 27647011 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 27647011) = 71663616 * k + 41470517 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 41470517) = 107495424 * k + 62205776 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 62205776) = 53747712 * k + 31102888 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 31102888) = 26873856 * k + 15551444 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 15551444) = 13436928 * k + 7775722 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7775722) = 6718464 * k + 3887861 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3887861) = 10077696 * k + 5831792 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5831792) = 5038848 * k + 2915896 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2915896) = 2519424 * k + 1457948 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1457948) = 1259712 * k + 728974 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 728974) = 629856 * k + 364487 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 364487) = 944784 * k + 546731 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 546731) = 1417176 * k + 820097 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 820097) = 2125764 * k + 1230146 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1230146) = 1062882 * k + 615073 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 615073) = 1594323 * k + 922610 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_9635 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (9635 + 16384 * k)) = 1594323 * k + 937595 ∧
    shortcutStep^[20] (9 * (82 + 576 * (9635 + 16384 * k)) - 1) = 1594323 * k + 937595 := by
  constructor
  · have arg_eq : 82 + 576 * (9635 + 16384 * k) = 9437184 * k + 5549842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 5549842) = 4718592 * k + 2774921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 2774921) = 7077888 * k + 4162382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4162382) = 3538944 * k + 2081191 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2081191) = 5308416 * k + 3121787 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3121787) = 7962624 * k + 4682681 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 4682681) = 11943936 * k + 7024022 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 7024022) = 5971968 * k + 3512011 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 3512011) = 8957952 * k + 5268017 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 5268017) = 13436928 * k + 7902026 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 7902026) = 6718464 * k + 3951013 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 3951013) = 10077696 * k + 5926520 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5926520) = 5038848 * k + 2963260 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2963260) = 2519424 * k + 1481630 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1481630) = 1259712 * k + 740815 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 740815) = 1889568 * k + 1111223 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1111223) = 2834352 * k + 1666835 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1666835) = 4251528 * k + 2500253 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2500253) = 6377292 * k + 3750380 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 3750380) = 3188646 * k + 1875190 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 1875190) = 1594323 * k + 937595 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (9635 + 16384 * k)) - 1 = 84934656 * k + 49948577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 49948577) = 127401984 * k + 74922866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 74922866) = 63700992 * k + 37461433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 37461433) = 95551488 * k + 56192150 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 56192150) = 47775744 * k + 28096075 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 28096075) = 71663616 * k + 42144113 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 42144113) = 107495424 * k + 63216170 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 63216170) = 53747712 * k + 31608085 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 31608085) = 80621568 * k + 47412128 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 47412128) = 40310784 * k + 23706064 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 23706064) = 20155392 * k + 11853032 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 11853032) = 10077696 * k + 5926516 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 5926516) = 5038848 * k + 2963258 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 2963258) = 2519424 * k + 1481629 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1481629) = 3779136 * k + 2222444 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2222444) = 1889568 * k + 1111222 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1111222) = 944784 * k + 555611 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 555611) = 1417176 * k + 833417 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 833417) = 2125764 * k + 1250126 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1250126) = 1062882 * k + 625063 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 625063) = 1594323 * k + 937595 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_10670 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (10670 + 16384 * k)) = 4782969 * k + 3114929 ∧
    shortcutStep^[20] (9 * (82 + 576 * (10670 + 16384 * k)) - 1) = 4782969 * k + 3114929 := by
  constructor
  · have arg_eq : 82 + 576 * (10670 + 16384 * k) = 9437184 * k + 6146002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6146002) = 4718592 * k + 3073001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3073001) = 7077888 * k + 4609502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4609502) = 3538944 * k + 2304751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2304751) = 5308416 * k + 3457127 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3457127) = 7962624 * k + 5185691 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5185691) = 11943936 * k + 7778537 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 7778537) = 17915904 * k + 11667806 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 11667806) = 8957952 * k + 5833903 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 5833903) = 13436928 * k + 8750855 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 8750855) = 20155392 * k + 13126283 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13126283) = 30233088 * k + 19689425 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 19689425) = 45349632 * k + 29534138 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (45349632 * k + 29534138) = 22674816 * k + 14767069 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 14767069) = 34012224 * k + 22150604 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (34012224 * k + 22150604) = 17006112 * k + 11075302 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (17006112 * k + 11075302) = 8503056 * k + 5537651 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 5537651) = 12754584 * k + 8306477 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 8306477) = 19131876 * k + 12459716 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (19131876 * k + 12459716) = 9565938 * k + 6229858 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (9565938 * k + 6229858) = 4782969 * k + 3114929 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (10670 + 16384 * k)) - 1 = 84934656 * k + 55314017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 55314017) = 127401984 * k + 82971026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 82971026) = 63700992 * k + 41485513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 41485513) = 95551488 * k + 62228270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 62228270) = 47775744 * k + 31114135 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 31114135) = 71663616 * k + 46671203 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 46671203) = 107495424 * k + 70006805 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 70006805) = 161243136 * k + 105010208 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 105010208) = 80621568 * k + 52505104 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 52505104) = 40310784 * k + 26252552 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 26252552) = 20155392 * k + 13126276 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13126276) = 10077696 * k + 6563138 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6563138) = 5038848 * k + 3281569 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3281569) = 7558272 * k + 4922354 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4922354) = 3779136 * k + 2461177 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2461177) = 5668704 * k + 3691766 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3691766) = 2834352 * k + 1845883 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1845883) = 4251528 * k + 2768825 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2768825) = 6377292 * k + 4153238 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 4153238) = 3188646 * k + 2076619 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2076619) = 4782969 * k + 3114929 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_10702 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (10702 + 16384 * k)) = 4782969 * k + 3124271 ∧
    shortcutStep^[20] (9 * (82 + 576 * (10702 + 16384 * k)) - 1) = 4782969 * k + 3124271 := by
  constructor
  · have arg_eq : 82 + 576 * (10702 + 16384 * k) = 9437184 * k + 6164434 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6164434) = 4718592 * k + 3082217 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3082217) = 7077888 * k + 4623326 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4623326) = 3538944 * k + 2311663 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2311663) = 5308416 * k + 3467495 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3467495) = 7962624 * k + 5201243 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5201243) = 11943936 * k + 7801865 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 7801865) = 17915904 * k + 11702798 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 11702798) = 8957952 * k + 5851399 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 5851399) = 13436928 * k + 8777099 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 8777099) = 20155392 * k + 13165649 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13165649) = 30233088 * k + 19748474 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 19748474) = 15116544 * k + 9874237 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 9874237) = 22674816 * k + 14811356 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (22674816 * k + 14811356) = 11337408 * k + 7405678 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 7405678) = 5668704 * k + 3702839 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3702839) = 8503056 * k + 5554259 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 5554259) = 12754584 * k + 8331389 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 8331389) = 19131876 * k + 12497084 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (19131876 * k + 12497084) = 9565938 * k + 6248542 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (9565938 * k + 6248542) = 4782969 * k + 3124271 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (10702 + 16384 * k)) - 1 = 84934656 * k + 55479905 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 55479905) = 127401984 * k + 83219858 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 83219858) = 63700992 * k + 41609929 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 41609929) = 95551488 * k + 62414894 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 62414894) = 47775744 * k + 31207447 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 31207447) = 71663616 * k + 46811171 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 46811171) = 107495424 * k + 70216757 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 70216757) = 161243136 * k + 105325136 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 105325136) = 80621568 * k + 52662568 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 52662568) = 40310784 * k + 26331284 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 26331284) = 20155392 * k + 13165642 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13165642) = 10077696 * k + 6582821 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6582821) = 15116544 * k + 9874232 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 9874232) = 7558272 * k + 4937116 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 4937116) = 3779136 * k + 2468558 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2468558) = 1889568 * k + 1234279 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1234279) = 2834352 * k + 1851419 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1851419) = 4251528 * k + 2777129 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2777129) = 6377292 * k + 4165694 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 4165694) = 3188646 * k + 2082847 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2082847) = 4782969 * k + 3124271 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11043 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11043 + 16384 * k)) = 4782969 * k + 3223820 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11043 + 16384 * k)) - 1) = 4782969 * k + 3223820 := by
  constructor
  · have arg_eq : 82 + 576 * (11043 + 16384 * k) = 9437184 * k + 6360850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6360850) = 4718592 * k + 3180425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3180425) = 7077888 * k + 4770638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4770638) = 3538944 * k + 2385319 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2385319) = 5308416 * k + 3577979 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3577979) = 7962624 * k + 5366969 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5366969) = 11943936 * k + 8050454 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8050454) = 5971968 * k + 4025227 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4025227) = 8957952 * k + 6037841 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 6037841) = 13436928 * k + 9056762 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9056762) = 6718464 * k + 4528381 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4528381) = 10077696 * k + 6792572 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6792572) = 5038848 * k + 3396286 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3396286) = 2519424 * k + 1698143 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1698143) = 3779136 * k + 2547215 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2547215) = 5668704 * k + 3820823 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3820823) = 8503056 * k + 5731235 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (8503056 * k + 5731235) = 12754584 * k + 8596853 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (12754584 * k + 8596853) = 19131876 * k + 12895280 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (19131876 * k + 12895280) = 9565938 * k + 6447640 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (9565938 * k + 6447640) = 4782969 * k + 3223820 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11043 + 16384 * k)) - 1 = 84934656 * k + 57247649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 57247649) = 127401984 * k + 85871474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 85871474) = 63700992 * k + 42935737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 42935737) = 95551488 * k + 64403606 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 64403606) = 47775744 * k + 32201803 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 32201803) = 71663616 * k + 48302705 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 48302705) = 107495424 * k + 72454058 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 72454058) = 53747712 * k + 36227029 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 36227029) = 80621568 * k + 54340544 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 54340544) = 40310784 * k + 27170272 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 27170272) = 20155392 * k + 13585136 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13585136) = 10077696 * k + 6792568 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6792568) = 5038848 * k + 3396284 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3396284) = 2519424 * k + 1698142 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1698142) = 1259712 * k + 849071 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 849071) = 1889568 * k + 1273607 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1273607) = 2834352 * k + 1910411 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1910411) = 4251528 * k + 2865617 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (4251528 * k + 2865617) = 6377292 * k + 4298426 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (6377292 * k + 4298426) = 3188646 * k + 2149213 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (3188646 * k + 2149213) = 4782969 * k + 3223820 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11081 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11081 + 16384 * k)) = 531441 * k + 359435 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11081 + 16384 * k)) - 1) = 531441 * k + 359435 := by
  constructor
  · have arg_eq : 82 + 576 * (11081 + 16384 * k) = 9437184 * k + 6382738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6382738) = 4718592 * k + 3191369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3191369) = 7077888 * k + 4787054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4787054) = 3538944 * k + 2393527 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2393527) = 5308416 * k + 3590291 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3590291) = 7962624 * k + 5385437 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5385437) = 11943936 * k + 8078156 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8078156) = 5971968 * k + 4039078 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4039078) = 2985984 * k + 2019539 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2019539) = 4478976 * k + 3029309 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3029309) = 6718464 * k + 4543964 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4543964) = 3359232 * k + 2271982 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2271982) = 1679616 * k + 1135991 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1135991) = 2519424 * k + 1703987 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1703987) = 3779136 * k + 2555981 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2555981) = 5668704 * k + 3833972 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3833972) = 2834352 * k + 1916986 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1916986) = 1417176 * k + 958493 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 958493) = 2125764 * k + 1437740 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1437740) = 1062882 * k + 718870 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 718870) = 531441 * k + 359435 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11081 + 16384 * k)) - 1 = 84934656 * k + 57444641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 57444641) = 127401984 * k + 86166962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 86166962) = 63700992 * k + 43083481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 43083481) = 95551488 * k + 64625222 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 64625222) = 47775744 * k + 32312611 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 32312611) = 71663616 * k + 48468917 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 48468917) = 107495424 * k + 72703376 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 72703376) = 53747712 * k + 36351688 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 36351688) = 26873856 * k + 18175844 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 18175844) = 13436928 * k + 9087922 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9087922) = 6718464 * k + 4543961 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4543961) = 10077696 * k + 6815942 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6815942) = 5038848 * k + 3407971 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3407971) = 7558272 * k + 5111957 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5111957) = 11337408 * k + 7667936 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 7667936) = 5668704 * k + 3833968 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3833968) = 2834352 * k + 1916984 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1916984) = 1417176 * k + 958492 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 958492) = 708588 * k + 479246 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 479246) = 354294 * k + 239623 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 239623) = 531441 * k + 359435 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11225 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11225 + 16384 * k)) = 531441 * k + 364106 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11225 + 16384 * k)) - 1) = 531441 * k + 364106 := by
  constructor
  · have arg_eq : 82 + 576 * (11225 + 16384 * k) = 9437184 * k + 6465682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6465682) = 4718592 * k + 3232841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3232841) = 7077888 * k + 4849262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4849262) = 3538944 * k + 2424631 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2424631) = 5308416 * k + 3636947 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3636947) = 7962624 * k + 5455421 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5455421) = 11943936 * k + 8183132 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8183132) = 5971968 * k + 4091566 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4091566) = 2985984 * k + 2045783 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2045783) = 4478976 * k + 3068675 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3068675) = 6718464 * k + 4603013 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4603013) = 10077696 * k + 6904520 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6904520) = 5038848 * k + 3452260 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3452260) = 2519424 * k + 1726130 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1726130) = 1259712 * k + 863065 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 863065) = 1889568 * k + 1294598 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1294598) = 944784 * k + 647299 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 647299) = 1417176 * k + 970949 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 970949) = 2125764 * k + 1456424 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1456424) = 1062882 * k + 728212 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 728212) = 531441 * k + 364106 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11225 + 16384 * k)) - 1 = 84934656 * k + 58191137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 58191137) = 127401984 * k + 87286706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 87286706) = 63700992 * k + 43643353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 43643353) = 95551488 * k + 65465030 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 65465030) = 47775744 * k + 32732515 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 32732515) = 71663616 * k + 49098773 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 49098773) = 107495424 * k + 73648160 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 73648160) = 53747712 * k + 36824080 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 36824080) = 26873856 * k + 18412040 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 18412040) = 13436928 * k + 9206020 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9206020) = 6718464 * k + 4603010 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4603010) = 3359232 * k + 2301505 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2301505) = 5038848 * k + 3452258 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3452258) = 2519424 * k + 1726129 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2519424 * k + 1726129) = 3779136 * k + 2589194 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2589194) = 1889568 * k + 1294597 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1294597) = 2834352 * k + 1941896 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1941896) = 1417176 * k + 970948 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 970948) = 708588 * k + 485474 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 485474) = 354294 * k + 242737 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 242737) = 531441 * k + 364106 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11230 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11230 + 16384 * k)) = 531441 * k + 364268 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11230 + 16384 * k)) - 1) = 531441 * k + 364268 := by
  constructor
  · have arg_eq : 82 + 576 * (11230 + 16384 * k) = 9437184 * k + 6468562 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6468562) = 4718592 * k + 3234281 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3234281) = 7077888 * k + 4851422 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4851422) = 3538944 * k + 2425711 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2425711) = 5308416 * k + 3638567 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3638567) = 7962624 * k + 5457851 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5457851) = 11943936 * k + 8186777 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8186777) = 17915904 * k + 12280166 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (17915904 * k + 12280166) = 8957952 * k + 6140083 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (8957952 * k + 6140083) = 13436928 * k + 9210125 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9210125) = 20155392 * k + 13815188 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13815188) = 10077696 * k + 6907594 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6907594) = 5038848 * k + 3453797 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (5038848 * k + 3453797) = 7558272 * k + 5180696 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5180696) = 3779136 * k + 2590348 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3779136 * k + 2590348) = 1889568 * k + 1295174 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1889568 * k + 1295174) = 944784 * k + 647587 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 647587) = 1417176 * k + 971381 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 971381) = 2125764 * k + 1457072 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1457072) = 1062882 * k + 728536 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 728536) = 531441 * k + 364268 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11230 + 16384 * k)) - 1 = 84934656 * k + 58217057 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 58217057) = 127401984 * k + 87325586 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 87325586) = 63700992 * k + 43662793 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 43662793) = 95551488 * k + 65494190 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 65494190) = 47775744 * k + 32747095 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 32747095) = 71663616 * k + 49120643 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 49120643) = 107495424 * k + 73680965 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 73680965) = 161243136 * k + 110521448 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (161243136 * k + 110521448) = 80621568 * k + 55260724 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (80621568 * k + 55260724) = 40310784 * k + 27630362 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (40310784 * k + 27630362) = 20155392 * k + 13815181 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (20155392 * k + 13815181) = 30233088 * k + 20722772 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (30233088 * k + 20722772) = 15116544 * k + 10361386 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 10361386) = 7558272 * k + 5180693 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5180693) = 11337408 * k + 7771040 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 7771040) = 5668704 * k + 3885520 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3885520) = 2834352 * k + 1942760 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1942760) = 1417176 * k + 971380 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 971380) = 708588 * k + 485690 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 485690) = 354294 * k + 242845 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 242845) = 531441 * k + 364268 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

theorem meet20_11321 (k : ℕ) :
    shortcutStep^[20] (82 + 576 * (11321 + 16384 * k)) = 531441 * k + 367220 ∧
    shortcutStep^[20] (9 * (82 + 576 * (11321 + 16384 * k)) - 1) = 531441 * k + 367220 := by
  constructor
  · have arg_eq : 82 + 576 * (11321 + 16384 * k) = 9437184 * k + 6520978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (9437184 * k + 6520978) = 4718592 * k + 3260489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (4718592 * k + 3260489) = 7077888 * k + 4890734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (7077888 * k + 4890734) = 3538944 * k + 2445367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (3538944 * k + 2445367) = 5308416 * k + 3668051 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (5308416 * k + 3668051) = 7962624 * k + 5502077 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (7962624 * k + 5502077) = 11943936 * k + 8253116 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (11943936 * k + 8253116) = 5971968 * k + 4126558 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (5971968 * k + 4126558) = 2985984 * k + 2063279 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (2985984 * k + 2063279) = 4478976 * k + 3094919 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (4478976 * k + 3094919) = 6718464 * k + 4642379 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4642379) = 10077696 * k + 6963569 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (10077696 * k + 6963569) = 15116544 * k + 10445354 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (15116544 * k + 10445354) = 7558272 * k + 5222677 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (7558272 * k + 5222677) = 11337408 * k + 7834016 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (11337408 * k + 7834016) = 5668704 * k + 3917008 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5668704 * k + 3917008) = 2834352 * k + 1958504 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2834352 * k + 1958504) = 1417176 * k + 979252 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 979252) = 708588 * k + 489626 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (708588 * k + 489626) = 354294 * k + 244813 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (354294 * k + 244813) = 531441 * k + 367220 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  · have arg_eq : 9 * (82 + 576 * (11321 + 16384 * k)) - 1 = 84934656 * k + 58688801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (84934656 * k + 58688801) = 127401984 * k + 88033202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (127401984 * k + 88033202) = 63700992 * k + 44016601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (63700992 * k + 44016601) = 95551488 * k + 66024902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (95551488 * k + 66024902) = 47775744 * k + 33012451 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (47775744 * k + 33012451) = 71663616 * k + 49518677 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (71663616 * k + 49518677) = 107495424 * k + 74278016 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (107495424 * k + 74278016) = 53747712 * k + 37139008 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (53747712 * k + 37139008) = 26873856 * k + 18569504 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (26873856 * k + 18569504) = 13436928 * k + 9284752 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (13436928 * k + 9284752) = 6718464 * k + 4642376 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (6718464 * k + 4642376) = 3359232 * k + 2321188 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (3359232 * k + 2321188) = 1679616 * k + 1160594 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1679616 * k + 1160594) = 839808 * k + 580297 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (839808 * k + 580297) = 1259712 * k + 870446 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1259712 * k + 870446) = 629856 * k + 435223 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (629856 * k + 435223) = 944784 * k + 652835 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (944784 * k + 652835) = 1417176 * k + 979253 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (1417176 * k + 979253) = 2125764 * k + 1468880 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2125764 * k + 1468880) = 1062882 * k + 734440 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1062882 * k + 734440) = 531441 * k + 367220 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end CollatzConjecture.QBDirectMeeting20C
