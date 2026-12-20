import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, C: new classes mod 32768

lean-e, 2026-12-16. Shard C of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21C

open CollatzConjecture.QBDirectMeeting

theorem meet21_7935 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (7935 + 32768 * k)) = 1594323 * k + 386084 ∧
    shortcutStep^[21] (9 * (82 + 576 * (7935 + 32768 * k)) - 1) = 1594323 * k + 386084 := by
  constructor
  · have arg_eq : 82 + 576 * (7935 + 32768 * k) = 18874368 * k + 4570642 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4570642) = 9437184 * k + 2285321 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2285321) = 14155776 * k + 3427982 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3427982) = 7077888 * k + 1713991 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1713991) = 10616832 * k + 2570987 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2570987) = 15925248 * k + 3856481 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 3856481) = 23887872 * k + 5784722 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 5784722) = 11943936 * k + 2892361 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 2892361) = 17915904 * k + 4338542 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 4338542) = 8957952 * k + 2169271 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2169271) = 13436928 * k + 3253907 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3253907) = 20155392 * k + 4880861 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 4880861) = 30233088 * k + 7321292 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 7321292) = 15116544 * k + 3660646 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3660646) = 7558272 * k + 1830323 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1830323) = 11337408 * k + 2745485 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2745485) = 17006112 * k + 4118228 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 4118228) = 8503056 * k + 2059114 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2059114) = 4251528 * k + 1029557 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1029557) = 6377292 * k + 1544336 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1544336) = 3188646 * k + 772168 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 772168) = 1594323 * k + 386084 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (7935 + 32768 * k)) - 1 = 169869312 * k + 41135777 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 41135777) = 254803968 * k + 61703666 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 61703666) = 127401984 * k + 30851833 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 30851833) = 191102976 * k + 46277750 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 46277750) = 95551488 * k + 23138875 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 23138875) = 143327232 * k + 34708313 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 34708313) = 214990848 * k + 52062470 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 52062470) = 107495424 * k + 26031235 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 26031235) = 161243136 * k + 39046853 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 39046853) = 241864704 * k + 58570280 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 58570280) = 120932352 * k + 29285140 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 29285140) = 60466176 * k + 14642570 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 14642570) = 30233088 * k + 7321285 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 7321285) = 45349632 * k + 10981928 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 10981928) = 22674816 * k + 5490964 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 5490964) = 11337408 * k + 2745482 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2745482) = 5668704 * k + 1372741 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1372741) = 8503056 * k + 2059112 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2059112) = 4251528 * k + 1029556 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1029556) = 2125764 * k + 514778 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 514778) = 1062882 * k + 257389 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 257389) = 1594323 * k + 386084 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_8425 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (8425 + 32768 * k)) = 1594323 * k + 409925 ∧
    shortcutStep^[21] (9 * (82 + 576 * (8425 + 32768 * k)) - 1) = 1594323 * k + 409925 := by
  constructor
  · have arg_eq : 82 + 576 * (8425 + 32768 * k) = 18874368 * k + 4852882 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 4852882) = 9437184 * k + 2426441 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2426441) = 14155776 * k + 3639662 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3639662) = 7077888 * k + 1819831 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1819831) = 10616832 * k + 2729747 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2729747) = 15925248 * k + 4094621 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4094621) = 23887872 * k + 6141932 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6141932) = 11943936 * k + 3070966 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3070966) = 5971968 * k + 1535483 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1535483) = 8957952 * k + 2303225 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2303225) = 13436928 * k + 3454838 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3454838) = 6718464 * k + 1727419 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1727419) = 10077696 * k + 2591129 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2591129) = 15116544 * k + 3886694 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3886694) = 7558272 * k + 1943347 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1943347) = 11337408 * k + 2915021 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2915021) = 17006112 * k + 4372532 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 4372532) = 8503056 * k + 2186266 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2186266) = 4251528 * k + 1093133 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1093133) = 6377292 * k + 1639700 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1639700) = 3188646 * k + 819850 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 819850) = 1594323 * k + 409925 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (8425 + 32768 * k)) - 1 = 169869312 * k + 43675937 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 43675937) = 254803968 * k + 65513906 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 65513906) = 127401984 * k + 32756953 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 32756953) = 191102976 * k + 49135430 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 49135430) = 95551488 * k + 24567715 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 24567715) = 143327232 * k + 36851573 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 36851573) = 214990848 * k + 55277360 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 55277360) = 107495424 * k + 27638680 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 27638680) = 53747712 * k + 13819340 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 13819340) = 26873856 * k + 6909670 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 6909670) = 13436928 * k + 3454835 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3454835) = 20155392 * k + 5182253 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5182253) = 30233088 * k + 7773380 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 7773380) = 15116544 * k + 3886690 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 3886690) = 7558272 * k + 1943345 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 1943345) = 11337408 * k + 2915018 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 2915018) = 5668704 * k + 1457509 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1457509) = 8503056 * k + 2186264 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2186264) = 4251528 * k + 1093132 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1093132) = 2125764 * k + 546566 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 546566) = 1062882 * k + 273283 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 273283) = 1594323 * k + 409925 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_8681 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (8681 + 32768 * k)) = 1594323 * k + 422381 ∧
    shortcutStep^[21] (9 * (82 + 576 * (8681 + 32768 * k)) - 1) = 1594323 * k + 422381 := by
  constructor
  · have arg_eq : 82 + 576 * (8681 + 32768 * k) = 18874368 * k + 5000338 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5000338) = 9437184 * k + 2500169 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2500169) = 14155776 * k + 3750254 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3750254) = 7077888 * k + 1875127 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1875127) = 10616832 * k + 2812691 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2812691) = 15925248 * k + 4219037 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4219037) = 23887872 * k + 6328556 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6328556) = 11943936 * k + 3164278 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3164278) = 5971968 * k + 1582139 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 1582139) = 8957952 * k + 2373209 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2373209) = 13436928 * k + 3559814 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3559814) = 6718464 * k + 1779907 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1779907) = 10077696 * k + 2669861 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2669861) = 15116544 * k + 4004792 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4004792) = 7558272 * k + 2002396 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2002396) = 3779136 * k + 1001198 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1001198) = 1889568 * k + 500599 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 500599) = 2834352 * k + 750899 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 750899) = 4251528 * k + 1126349 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1126349) = 6377292 * k + 1689524 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1689524) = 3188646 * k + 844762 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 844762) = 1594323 * k + 422381 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (8681 + 32768 * k)) - 1 = 169869312 * k + 45003041 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 45003041) = 254803968 * k + 67504562 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 67504562) = 127401984 * k + 33752281 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 33752281) = 191102976 * k + 50628422 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 50628422) = 95551488 * k + 25314211 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25314211) = 143327232 * k + 37971317 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 37971317) = 214990848 * k + 56956976 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 56956976) = 107495424 * k + 28478488 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 28478488) = 53747712 * k + 14239244 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 14239244) = 26873856 * k + 7119622 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7119622) = 13436928 * k + 3559811 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3559811) = 20155392 * k + 5339717 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5339717) = 30233088 * k + 8009576 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 8009576) = 15116544 * k + 4004788 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4004788) = 7558272 * k + 2002394 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2002394) = 3779136 * k + 1001197 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1001197) = 5668704 * k + 1501796 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1501796) = 2834352 * k + 750898 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 750898) = 1417176 * k + 375449 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 375449) = 2125764 * k + 563174 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 563174) = 1062882 * k + 281587 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 281587) = 1594323 * k + 422381 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_8686 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (8686 + 32768 * k)) = 1594323 * k + 422624 ∧
    shortcutStep^[21] (9 * (82 + 576 * (8686 + 32768 * k)) - 1) = 1594323 * k + 422624 := by
  constructor
  · have arg_eq : 82 + 576 * (8686 + 32768 * k) = 18874368 * k + 5003218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5003218) = 9437184 * k + 2501609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2501609) = 14155776 * k + 3752414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3752414) = 7077888 * k + 1876207 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1876207) = 10616832 * k + 2814311 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2814311) = 15925248 * k + 4221467 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4221467) = 23887872 * k + 6332201 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6332201) = 35831808 * k + 9498302 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 9498302) = 17915904 * k + 4749151 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 4749151) = 26873856 * k + 7123727 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7123727) = 40310784 * k + 10685591 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 10685591) = 60466176 * k + 16028387 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 16028387) = 90699264 * k + 24042581 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 24042581) = 136048896 * k + 36063872 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (136048896 * k + 36063872) = 68024448 * k + 18031936 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 18031936) = 34012224 * k + 9015968 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 9015968) = 17006112 * k + 4507984 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 4507984) = 8503056 * k + 2253992 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2253992) = 4251528 * k + 1126996 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1126996) = 2125764 * k + 563498 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 563498) = 1062882 * k + 281749 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 281749) = 1594323 * k + 422624 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (8686 + 32768 * k)) - 1 = 169869312 * k + 45028961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 45028961) = 254803968 * k + 67543442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 67543442) = 127401984 * k + 33771721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 33771721) = 191102976 * k + 50657582 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 50657582) = 95551488 * k + 25328791 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25328791) = 143327232 * k + 37993187 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 37993187) = 214990848 * k + 56989781 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 56989781) = 322486272 * k + 85484672 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 85484672) = 161243136 * k + 42742336 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 42742336) = 80621568 * k + 21371168 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 21371168) = 40310784 * k + 10685584 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 10685584) = 20155392 * k + 5342792 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 5342792) = 10077696 * k + 2671396 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2671396) = 5038848 * k + 1335698 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1335698) = 2519424 * k + 667849 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 667849) = 3779136 * k + 1001774 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1001774) = 1889568 * k + 500887 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 500887) = 2834352 * k + 751331 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 751331) = 4251528 * k + 1126997 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1126997) = 6377292 * k + 1690496 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1690496) = 3188646 * k + 845248 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 845248) = 1594323 * k + 422624 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_8755 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (8755 + 32768 * k)) = 1594323 * k + 425981 ∧
    shortcutStep^[21] (9 * (82 + 576 * (8755 + 32768 * k)) - 1) = 1594323 * k + 425981 := by
  constructor
  · have arg_eq : 82 + 576 * (8755 + 32768 * k) = 18874368 * k + 5042962 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5042962) = 9437184 * k + 2521481 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2521481) = 14155776 * k + 3782222 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3782222) = 7077888 * k + 1891111 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1891111) = 10616832 * k + 2836667 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2836667) = 15925248 * k + 4255001 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4255001) = 23887872 * k + 6382502 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6382502) = 11943936 * k + 3191251 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3191251) = 17915904 * k + 4786877 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 4786877) = 26873856 * k + 7180316 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7180316) = 13436928 * k + 3590158 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3590158) = 6718464 * k + 1795079 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1795079) = 10077696 * k + 2692619 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 2692619) = 15116544 * k + 4038929 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4038929) = 22674816 * k + 6058394 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 6058394) = 11337408 * k + 3029197 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3029197) = 17006112 * k + 4543796 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 4543796) = 8503056 * k + 2271898 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2271898) = 4251528 * k + 1135949 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1135949) = 6377292 * k + 1703924 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1703924) = 3188646 * k + 851962 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 851962) = 1594323 * k + 425981 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (8755 + 32768 * k)) - 1 = 169869312 * k + 45386657 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 45386657) = 254803968 * k + 68079986 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 68079986) = 127401984 * k + 34039993 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 34039993) = 191102976 * k + 51059990 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 51059990) = 95551488 * k + 25529995 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 25529995) = 143327232 * k + 38294993 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 38294993) = 214990848 * k + 57442490 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 57442490) = 107495424 * k + 28721245 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 28721245) = 161243136 * k + 43081868 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 43081868) = 80621568 * k + 21540934 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 21540934) = 40310784 * k + 10770467 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 10770467) = 60466176 * k + 16155701 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 16155701) = 90699264 * k + 24233552 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 24233552) = 45349632 * k + 12116776 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 12116776) = 22674816 * k + 6058388 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 6058388) = 11337408 * k + 3029194 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3029194) = 5668704 * k + 1514597 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1514597) = 8503056 * k + 2271896 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2271896) = 4251528 * k + 1135948 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1135948) = 2125764 * k + 567974 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 567974) = 1062882 * k + 283987 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 283987) = 1594323 * k + 425981 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_8979 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (8979 + 32768 * k)) = 1594323 * k + 436880 ∧
    shortcutStep^[21] (9 * (82 + 576 * (8979 + 32768 * k)) - 1) = 1594323 * k + 436880 := by
  constructor
  · have arg_eq : 82 + 576 * (8979 + 32768 * k) = 18874368 * k + 5171986 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5171986) = 9437184 * k + 2585993 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2585993) = 14155776 * k + 3878990 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 3878990) = 7077888 * k + 1939495 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 1939495) = 10616832 * k + 2909243 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 2909243) = 15925248 * k + 4363865 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4363865) = 23887872 * k + 6545798 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6545798) = 11943936 * k + 3272899 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3272899) = 17915904 * k + 4909349 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 4909349) = 26873856 * k + 7364024 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7364024) = 13436928 * k + 3682012 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3682012) = 6718464 * k + 1841006 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1841006) = 3359232 * k + 920503 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 920503) = 5038848 * k + 1380755 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1380755) = 7558272 * k + 2071133 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2071133) = 11337408 * k + 3106700 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3106700) = 5668704 * k + 1553350 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1553350) = 2834352 * k + 776675 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 776675) = 4251528 * k + 1165013 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1165013) = 6377292 * k + 1747520 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1747520) = 3188646 * k + 873760 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 873760) = 1594323 * k + 436880 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (8979 + 32768 * k)) - 1 = 169869312 * k + 46547873 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 46547873) = 254803968 * k + 69821810 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 69821810) = 127401984 * k + 34910905 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 34910905) = 191102976 * k + 52366358 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 52366358) = 95551488 * k + 26183179 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 26183179) = 143327232 * k + 39274769 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 39274769) = 214990848 * k + 58912154 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 58912154) = 107495424 * k + 29456077 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 29456077) = 161243136 * k + 44184116 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 44184116) = 80621568 * k + 22092058 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 22092058) = 40310784 * k + 11046029 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 11046029) = 60466176 * k + 16569044 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 16569044) = 30233088 * k + 8284522 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 8284522) = 15116544 * k + 4142261 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4142261) = 22674816 * k + 6213392 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 6213392) = 11337408 * k + 3106696 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3106696) = 5668704 * k + 1553348 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1553348) = 2834352 * k + 776674 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 776674) = 1417176 * k + 388337 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 388337) = 2125764 * k + 582506 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 582506) = 1062882 * k + 291253 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 291253) = 1594323 * k + 436880 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_9363 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (9363 + 32768 * k)) = 1594323 * k + 455564 ∧
    shortcutStep^[21] (9 * (82 + 576 * (9363 + 32768 * k)) - 1) = 1594323 * k + 455564 := by
  constructor
  · have arg_eq : 82 + 576 * (9363 + 32768 * k) = 18874368 * k + 5393170 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5393170) = 9437184 * k + 2696585 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2696585) = 14155776 * k + 4044878 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4044878) = 7077888 * k + 2022439 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2022439) = 10616832 * k + 3033659 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3033659) = 15925248 * k + 4550489 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4550489) = 23887872 * k + 6825734 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 6825734) = 11943936 * k + 3412867 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3412867) = 17915904 * k + 5119301 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 5119301) = 26873856 * k + 7678952 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 7678952) = 13436928 * k + 3839476 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 3839476) = 6718464 * k + 1919738 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 1919738) = 3359232 * k + 959869 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 959869) = 5038848 * k + 1439804 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1439804) = 2519424 * k + 719902 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 719902) = 1259712 * k + 359951 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 359951) = 1889568 * k + 539927 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 539927) = 2834352 * k + 809891 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 809891) = 4251528 * k + 1214837 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1214837) = 6377292 * k + 1822256 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1822256) = 3188646 * k + 911128 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 911128) = 1594323 * k + 455564 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (9363 + 32768 * k)) - 1 = 169869312 * k + 48538529 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 48538529) = 254803968 * k + 72807794 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 72807794) = 127401984 * k + 36403897 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 36403897) = 191102976 * k + 54605846 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 54605846) = 95551488 * k + 27302923 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 27302923) = 143327232 * k + 40954385 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 40954385) = 214990848 * k + 61431578 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 61431578) = 107495424 * k + 30715789 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 30715789) = 161243136 * k + 46073684 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 46073684) = 80621568 * k + 23036842 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 23036842) = 40310784 * k + 11518421 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 11518421) = 60466176 * k + 17277632 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 17277632) = 30233088 * k + 8638816 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 8638816) = 15116544 * k + 4319408 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4319408) = 7558272 * k + 2159704 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2159704) = 3779136 * k + 1079852 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1079852) = 1889568 * k + 539926 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 539926) = 944784 * k + 269963 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 269963) = 1417176 * k + 404945 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 404945) = 2125764 * k + 607418 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 607418) = 1062882 * k + 303709 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 303709) = 1594323 * k + 455564 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_9767 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (9767 + 32768 * k)) = 1594323 * k + 475220 ∧
    shortcutStep^[21] (9 * (82 + 576 * (9767 + 32768 * k)) - 1) = 1594323 * k + 475220 := by
  constructor
  · have arg_eq : 82 + 576 * (9767 + 32768 * k) = 18874368 * k + 5625874 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5625874) = 9437184 * k + 2812937 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2812937) = 14155776 * k + 4219406 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4219406) = 7077888 * k + 2109703 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2109703) = 10616832 * k + 3164555 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3164555) = 15925248 * k + 4746833 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4746833) = 23887872 * k + 7120250 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 7120250) = 11943936 * k + 3560125 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3560125) = 17915904 * k + 5340188 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 5340188) = 8957952 * k + 2670094 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 2670094) = 4478976 * k + 1335047 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1335047) = 6718464 * k + 2002571 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2002571) = 10077696 * k + 3003857 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3003857) = 15116544 * k + 4505786 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4505786) = 7558272 * k + 2252893 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2252893) = 11337408 * k + 3379340 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3379340) = 5668704 * k + 1689670 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1689670) = 2834352 * k + 844835 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 844835) = 4251528 * k + 1267253 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1267253) = 6377292 * k + 1900880 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1900880) = 3188646 * k + 950440 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 950440) = 1594323 * k + 475220 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (9767 + 32768 * k)) - 1 = 169869312 * k + 50632865 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 50632865) = 254803968 * k + 75949298 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 75949298) = 127401984 * k + 37974649 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 37974649) = 191102976 * k + 56961974 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 56961974) = 95551488 * k + 28480987 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 28480987) = 143327232 * k + 42721481 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 42721481) = 214990848 * k + 64082222 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 64082222) = 107495424 * k + 32041111 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 32041111) = 161243136 * k + 48061667 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 48061667) = 241864704 * k + 72092501 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (241864704 * k + 72092501) = 362797056 * k + 108138752 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (362797056 * k + 108138752) = 181398528 * k + 54069376 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (181398528 * k + 54069376) = 90699264 * k + 27034688 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 27034688) = 45349632 * k + 13517344 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 13517344) = 22674816 * k + 6758672 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 6758672) = 11337408 * k + 3379336 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3379336) = 5668704 * k + 1689668 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1689668) = 2834352 * k + 844834 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 844834) = 1417176 * k + 422417 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 422417) = 2125764 * k + 633626 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 633626) = 1062882 * k + 316813 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 316813) = 1594323 * k + 475220 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_9891 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (9891 + 32768 * k)) = 531441 * k + 160418 ∧
    shortcutStep^[21] (9 * (82 + 576 * (9891 + 32768 * k)) - 1) = 531441 * k + 160418 := by
  constructor
  · have arg_eq : 82 + 576 * (9891 + 32768 * k) = 18874368 * k + 5697298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5697298) = 9437184 * k + 2848649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2848649) = 14155776 * k + 4272974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4272974) = 7077888 * k + 2136487 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2136487) = 10616832 * k + 3204731 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3204731) = 15925248 * k + 4807097 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4807097) = 23887872 * k + 7210646 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 7210646) = 11943936 * k + 3605323 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 3605323) = 17915904 * k + 5407985 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 5407985) = 26873856 * k + 8111978 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 8111978) = 13436928 * k + 4055989 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4055989) = 20155392 * k + 6083984 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 6083984) = 10077696 * k + 3041992 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3041992) = 5038848 * k + 1520996 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1520996) = 2519424 * k + 760498 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 760498) = 1259712 * k + 380249 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 380249) = 1889568 * k + 570374 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 570374) = 944784 * k + 285187 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 285187) = 1417176 * k + 427781 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 427781) = 2125764 * k + 641672 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 641672) = 1062882 * k + 320836 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 320836) = 531441 * k + 160418 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (9891 + 32768 * k)) - 1 = 169869312 * k + 51275681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 51275681) = 254803968 * k + 76913522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 76913522) = 127401984 * k + 38456761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 38456761) = 191102976 * k + 57685142 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 57685142) = 95551488 * k + 28842571 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 28842571) = 143327232 * k + 43263857 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 43263857) = 214990848 * k + 64895786 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 64895786) = 107495424 * k + 32447893 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 32447893) = 161243136 * k + 48671840 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 48671840) = 80621568 * k + 24335920 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 24335920) = 40310784 * k + 12167960 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 12167960) = 20155392 * k + 6083980 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 6083980) = 10077696 * k + 3041990 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3041990) = 5038848 * k + 1520995 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1520995) = 7558272 * k + 2281493 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2281493) = 11337408 * k + 3422240 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3422240) = 5668704 * k + 1711120 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1711120) = 2834352 * k + 855560 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 855560) = 1417176 * k + 427780 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 427780) = 708588 * k + 213890 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 213890) = 354294 * k + 106945 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 106945) = 531441 * k + 160418 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_10022 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (10022 + 32768 * k)) = 4782969 * k + 1462880 ∧
    shortcutStep^[21] (9 * (82 + 576 * (10022 + 32768 * k)) - 1) = 4782969 * k + 1462880 := by
  constructor
  · have arg_eq : 82 + 576 * (10022 + 32768 * k) = 18874368 * k + 5772754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 5772754) = 9437184 * k + 2886377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 2886377) = 14155776 * k + 4329566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4329566) = 7077888 * k + 2164783 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2164783) = 10616832 * k + 3247175 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3247175) = 15925248 * k + 4870763 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 4870763) = 23887872 * k + 7306145 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 7306145) = 35831808 * k + 10959218 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 10959218) = 17915904 * k + 5479609 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 5479609) = 26873856 * k + 8219414 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 8219414) = 13436928 * k + 4109707 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4109707) = 20155392 * k + 6164561 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 6164561) = 30233088 * k + 9246842 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 9246842) = 15116544 * k + 4623421 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4623421) = 22674816 * k + 6935132 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 6935132) = 11337408 * k + 3467566 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3467566) = 5668704 * k + 1733783 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1733783) = 8503056 * k + 2600675 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 2600675) = 12754584 * k + 3901013 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 3901013) = 19131876 * k + 5851520 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 5851520) = 9565938 * k + 2925760 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 2925760) = 4782969 * k + 1462880 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (10022 + 32768 * k)) - 1 = 169869312 * k + 51954785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 51954785) = 254803968 * k + 77932178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 77932178) = 127401984 * k + 38966089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 38966089) = 191102976 * k + 58449134 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 58449134) = 95551488 * k + 29224567 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 29224567) = 143327232 * k + 43836851 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 43836851) = 214990848 * k + 65755277 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 65755277) = 322486272 * k + 98632916 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 98632916) = 161243136 * k + 49316458 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 49316458) = 80621568 * k + 24658229 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 24658229) = 120932352 * k + 36987344 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 36987344) = 60466176 * k + 18493672 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 18493672) = 30233088 * k + 9246836 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 9246836) = 15116544 * k + 4623418 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 4623418) = 7558272 * k + 2311709 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2311709) = 11337408 * k + 3467564 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3467564) = 5668704 * k + 1733782 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1733782) = 2834352 * k + 866891 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 866891) = 4251528 * k + 1300337 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1300337) = 6377292 * k + 1950506 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 1950506) = 3188646 * k + 975253 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 975253) = 4782969 * k + 1462880 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_11073 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11073 + 32768 * k)) = 531441 * k + 179588 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11073 + 32768 * k)) - 1) = 531441 * k + 179588 := by
  constructor
  · have arg_eq : 82 + 576 * (11073 + 32768 * k) = 18874368 * k + 6378130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6378130) = 9437184 * k + 3189065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3189065) = 14155776 * k + 4783598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4783598) = 7077888 * k + 2391799 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2391799) = 10616832 * k + 3587699 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3587699) = 15925248 * k + 5381549 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5381549) = 23887872 * k + 8072324 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8072324) = 11943936 * k + 4036162 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4036162) = 5971968 * k + 2018081 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2018081) = 8957952 * k + 3027122 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 3027122) = 4478976 * k + 1513561 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 1513561) = 6718464 * k + 2270342 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2270342) = 3359232 * k + 1135171 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 1135171) = 5038848 * k + 1702757 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 1702757) = 7558272 * k + 2554136 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2554136) = 3779136 * k + 1277068 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 1277068) = 1889568 * k + 638534 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 638534) = 944784 * k + 319267 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 319267) = 1417176 * k + 478901 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 478901) = 2125764 * k + 718352 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 718352) = 1062882 * k + 359176 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 359176) = 531441 * k + 179588 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11073 + 32768 * k)) - 1 = 169869312 * k + 57403169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 57403169) = 254803968 * k + 86104754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 86104754) = 127401984 * k + 43052377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 43052377) = 191102976 * k + 64578566 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 64578566) = 95551488 * k + 32289283 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 32289283) = 143327232 * k + 48433925 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 48433925) = 214990848 * k + 72650888 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 72650888) = 107495424 * k + 36325444 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 36325444) = 53747712 * k + 18162722 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 18162722) = 26873856 * k + 9081361 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9081361) = 40310784 * k + 13622042 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 13622042) = 20155392 * k + 6811021 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 6811021) = 30233088 * k + 10216532 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 10216532) = 15116544 * k + 5108266 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5108266) = 7558272 * k + 2554133 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2554133) = 11337408 * k + 3831200 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 3831200) = 5668704 * k + 1915600 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 1915600) = 2834352 * k + 957800 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 957800) = 1417176 * k + 478900 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 478900) = 708588 * k + 239450 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 239450) = 354294 * k + 119725 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 119725) = 531441 * k + 179588 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_11566 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11566 + 32768 * k)) = 4782969 * k + 1688249 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11566 + 32768 * k)) - 1) = 4782969 * k + 1688249 := by
  constructor
  · have arg_eq : 82 + 576 * (11566 + 32768 * k) = 18874368 * k + 6662098 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6662098) = 9437184 * k + 3331049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3331049) = 14155776 * k + 4996574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 4996574) = 7077888 * k + 2498287 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2498287) = 10616832 * k + 3747431 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3747431) = 15925248 * k + 5621147 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5621147) = 23887872 * k + 8431721 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8431721) = 35831808 * k + 12647582 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 12647582) = 17915904 * k + 6323791 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 6323791) = 26873856 * k + 9485687 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9485687) = 40310784 * k + 14228531 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14228531) = 60466176 * k + 21342797 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 21342797) = 90699264 * k + 32014196 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 32014196) = 45349632 * k + 16007098 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 16007098) = 22674816 * k + 8003549 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8003549) = 34012224 * k + 12005324 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 12005324) = 17006112 * k + 6002662 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6002662) = 8503056 * k + 3001331 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3001331) = 12754584 * k + 4501997 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 4501997) = 19131876 * k + 6752996 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 6752996) = 9565938 * k + 3376498 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 3376498) = 4782969 * k + 1688249 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11566 + 32768 * k)) - 1 = 169869312 * k + 59958881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 59958881) = 254803968 * k + 89938322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 89938322) = 127401984 * k + 44969161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 44969161) = 191102976 * k + 67453742 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 67453742) = 95551488 * k + 33726871 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 33726871) = 143327232 * k + 50590307 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 50590307) = 214990848 * k + 75885461 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 75885461) = 322486272 * k + 113828192 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 113828192) = 161243136 * k + 56914096 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 56914096) = 80621568 * k + 28457048 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 28457048) = 40310784 * k + 14228524 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14228524) = 20155392 * k + 7114262 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7114262) = 10077696 * k + 3557131 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3557131) = 15116544 * k + 5335697 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5335697) = 22674816 * k + 8003546 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8003546) = 11337408 * k + 4001773 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4001773) = 17006112 * k + 6002660 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6002660) = 8503056 * k + 3001330 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3001330) = 4251528 * k + 1500665 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1500665) = 6377292 * k + 2250998 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2250998) = 3188646 * k + 1125499 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1125499) = 4782969 * k + 1688249 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_11673 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11673 + 32768 * k)) = 1594323 * k + 567956 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11673 + 32768 * k)) - 1) = 1594323 * k + 567956 := by
  constructor
  · have arg_eq : 82 + 576 * (11673 + 32768 * k) = 18874368 * k + 6723730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6723730) = 9437184 * k + 3361865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3361865) = 14155776 * k + 5042798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5042798) = 7077888 * k + 2521399 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2521399) = 10616832 * k + 3782099 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3782099) = 15925248 * k + 5673149 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5673149) = 23887872 * k + 8509724 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8509724) = 11943936 * k + 4254862 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 4254862) = 5971968 * k + 2127431 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 2127431) = 8957952 * k + 3191147 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 3191147) = 13436928 * k + 4786721 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4786721) = 20155392 * k + 7180082 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7180082) = 10077696 * k + 3590041 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3590041) = 15116544 * k + 5385062 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5385062) = 7558272 * k + 2692531 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2692531) = 11337408 * k + 4038797 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4038797) = 17006112 * k + 6058196 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6058196) = 8503056 * k + 3029098 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3029098) = 4251528 * k + 1514549 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1514549) = 6377292 * k + 2271824 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2271824) = 3188646 * k + 1135912 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1135912) = 1594323 * k + 567956 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11673 + 32768 * k)) - 1 = 169869312 * k + 60513569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 60513569) = 254803968 * k + 90770354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 90770354) = 127401984 * k + 45385177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 45385177) = 191102976 * k + 68077766 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 68077766) = 95551488 * k + 34038883 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 34038883) = 143327232 * k + 51058325 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 51058325) = 214990848 * k + 76587488 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 76587488) = 107495424 * k + 38293744 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 38293744) = 53747712 * k + 19146872 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 19146872) = 26873856 * k + 9573436 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9573436) = 13436928 * k + 4786718 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 4786718) = 6718464 * k + 2393359 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 2393359) = 10077696 * k + 3590039 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3590039) = 15116544 * k + 5385059 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5385059) = 22674816 * k + 8077589 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8077589) = 34012224 * k + 12116384 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 12116384) = 17006112 * k + 6058192 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6058192) = 8503056 * k + 3029096 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3029096) = 4251528 * k + 1514548 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1514548) = 2125764 * k + 757274 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 757274) = 1062882 * k + 378637 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 378637) = 1594323 * k + 567956 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_11774 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11774 + 32768 * k)) = 1594323 * k + 572870 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11774 + 32768 * k)) - 1) = 1594323 * k + 572870 := by
  constructor
  · have arg_eq : 82 + 576 * (11774 + 32768 * k) = 18874368 * k + 6781906 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6781906) = 9437184 * k + 3390953 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3390953) = 14155776 * k + 5086430 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5086430) = 7077888 * k + 2543215 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2543215) = 10616832 * k + 3814823 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3814823) = 15925248 * k + 5722235 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5722235) = 23887872 * k + 8583353 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8583353) = 35831808 * k + 12875030 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 12875030) = 17915904 * k + 6437515 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 6437515) = 26873856 * k + 9656273 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9656273) = 40310784 * k + 14484410 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14484410) = 20155392 * k + 7242205 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7242205) = 30233088 * k + 10863308 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 10863308) = 15116544 * k + 5431654 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5431654) = 7558272 * k + 2715827 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2715827) = 11337408 * k + 4073741 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4073741) = 17006112 * k + 6110612 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6110612) = 8503056 * k + 3055306 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3055306) = 4251528 * k + 1527653 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1527653) = 6377292 * k + 2291480 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2291480) = 3188646 * k + 1145740 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1145740) = 1594323 * k + 572870 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11774 + 32768 * k)) - 1 = 169869312 * k + 61037153 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 61037153) = 254803968 * k + 91555730 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 91555730) = 127401984 * k + 45777865 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 45777865) = 191102976 * k + 68666798 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 68666798) = 95551488 * k + 34333399 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 34333399) = 143327232 * k + 51500099 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 51500099) = 214990848 * k + 77250149 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 77250149) = 322486272 * k + 115875224 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 115875224) = 161243136 * k + 57937612 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 57937612) = 80621568 * k + 28968806 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 28968806) = 40310784 * k + 14484403 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14484403) = 60466176 * k + 21726605 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 21726605) = 90699264 * k + 32589908 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 32589908) = 45349632 * k + 16294954 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 16294954) = 22674816 * k + 8147477 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8147477) = 34012224 * k + 12221216 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 12221216) = 17006112 * k + 6110608 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 6110608) = 8503056 * k + 3055304 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3055304) = 4251528 * k + 1527652 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1527652) = 2125764 * k + 763826 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 763826) = 1062882 * k + 381913 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 381913) = 1594323 * k + 572870 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_11870 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (11870 + 32768 * k)) = 1594323 * k + 577541 ∧
    shortcutStep^[21] (9 * (82 + 576 * (11870 + 32768 * k)) - 1) = 1594323 * k + 577541 := by
  constructor
  · have arg_eq : 82 + 576 * (11870 + 32768 * k) = 18874368 * k + 6837202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 6837202) = 9437184 * k + 3418601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 3418601) = 14155776 * k + 5127902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 5127902) = 7077888 * k + 2563951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 2563951) = 10616832 * k + 3845927 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 3845927) = 15925248 * k + 5768891 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 5768891) = 23887872 * k + 8653337 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 8653337) = 35831808 * k + 12980006 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 12980006) = 17915904 * k + 6490003 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 6490003) = 26873856 * k + 9735005 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 9735005) = 40310784 * k + 14602508 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14602508) = 20155392 * k + 7301254 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 7301254) = 10077696 * k + 3650627 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 3650627) = 15116544 * k + 5475941 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5475941) = 22674816 * k + 8213912 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 8213912) = 11337408 * k + 4106956 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4106956) = 5668704 * k + 2053478 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2053478) = 2834352 * k + 1026739 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1026739) = 4251528 * k + 1540109 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1540109) = 6377292 * k + 2310164 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 2310164) = 3188646 * k + 1155082 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 1155082) = 1594323 * k + 577541 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (11870 + 32768 * k)) - 1 = 169869312 * k + 61534817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 61534817) = 254803968 * k + 92302226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 92302226) = 127401984 * k + 46151113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 46151113) = 191102976 * k + 69226670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 69226670) = 95551488 * k + 34613335 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 34613335) = 143327232 * k + 51920003 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 51920003) = 214990848 * k + 77880005 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 77880005) = 322486272 * k + 116820008 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 116820008) = 161243136 * k + 58410004 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 58410004) = 80621568 * k + 29205002 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 29205002) = 40310784 * k + 14602501 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 14602501) = 60466176 * k + 21903752 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 21903752) = 30233088 * k + 10951876 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 10951876) = 15116544 * k + 5475938 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 5475938) = 7558272 * k + 2737969 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 2737969) = 11337408 * k + 4106954 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 4106954) = 5668704 * k + 2053477 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 2053477) = 8503056 * k + 3080216 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 3080216) = 4251528 * k + 1540108 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 1540108) = 2125764 * k + 770054 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 770054) = 1062882 * k + 385027 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 385027) = 1594323 * k + 577541 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21C
