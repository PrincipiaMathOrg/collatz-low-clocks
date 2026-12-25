import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 22, M: new classes mod 65536

lean-e, 2026-12-16. Shard M of the 251 new exactly-22 classes
mod 65536 (1383 total with t<=21 lifts; completeness script-only
audit/gen_lean_e_paid22.py + n-fd309b2d65, not asserted in Lean).
Each class meets at t=22 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty22 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting22M

open CollatzConjecture.QBDirectMeeting

theorem meet22_44429 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (44429 + 65536 * k)) = 1594323 * k + 1080848 ∧
    shortcutStep^[22] (9 * (82 + 576 * (44429 + 65536 * k)) - 1) = 1594323 * k + 1080848 := by
  constructor
  · have arg_eq : 82 + 576 * (44429 + 65536 * k) = 37748736 * k + 25591186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25591186) = 18874368 * k + 12795593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12795593) = 28311552 * k + 19193390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19193390) = 14155776 * k + 9596695 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9596695) = 21233664 * k + 14395043 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14395043) = 31850496 * k + 21592565 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21592565) = 47775744 * k + 32388848 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 32388848) = 23887872 * k + 16194424 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 16194424) = 11943936 * k + 8097212 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8097212) = 5971968 * k + 4048606 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4048606) = 2985984 * k + 2024303 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2024303) = 4478976 * k + 3036455 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3036455) = 6718464 * k + 4554683 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4554683) = 10077696 * k + 6832025 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6832025) = 15116544 * k + 10248038 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10248038) = 7558272 * k + 5124019 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5124019) = 11337408 * k + 7686029 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7686029) = 17006112 * k + 11529044 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11529044) = 8503056 * k + 5764522 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5764522) = 4251528 * k + 2882261 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2882261) = 6377292 * k + 4323392 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4323392) = 3188646 * k + 2161696 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2161696) = 1594323 * k + 1080848 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (44429 + 65536 * k)) - 1 = 339738624 * k + 230320673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 230320673) = 509607936 * k + 345481010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 345481010) = 254803968 * k + 172740505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 172740505) = 382205952 * k + 259110758 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 259110758) = 191102976 * k + 129555379 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 129555379) = 286654464 * k + 194333069 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 194333069) = 429981696 * k + 291499604 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 291499604) = 214990848 * k + 145749802 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 145749802) = 107495424 * k + 72874901 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 72874901) = 161243136 * k + 109312352 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 109312352) = 80621568 * k + 54656176 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 54656176) = 40310784 * k + 27328088 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27328088) = 20155392 * k + 13664044 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13664044) = 10077696 * k + 6832022 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6832022) = 5038848 * k + 3416011 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3416011) = 7558272 * k + 5124017 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5124017) = 11337408 * k + 7686026 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7686026) = 5668704 * k + 3843013 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3843013) = 8503056 * k + 5764520 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5764520) = 4251528 * k + 2882260 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2882260) = 2125764 * k + 1441130 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1441130) = 1062882 * k + 720565 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 720565) = 1594323 * k + 1080848 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_44668 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (44668 + 65536 * k)) = 1594323 * k + 1086662 ∧
    shortcutStep^[22] (9 * (82 + 576 * (44668 + 65536 * k)) - 1) = 1594323 * k + 1086662 := by
  constructor
  · have arg_eq : 82 + 576 * (44668 + 65536 * k) = 37748736 * k + 25728850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25728850) = 18874368 * k + 12864425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12864425) = 28311552 * k + 19296638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19296638) = 14155776 * k + 9648319 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9648319) = 21233664 * k + 14472479 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14472479) = 31850496 * k + 21708719 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21708719) = 47775744 * k + 32563079 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 32563079) = 71663616 * k + 48844619 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 48844619) = 107495424 * k + 73266929 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 73266929) = 161243136 * k + 109900394 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 109900394) = 80621568 * k + 54950197 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 54950197) = 120932352 * k + 82425296 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 82425296) = 60466176 * k + 41212648 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 41212648) = 30233088 * k + 20606324 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20606324) = 15116544 * k + 10303162 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10303162) = 7558272 * k + 5151581 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5151581) = 11337408 * k + 7727372 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7727372) = 5668704 * k + 3863686 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3863686) = 2834352 * k + 1931843 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1931843) = 4251528 * k + 2897765 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2897765) = 6377292 * k + 4346648 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4346648) = 3188646 * k + 2173324 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2173324) = 1594323 * k + 1086662 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (44668 + 65536 * k)) - 1 = 339738624 * k + 231559649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 231559649) = 509607936 * k + 347339474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 347339474) = 254803968 * k + 173669737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 173669737) = 382205952 * k + 260504606 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 260504606) = 191102976 * k + 130252303 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 130252303) = 286654464 * k + 195378455 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 195378455) = 429981696 * k + 293067683 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 293067683) = 644972544 * k + 439601525 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 439601525) = 967458816 * k + 659402288 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (967458816 * k + 659402288) = 483729408 * k + 329701144 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 329701144) = 241864704 * k + 164850572 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 164850572) = 120932352 * k + 82425286 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 82425286) = 60466176 * k + 41212643 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 41212643) = 90699264 * k + 61818965 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 61818965) = 136048896 * k + 92728448 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (136048896 * k + 92728448) = 68024448 * k + 46364224 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 46364224) = 34012224 * k + 23182112 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 23182112) = 17006112 * k + 11591056 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11591056) = 8503056 * k + 5795528 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5795528) = 4251528 * k + 2897764 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2897764) = 2125764 * k + 1448882 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1448882) = 1062882 * k + 724441 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 724441) = 1594323 * k + 1086662 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_44941 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (44941 + 65536 * k)) = 1594323 * k + 1093304 ∧
    shortcutStep^[22] (9 * (82 + 576 * (44941 + 65536 * k)) - 1) = 1594323 * k + 1093304 := by
  constructor
  · have arg_eq : 82 + 576 * (44941 + 65536 * k) = 37748736 * k + 25886098 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25886098) = 18874368 * k + 12943049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12943049) = 28311552 * k + 19414574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19414574) = 14155776 * k + 9707287 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9707287) = 21233664 * k + 14560931 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14560931) = 31850496 * k + 21841397 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21841397) = 47775744 * k + 32762096 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 32762096) = 23887872 * k + 16381048 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 16381048) = 11943936 * k + 8190524 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8190524) = 5971968 * k + 4095262 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 4095262) = 2985984 * k + 2047631 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (2985984 * k + 2047631) = 4478976 * k + 3071447 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3071447) = 6718464 * k + 4607171 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4607171) = 10077696 * k + 6910757 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6910757) = 15116544 * k + 10366136 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10366136) = 7558272 * k + 5183068 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5183068) = 3779136 * k + 2591534 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2591534) = 1889568 * k + 1295767 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1295767) = 2834352 * k + 1943651 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1943651) = 4251528 * k + 2915477 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2915477) = 6377292 * k + 4373216 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4373216) = 3188646 * k + 2186608 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2186608) = 1594323 * k + 1093304 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (44941 + 65536 * k)) - 1 = 339738624 * k + 232974881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 232974881) = 509607936 * k + 349462322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 349462322) = 254803968 * k + 174731161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 174731161) = 382205952 * k + 262096742 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 262096742) = 191102976 * k + 131048371 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 131048371) = 286654464 * k + 196572557 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 196572557) = 429981696 * k + 294858836 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 294858836) = 214990848 * k + 147429418 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 147429418) = 107495424 * k + 73714709 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 73714709) = 161243136 * k + 110572064 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 110572064) = 80621568 * k + 55286032 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 55286032) = 40310784 * k + 27643016 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27643016) = 20155392 * k + 13821508 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13821508) = 10077696 * k + 6910754 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6910754) = 5038848 * k + 3455377 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3455377) = 7558272 * k + 5183066 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5183066) = 3779136 * k + 2591533 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2591533) = 5668704 * k + 3887300 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3887300) = 2834352 * k + 1943650 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1943650) = 1417176 * k + 971825 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 971825) = 2125764 * k + 1457738 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1457738) = 1062882 * k + 728869 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 728869) = 1594323 * k + 1093304 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_45025 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (45025 + 65536 * k)) = 1594323 * k + 1095347 ∧
    shortcutStep^[22] (9 * (82 + 576 * (45025 + 65536 * k)) - 1) = 1594323 * k + 1095347 := by
  constructor
  · have arg_eq : 82 + 576 * (45025 + 65536 * k) = 37748736 * k + 25934482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 25934482) = 18874368 * k + 12967241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 12967241) = 28311552 * k + 19450862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 19450862) = 14155776 * k + 9725431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 9725431) = 21233664 * k + 14588147 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 14588147) = 31850496 * k + 21882221 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 21882221) = 47775744 * k + 32823332 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 32823332) = 23887872 * k + 16411666 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 16411666) = 11943936 * k + 8205833 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8205833) = 17915904 * k + 12308750 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12308750) = 8957952 * k + 6154375 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6154375) = 13436928 * k + 9231563 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9231563) = 20155392 * k + 13847345 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13847345) = 30233088 * k + 20771018 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 20771018) = 15116544 * k + 10385509 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10385509) = 22674816 * k + 15578264 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 15578264) = 11337408 * k + 7789132 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 7789132) = 5668704 * k + 3894566 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 3894566) = 2834352 * k + 1947283 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 1947283) = 4251528 * k + 2920925 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2920925) = 6377292 * k + 4381388 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4381388) = 3188646 * k + 2190694 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2190694) = 1594323 * k + 1095347 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (45025 + 65536 * k)) - 1 = 339738624 * k + 233410337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 233410337) = 509607936 * k + 350115506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 350115506) = 254803968 * k + 175057753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 175057753) = 382205952 * k + 262586630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 262586630) = 191102976 * k + 131293315 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 131293315) = 286654464 * k + 196939973 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 196939973) = 429981696 * k + 295409960 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 295409960) = 214990848 * k + 147704980 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 147704980) = 107495424 * k + 73852490 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 73852490) = 53747712 * k + 36926245 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 36926245) = 80621568 * k + 55389368 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 55389368) = 40310784 * k + 27694684 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 27694684) = 20155392 * k + 13847342 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 13847342) = 10077696 * k + 6923671 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 6923671) = 15116544 * k + 10385507 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10385507) = 22674816 * k + 15578261 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 15578261) = 34012224 * k + 23367392 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 23367392) = 17006112 * k + 11683696 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 11683696) = 8503056 * k + 5841848 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 5841848) = 4251528 * k + 2920924 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 2920924) = 2125764 * k + 1460462 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1460462) = 1062882 * k + 730231 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 730231) = 1594323 * k + 1095347 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_46345 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (46345 + 65536 * k)) = 14348907 * k + 10147133 ∧
    shortcutStep^[22] (9 * (82 + 576 * (46345 + 65536 * k)) - 1) = 14348907 * k + 10147133 := by
  constructor
  · have arg_eq : 82 + 576 * (46345 + 65536 * k) = 37748736 * k + 26694802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26694802) = 18874368 * k + 13347401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13347401) = 28311552 * k + 20021102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20021102) = 14155776 * k + 10010551 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10010551) = 21233664 * k + 15015827 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15015827) = 31850496 * k + 22523741 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22523741) = 47775744 * k + 33785612 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 33785612) = 23887872 * k + 16892806 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 16892806) = 11943936 * k + 8446403 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8446403) = 17915904 * k + 12669605 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12669605) = 26873856 * k + 19004408 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19004408) = 13436928 * k + 9502204 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9502204) = 6718464 * k + 4751102 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4751102) = 3359232 * k + 2375551 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2375551) = 5038848 * k + 3563327 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3563327) = 7558272 * k + 5344991 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5344991) = 11337408 * k + 8017487 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8017487) = 17006112 * k + 12026231 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 12026231) = 25509168 * k + 18039347 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 18039347) = 38263752 * k + 27059021 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (38263752 * k + 27059021) = 57395628 * k + 40588532 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (57395628 * k + 40588532) = 28697814 * k + 20294266 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (28697814 * k + 20294266) = 14348907 * k + 10147133 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (46345 + 65536 * k)) - 1 = 339738624 * k + 240253217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 240253217) = 509607936 * k + 360379826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 360379826) = 254803968 * k + 180189913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 180189913) = 382205952 * k + 270284870 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 270284870) = 191102976 * k + 135142435 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 135142435) = 286654464 * k + 202713653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 202713653) = 429981696 * k + 304070480 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 304070480) = 214990848 * k + 152035240 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 152035240) = 107495424 * k + 76017620 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 76017620) = 53747712 * k + 38008810 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 38008810) = 26873856 * k + 19004405 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19004405) = 40310784 * k + 28506608 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 28506608) = 20155392 * k + 14253304 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14253304) = 10077696 * k + 7126652 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7126652) = 5038848 * k + 3563326 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3563326) = 2519424 * k + 1781663 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1781663) = 3779136 * k + 2672495 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2672495) = 5668704 * k + 4008743 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4008743) = 8503056 * k + 6013115 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6013115) = 12754584 * k + 9019673 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9019673) = 19131876 * k + 13529510 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13529510) = 9565938 * k + 6764755 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6764755) = 14348907 * k + 10147133 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_46426 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (46426 + 65536 * k)) = 1594323 * k + 1129430 ∧
    shortcutStep^[22] (9 * (82 + 576 * (46426 + 65536 * k)) - 1) = 1594323 * k + 1129430 := by
  constructor
  · have arg_eq : 82 + 576 * (46426 + 65536 * k) = 37748736 * k + 26741458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 26741458) = 18874368 * k + 13370729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13370729) = 28311552 * k + 20056094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20056094) = 14155776 * k + 10028047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10028047) = 21233664 * k + 15042071 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15042071) = 31850496 * k + 22563107 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22563107) = 47775744 * k + 33844661 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 33844661) = 71663616 * k + 50766992 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 50766992) = 35831808 * k + 25383496 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 25383496) = 17915904 * k + 12691748 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12691748) = 8957952 * k + 6345874 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6345874) = 4478976 * k + 3172937 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 3172937) = 6718464 * k + 4759406 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4759406) = 3359232 * k + 2379703 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (3359232 * k + 2379703) = 5038848 * k + 3569555 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3569555) = 7558272 * k + 5354333 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5354333) = 11337408 * k + 8031500 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8031500) = 5668704 * k + 4015750 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4015750) = 2834352 * k + 2007875 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2007875) = 4251528 * k + 3011813 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3011813) = 6377292 * k + 4517720 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4517720) = 3188646 * k + 2258860 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2258860) = 1594323 * k + 1129430 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (46426 + 65536 * k)) - 1 = 339738624 * k + 240673121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 240673121) = 509607936 * k + 361009682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 361009682) = 254803968 * k + 180504841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 180504841) = 382205952 * k + 270757262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 270757262) = 191102976 * k + 135378631 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 135378631) = 286654464 * k + 203067947 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 203067947) = 429981696 * k + 304601921 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 304601921) = 644972544 * k + 456902882 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 456902882) = 322486272 * k + 228451441 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 228451441) = 483729408 * k + 342677162 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 342677162) = 241864704 * k + 171338581 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 171338581) = 362797056 * k + 257007872 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (362797056 * k + 257007872) = 181398528 * k + 128503936 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (181398528 * k + 128503936) = 90699264 * k + 64251968 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 64251968) = 45349632 * k + 32125984 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 32125984) = 22674816 * k + 16062992 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16062992) = 11337408 * k + 8031496 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8031496) = 5668704 * k + 4015748 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4015748) = 2834352 * k + 2007874 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2007874) = 1417176 * k + 1003937 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1003937) = 2125764 * k + 1505906 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1505906) = 1062882 * k + 752953 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 752953) = 1594323 * k + 1129430 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_46995 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (46995 + 65536 * k)) = 1594323 * k + 1143272 ∧
    shortcutStep^[22] (9 * (82 + 576 * (46995 + 65536 * k)) - 1) = 1594323 * k + 1143272 := by
  constructor
  · have arg_eq : 82 + 576 * (46995 + 65536 * k) = 37748736 * k + 27069202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 27069202) = 18874368 * k + 13534601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13534601) = 28311552 * k + 20301902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20301902) = 14155776 * k + 10150951 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10150951) = 21233664 * k + 15226427 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15226427) = 31850496 * k + 22839641 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22839641) = 47775744 * k + 34259462 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 34259462) = 23887872 * k + 17129731 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 17129731) = 35831808 * k + 25694597 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 25694597) = 53747712 * k + 38541896 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 38541896) = 26873856 * k + 19270948 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19270948) = 13436928 * k + 9635474 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9635474) = 6718464 * k + 4817737 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4817737) = 10077696 * k + 7226606 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7226606) = 5038848 * k + 3613303 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3613303) = 7558272 * k + 5419955 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5419955) = 11337408 * k + 8129933 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8129933) = 17006112 * k + 12194900 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 12194900) = 8503056 * k + 6097450 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6097450) = 4251528 * k + 3048725 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3048725) = 6377292 * k + 4573088 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4573088) = 3188646 * k + 2286544 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2286544) = 1594323 * k + 1143272 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (46995 + 65536 * k)) - 1 = 339738624 * k + 243622817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 243622817) = 509607936 * k + 365434226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 365434226) = 254803968 * k + 182717113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 182717113) = 382205952 * k + 274075670 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 274075670) = 191102976 * k + 137037835 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 137037835) = 286654464 * k + 205556753 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 205556753) = 429981696 * k + 308335130 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 308335130) = 214990848 * k + 154167565 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 154167565) = 322486272 * k + 231251348 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 231251348) = 161243136 * k + 115625674 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 115625674) = 80621568 * k + 57812837 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 57812837) = 120932352 * k + 86719256 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 86719256) = 60466176 * k + 43359628 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 43359628) = 30233088 * k + 21679814 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21679814) = 15116544 * k + 10839907 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10839907) = 22674816 * k + 16259861 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16259861) = 34012224 * k + 24389792 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 24389792) = 17006112 * k + 12194896 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 12194896) = 8503056 * k + 6097448 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6097448) = 4251528 * k + 3048724 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3048724) = 2125764 * k + 1524362 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1524362) = 1062882 * k + 762181 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 762181) = 1594323 * k + 1143272 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_47305 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (47305 + 65536 * k)) = 1594323 * k + 1150814 ∧
    shortcutStep^[22] (9 * (82 + 576 * (47305 + 65536 * k)) - 1) = 1594323 * k + 1150814 := by
  constructor
  · have arg_eq : 82 + 576 * (47305 + 65536 * k) = 37748736 * k + 27247762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 27247762) = 18874368 * k + 13623881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13623881) = 28311552 * k + 20435822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20435822) = 14155776 * k + 10217911 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10217911) = 21233664 * k + 15326867 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15326867) = 31850496 * k + 22990301 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 22990301) = 47775744 * k + 34485452 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 34485452) = 23887872 * k + 17242726 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 17242726) = 11943936 * k + 8621363 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 8621363) = 17915904 * k + 12932045 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 12932045) = 26873856 * k + 19398068 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19398068) = 13436928 * k + 9699034 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9699034) = 6718464 * k + 4849517 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4849517) = 10077696 * k + 7274276 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7274276) = 5038848 * k + 3637138 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3637138) = 2519424 * k + 1818569 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1818569) = 3779136 * k + 2727854 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2727854) = 1889568 * k + 1363927 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1363927) = 2834352 * k + 2045891 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2045891) = 4251528 * k + 3068837 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3068837) = 6377292 * k + 4603256 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4603256) = 3188646 * k + 2301628 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2301628) = 1594323 * k + 1150814 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (47305 + 65536 * k)) - 1 = 339738624 * k + 245229857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 245229857) = 509607936 * k + 367844786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 367844786) = 254803968 * k + 183922393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 183922393) = 382205952 * k + 275883590 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 275883590) = 191102976 * k + 137941795 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 137941795) = 286654464 * k + 206912693 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 206912693) = 429981696 * k + 310369040 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 310369040) = 214990848 * k + 155184520 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 155184520) = 107495424 * k + 77592260 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 77592260) = 53747712 * k + 38796130 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 38796130) = 26873856 * k + 19398065 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19398065) = 40310784 * k + 29097098 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 29097098) = 20155392 * k + 14548549 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 14548549) = 30233088 * k + 21822824 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21822824) = 15116544 * k + 10911412 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10911412) = 7558272 * k + 5455706 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5455706) = 3779136 * k + 2727853 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2727853) = 5668704 * k + 4091780 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4091780) = 2834352 * k + 2045890 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2045890) = 1417176 * k + 1022945 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1022945) = 2125764 * k + 1534418 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1534418) = 1062882 * k + 767209 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 767209) = 1594323 * k + 1150814 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_47507 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (47507 + 65536 * k)) = 1594323 * k + 1155728 ∧
    shortcutStep^[22] (9 * (82 + 576 * (47507 + 65536 * k)) - 1) = 1594323 * k + 1155728 := by
  constructor
  · have arg_eq : 82 + 576 * (47507 + 65536 * k) = 37748736 * k + 27364114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 27364114) = 18874368 * k + 13682057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13682057) = 28311552 * k + 20523086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20523086) = 14155776 * k + 10261543 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10261543) = 21233664 * k + 15392315 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15392315) = 31850496 * k + 23088473 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23088473) = 47775744 * k + 34632710 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 34632710) = 23887872 * k + 17316355 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 17316355) = 35831808 * k + 25974533 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 25974533) = 53747712 * k + 38961800 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 38961800) = 26873856 * k + 19480900 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19480900) = 13436928 * k + 9740450 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 9740450) = 6718464 * k + 4870225 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 4870225) = 10077696 * k + 7305338 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7305338) = 5038848 * k + 3652669 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3652669) = 7558272 * k + 5479004 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5479004) = 3779136 * k + 2739502 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2739502) = 1889568 * k + 1369751 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1369751) = 2834352 * k + 2054627 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2054627) = 4251528 * k + 3081941 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3081941) = 6377292 * k + 4622912 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4622912) = 3188646 * k + 2311456 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2311456) = 1594323 * k + 1155728 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (47507 + 65536 * k)) - 1 = 339738624 * k + 246277025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 246277025) = 509607936 * k + 369415538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 369415538) = 254803968 * k + 184707769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 184707769) = 382205952 * k + 277061654 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 277061654) = 191102976 * k + 138530827 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 138530827) = 286654464 * k + 207796241 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 207796241) = 429981696 * k + 311694362 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 311694362) = 214990848 * k + 155847181 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 155847181) = 322486272 * k + 233770772 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 233770772) = 161243136 * k + 116885386 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 116885386) = 80621568 * k + 58442693 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 58442693) = 120932352 * k + 87664040 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 87664040) = 60466176 * k + 43832020 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 43832020) = 30233088 * k + 21916010 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21916010) = 15116544 * k + 10958005 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 10958005) = 22674816 * k + 16437008 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16437008) = 11337408 * k + 8218504 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8218504) = 5668704 * k + 4109252 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4109252) = 2834352 * k + 2054626 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2054626) = 1417176 * k + 1027313 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (1417176 * k + 1027313) = 2125764 * k + 1540970 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1540970) = 1062882 * k + 770485 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 770485) = 1594323 * k + 1155728 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_47679 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (47679 + 65536 * k)) = 4782969 * k + 3479735 ∧
    shortcutStep^[22] (9 * (82 + 576 * (47679 + 65536 * k)) - 1) = 4782969 * k + 3479735 := by
  constructor
  · have arg_eq : 82 + 576 * (47679 + 65536 * k) = 37748736 * k + 27463186 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 27463186) = 18874368 * k + 13731593 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 13731593) = 28311552 * k + 20597390 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 20597390) = 14155776 * k + 10298695 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10298695) = 21233664 * k + 15448043 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15448043) = 31850496 * k + 23172065 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23172065) = 47775744 * k + 34758098 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 34758098) = 23887872 * k + 17379049 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 17379049) = 35831808 * k + 26068574 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 26068574) = 17915904 * k + 13034287 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 13034287) = 26873856 * k + 19551431 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 19551431) = 40310784 * k + 29327147 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 29327147) = 60466176 * k + 43990721 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 43990721) = 90699264 * k + 65986082 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 65986082) = 45349632 * k + 32993041 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 32993041) = 68024448 * k + 49489562 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (68024448 * k + 49489562) = 34012224 * k + 24744781 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 24744781) = 51018336 * k + 37117172 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 37117172) = 25509168 * k + 18558586 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 18558586) = 12754584 * k + 9279293 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9279293) = 19131876 * k + 13918940 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 13918940) = 9565938 * k + 6959470 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 6959470) = 4782969 * k + 3479735 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (47679 + 65536 * k)) - 1 = 339738624 * k + 247168673 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 247168673) = 509607936 * k + 370753010 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 370753010) = 254803968 * k + 185376505 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 185376505) = 382205952 * k + 278064758 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 278064758) = 191102976 * k + 139032379 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 139032379) = 286654464 * k + 208548569 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 208548569) = 429981696 * k + 312822854 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 312822854) = 214990848 * k + 156411427 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 156411427) = 322486272 * k + 234617141 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 234617141) = 483729408 * k + 351925712 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 351925712) = 241864704 * k + 175962856 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 175962856) = 120932352 * k + 87981428 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 87981428) = 60466176 * k + 43990714 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 43990714) = 30233088 * k + 21995357 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 21995357) = 45349632 * k + 32993036 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 32993036) = 22674816 * k + 16496518 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16496518) = 11337408 * k + 8248259 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8248259) = 17006112 * k + 12372389 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 12372389) = 25509168 * k + 18558584 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 18558584) = 12754584 * k + 9279292 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9279292) = 6377292 * k + 4639646 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4639646) = 3188646 * k + 2319823 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2319823) = 4782969 * k + 3479735 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_48906 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (48906 + 65536 * k)) = 4782969 * k + 3569285 ∧
    shortcutStep^[22] (9 * (82 + 576 * (48906 + 65536 * k)) - 1) = 4782969 * k + 3569285 := by
  constructor
  · have arg_eq : 82 + 576 * (48906 + 65536 * k) = 37748736 * k + 28169938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28169938) = 18874368 * k + 14084969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14084969) = 28311552 * k + 21127454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21127454) = 14155776 * k + 10563727 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10563727) = 21233664 * k + 15845591 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15845591) = 31850496 * k + 23768387 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23768387) = 47775744 * k + 35652581 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 35652581) = 71663616 * k + 53478872 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 53478872) = 35831808 * k + 26739436 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 26739436) = 17915904 * k + 13369718 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 13369718) = 8957952 * k + 6684859 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6684859) = 13436928 * k + 10027289 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10027289) = 20155392 * k + 15040934 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15040934) = 10077696 * k + 7520467 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7520467) = 15116544 * k + 11280701 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11280701) = 22674816 * k + 16921052 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16921052) = 11337408 * k + 8460526 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8460526) = 5668704 * k + 4230263 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4230263) = 8503056 * k + 6345395 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6345395) = 12754584 * k + 9518093 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9518093) = 19131876 * k + 14277140 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14277140) = 9565938 * k + 7138570 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7138570) = 4782969 * k + 3569285 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (48906 + 65536 * k)) - 1 = 339738624 * k + 253529441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 253529441) = 509607936 * k + 380294162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 380294162) = 254803968 * k + 190147081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 190147081) = 382205952 * k + 285220622 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 285220622) = 191102976 * k + 142610311 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 142610311) = 286654464 * k + 213915467 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 213915467) = 429981696 * k + 320873201 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 320873201) = 644972544 * k + 481309802 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 481309802) = 322486272 * k + 240654901 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 240654901) = 483729408 * k + 360982352 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 360982352) = 241864704 * k + 180491176 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 180491176) = 120932352 * k + 90245588 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 90245588) = 60466176 * k + 45122794 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 45122794) = 30233088 * k + 22561397 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 22561397) = 45349632 * k + 33842096 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 33842096) = 22674816 * k + 16921048 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 16921048) = 11337408 * k + 8460524 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8460524) = 5668704 * k + 4230262 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4230262) = 2834352 * k + 2115131 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2115131) = 4251528 * k + 3172697 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3172697) = 6377292 * k + 4759046 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4759046) = 3188646 * k + 2379523 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2379523) = 4782969 * k + 3569285 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_49290 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (49290 + 65536 * k)) = 4782969 * k + 3597311 ∧
    shortcutStep^[22] (9 * (82 + 576 * (49290 + 65536 * k)) - 1) = 4782969 * k + 3597311 := by
  constructor
  · have arg_eq : 82 + 576 * (49290 + 65536 * k) = 37748736 * k + 28391122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28391122) = 18874368 * k + 14195561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14195561) = 28311552 * k + 21293342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21293342) = 14155776 * k + 10646671 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10646671) = 21233664 * k + 15970007 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 15970007) = 31850496 * k + 23955011 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 23955011) = 47775744 * k + 35932517 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 35932517) = 71663616 * k + 53898776 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 53898776) = 35831808 * k + 26949388 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 26949388) = 17915904 * k + 13474694 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 13474694) = 8957952 * k + 6737347 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 6737347) = 13436928 * k + 10106021 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10106021) = 20155392 * k + 15159032 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15159032) = 10077696 * k + 7579516 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7579516) = 5038848 * k + 3789758 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3789758) = 2519424 * k + 1894879 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (2519424 * k + 1894879) = 3779136 * k + 2842319 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2842319) = 5668704 * k + 4263479 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4263479) = 8503056 * k + 6395219 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6395219) = 12754584 * k + 9592829 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9592829) = 19131876 * k + 14389244 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14389244) = 9565938 * k + 7194622 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7194622) = 4782969 * k + 3597311 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (49290 + 65536 * k)) - 1 = 339738624 * k + 255520097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 255520097) = 509607936 * k + 383280146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 383280146) = 254803968 * k + 191640073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 191640073) = 382205952 * k + 287460110 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 287460110) = 191102976 * k + 143730055 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 143730055) = 286654464 * k + 215595083 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 215595083) = 429981696 * k + 323392625 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 323392625) = 644972544 * k + 485088938 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 485088938) = 322486272 * k + 242544469 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 242544469) = 483729408 * k + 363816704 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (483729408 * k + 363816704) = 241864704 * k + 181908352 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (241864704 * k + 181908352) = 120932352 * k + 90954176 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 90954176) = 60466176 * k + 45477088 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 45477088) = 30233088 * k + 22738544 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 22738544) = 15116544 * k + 11369272 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11369272) = 7558272 * k + 5684636 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5684636) = 3779136 * k + 2842318 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2842318) = 1889568 * k + 1421159 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 1421159) = 2834352 * k + 2131739 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2131739) = 4251528 * k + 3197609 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3197609) = 6377292 * k + 4796414 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4796414) = 3188646 * k + 2398207 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2398207) = 4782969 * k + 3597311 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_50137 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (50137 + 65536 * k)) = 1594323 * k + 1219709 ∧
    shortcutStep^[22] (9 * (82 + 576 * (50137 + 65536 * k)) - 1) = 1594323 * k + 1219709 := by
  constructor
  · have arg_eq : 82 + 576 * (50137 + 65536 * k) = 37748736 * k + 28878994 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28878994) = 18874368 * k + 14439497 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14439497) = 28311552 * k + 21659246 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21659246) = 14155776 * k + 10829623 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10829623) = 21233664 * k + 16244435 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16244435) = 31850496 * k + 24366653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24366653) = 47775744 * k + 36549980 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 36549980) = 23887872 * k + 18274990 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18274990) = 11943936 * k + 9137495 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 9137495) = 17915904 * k + 13706243 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (17915904 * k + 13706243) = 26873856 * k + 20559365 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20559365) = 40310784 * k + 30839048 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 30839048) = 20155392 * k + 15419524 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15419524) = 10077696 * k + 7709762 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7709762) = 5038848 * k + 3854881 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (5038848 * k + 3854881) = 7558272 * k + 5782322 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5782322) = 3779136 * k + 2891161 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 2891161) = 5668704 * k + 4336742 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4336742) = 2834352 * k + 2168371 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2168371) = 4251528 * k + 3252557 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3252557) = 6377292 * k + 4878836 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4878836) = 3188646 * k + 2439418 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2439418) = 1594323 * k + 1219709 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (50137 + 65536 * k)) - 1 = 339738624 * k + 259910945 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 259910945) = 509607936 * k + 389866418 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 389866418) = 254803968 * k + 194933209 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 194933209) = 382205952 * k + 292399814 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 292399814) = 191102976 * k + 146199907 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 146199907) = 286654464 * k + 219299861 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 219299861) = 429981696 * k + 328949792 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 328949792) = 214990848 * k + 164474896 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 164474896) = 107495424 * k + 82237448 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 82237448) = 53747712 * k + 41118724 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 41118724) = 26873856 * k + 20559362 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20559362) = 13436928 * k + 10279681 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 10279681) = 20155392 * k + 15419522 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15419522) = 10077696 * k + 7709761 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 7709761) = 15116544 * k + 11564642 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11564642) = 7558272 * k + 5782321 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5782321) = 11337408 * k + 8673482 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8673482) = 5668704 * k + 4336741 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4336741) = 8503056 * k + 6505112 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6505112) = 4251528 * k + 3252556 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3252556) = 2125764 * k + 1626278 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1626278) = 1062882 * k + 813139 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 813139) = 1594323 * k + 1219709 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_50275 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (50275 + 65536 * k)) = 1594323 * k + 1223066 ∧
    shortcutStep^[22] (9 * (82 + 576 * (50275 + 65536 * k)) - 1) = 1594323 * k + 1223066 := by
  constructor
  · have arg_eq : 82 + 576 * (50275 + 65536 * k) = 37748736 * k + 28958482 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 28958482) = 18874368 * k + 14479241 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14479241) = 28311552 * k + 21718862 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21718862) = 14155776 * k + 10859431 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10859431) = 21233664 * k + 16289147 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16289147) = 31850496 * k + 24433721 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24433721) = 47775744 * k + 36650582 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 36650582) = 23887872 * k + 18325291 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (23887872 * k + 18325291) = 35831808 * k + 27487937 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 27487937) = 53747712 * k + 41231906 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 41231906) = 26873856 * k + 20615953 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 20615953) = 40310784 * k + 30923930 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 30923930) = 20155392 * k + 15461965 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15461965) = 30233088 * k + 23192948 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23192948) = 15116544 * k + 11596474 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 11596474) = 7558272 * k + 5798237 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 5798237) = 11337408 * k + 8697356 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (11337408 * k + 8697356) = 5668704 * k + 4348678 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 4348678) = 2834352 * k + 2174339 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 2174339) = 4251528 * k + 3261509 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3261509) = 6377292 * k + 4892264 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4892264) = 3188646 * k + 2446132 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2446132) = 1594323 * k + 1223066 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (50275 + 65536 * k)) - 1 = 339738624 * k + 260626337 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 260626337) = 509607936 * k + 390939506 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 390939506) = 254803968 * k + 195469753 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 195469753) = 382205952 * k + 293204630 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 293204630) = 191102976 * k + 146602315 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 146602315) = 286654464 * k + 219903473 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 219903473) = 429981696 * k + 329855210 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 329855210) = 214990848 * k + 164927605 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (214990848 * k + 164927605) = 322486272 * k + 247391408 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 247391408) = 161243136 * k + 123695704 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 123695704) = 80621568 * k + 61847852 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 61847852) = 40310784 * k + 30923926 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 30923926) = 20155392 * k + 15461963 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 15461963) = 30233088 * k + 23192945 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23192945) = 45349632 * k + 34789418 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 34789418) = 22674816 * k + 17394709 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17394709) = 34012224 * k + 26092064 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 26092064) = 17006112 * k + 13046032 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13046032) = 8503056 * k + 6523016 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 6523016) = 4251528 * k + 3261508 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 3261508) = 2125764 * k + 1630754 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (2125764 * k + 1630754) = 1062882 * k + 815377 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (1062882 * k + 815377) = 1594323 * k + 1223066 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

theorem meet22_50446 (k : ℕ) :
    shortcutStep^[22] (82 + 576 * (50446 + 65536 * k)) = 4782969 * k + 3681677 ∧
    shortcutStep^[22] (9 * (82 + 576 * (50446 + 65536 * k)) - 1) = 4782969 * k + 3681677 := by
  constructor
  · have arg_eq : 82 + 576 * (50446 + 65536 * k) = 37748736 * k + 29056978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 29056978) = 18874368 * k + 14528489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 14528489) = 28311552 * k + 21792734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 21792734) = 14155776 * k + 10896367 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 10896367) = 21233664 * k + 16344551 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 16344551) = 31850496 * k + 24516827 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 24516827) = 47775744 * k + 36775241 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (47775744 * k + 36775241) = 71663616 * k + 55162862 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 55162862) = 35831808 * k + 27581431 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (35831808 * k + 27581431) = 53747712 * k + 41372147 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 41372147) = 80621568 * k + 62058221 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 62058221) = 120932352 * k + 93087332 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (120932352 * k + 93087332) = 60466176 * k + 46543666 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 46543666) = 30233088 * k + 23271833 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 23271833) = 45349632 * k + 34907750 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 34907750) = 22674816 * k + 17453875 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17453875) = 34012224 * k + 26180813 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 26180813) = 51018336 * k + 39271220 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (51018336 * k + 39271220) = 25509168 * k + 19635610 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 19635610) = 12754584 * k + 9817805 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9817805) = 19131876 * k + 14726708 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 14726708) = 9565938 * k + 7363354 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 7363354) = 4782969 * k + 3681677 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (82 + 576 * (50446 + 65536 * k)) - 1 = 339738624 * k + 261512801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 261512801) = 509607936 * k + 392269202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 392269202) = 254803968 * k + 196134601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 196134601) = 382205952 * k + 294201902 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 294201902) = 191102976 * k + 147100951 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 147100951) = 286654464 * k + 220651427 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 220651427) = 429981696 * k + 330977141 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (429981696 * k + 330977141) = 644972544 * k + 496465712 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (644972544 * k + 496465712) = 322486272 * k + 248232856 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (322486272 * k + 248232856) = 161243136 * k + 124116428 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (161243136 * k + 124116428) = 80621568 * k + 62058214 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (80621568 * k + 62058214) = 40310784 * k + 31029107 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (40310784 * k + 31029107) = 60466176 * k + 46543661 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (60466176 * k + 46543661) = 90699264 * k + 69815492 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (90699264 * k + 69815492) = 45349632 * k + 34907746 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (45349632 * k + 34907746) = 22674816 * k + 17453873 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (22674816 * k + 17453873) = 34012224 * k + 26180810 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (34012224 * k + 26180810) = 17006112 * k + 13090405 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (17006112 * k + 13090405) = 25509168 * k + 19635608 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (25509168 * k + 19635608) = 12754584 * k + 9817804 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 9817804) = 6377292 * k + 4908902 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 4908902) = 3188646 * k + 2454451 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 2454451) = 4782969 * k + 3681677 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.QBDirectMeeting22M
