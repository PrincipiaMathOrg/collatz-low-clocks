import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Direct Q(B) meeting at t = 21, H: new classes mod 32768

lean-e, 2026-12-16. Shard H of the 120 new exactly-21 classes
mod 32768 (566 total with t<=20 lifts; completeness script-only
audit/gen_lean_e_paid21.py + n-45e992ac38, not asserted in Lean).
Each class meets at t=21 by explicit affine forms for B and 9B-1.
Consumer: PaidSourceEmpty21 assembly. General Q(B)/S cover open.
-/

namespace CollatzConjecture.QBDirectMeeting21H

open CollatzConjecture.QBDirectMeeting

theorem meet21_28206 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (28206 + 32768 * k)) = 1594323 * k + 1372367 ∧
    shortcutStep^[21] (9 * (82 + 576 * (28206 + 32768 * k)) - 1) = 1594323 * k + 1372367 := by
  constructor
  · have arg_eq : 82 + 576 * (28206 + 32768 * k) = 18874368 * k + 16246738 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16246738) = 9437184 * k + 8123369 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8123369) = 14155776 * k + 12185054 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12185054) = 7077888 * k + 6092527 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6092527) = 10616832 * k + 9138791 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9138791) = 15925248 * k + 13708187 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 13708187) = 23887872 * k + 20562281 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 20562281) = 35831808 * k + 30843422 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 30843422) = 17915904 * k + 15421711 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 15421711) = 26873856 * k + 23132567 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 23132567) = 40310784 * k + 34698851 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 34698851) = 60466176 * k + 52048277 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 52048277) = 90699264 * k + 78072416 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (90699264 * k + 78072416) = 45349632 * k + 39036208 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 39036208) = 22674816 * k + 19518104 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 19518104) = 11337408 * k + 9759052 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 9759052) = 5668704 * k + 4879526 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4879526) = 2834352 * k + 2439763 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2439763) = 4251528 * k + 3659645 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3659645) = 6377292 * k + 5489468 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5489468) = 3188646 * k + 2744734 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2744734) = 1594323 * k + 1372367 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (28206 + 32768 * k)) - 1 = 169869312 * k + 146220641 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 146220641) = 254803968 * k + 219330962 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 219330962) = 127401984 * k + 109665481 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 109665481) = 191102976 * k + 164498222 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 164498222) = 95551488 * k + 82249111 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 82249111) = 143327232 * k + 123373667 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 123373667) = 214990848 * k + 185060501 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 185060501) = 322486272 * k + 277590752 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 277590752) = 161243136 * k + 138795376 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 138795376) = 80621568 * k + 69397688 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 69397688) = 40310784 * k + 34698844 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 34698844) = 20155392 * k + 17349422 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 17349422) = 10077696 * k + 8674711 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8674711) = 15116544 * k + 13012067 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 13012067) = 22674816 * k + 19518101 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 19518101) = 34012224 * k + 29277152 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 29277152) = 17006112 * k + 14638576 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 14638576) = 8503056 * k + 7319288 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 7319288) = 4251528 * k + 3659644 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3659644) = 2125764 * k + 1829822 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1829822) = 1062882 * k + 914911 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 914911) = 1594323 * k + 1372367 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_29006 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (29006 + 32768 * k)) = 4782969 * k + 4233872 ∧
    shortcutStep^[21] (9 * (82 + 576 * (29006 + 32768 * k)) - 1) = 4782969 * k + 4233872 := by
  constructor
  · have arg_eq : 82 + 576 * (29006 + 32768 * k) = 18874368 * k + 16707538 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16707538) = 9437184 * k + 8353769 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8353769) = 14155776 * k + 12530654 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12530654) = 7077888 * k + 6265327 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6265327) = 10616832 * k + 9397991 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9397991) = 15925248 * k + 14096987 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14096987) = 23887872 * k + 21145481 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 21145481) = 35831808 * k + 31718222 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 31718222) = 17915904 * k + 15859111 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 15859111) = 26873856 * k + 23788667 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 23788667) = 40310784 * k + 35683001 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 35683001) = 60466176 * k + 53524502 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 53524502) = 30233088 * k + 26762251 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 26762251) = 45349632 * k + 40143377 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 40143377) = 68024448 * k + 60215066 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 60215066) = 34012224 * k + 30107533 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 30107533) = 51018336 * k + 45161300 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 45161300) = 25509168 * k + 22580650 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 22580650) = 12754584 * k + 11290325 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 11290325) = 19131876 * k + 16935488 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 16935488) = 9565938 * k + 8467744 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 8467744) = 4782969 * k + 4233872 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (29006 + 32768 * k)) - 1 = 169869312 * k + 150367841 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 150367841) = 254803968 * k + 225551762 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 225551762) = 127401984 * k + 112775881 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 112775881) = 191102976 * k + 169163822 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 169163822) = 95551488 * k + 84581911 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 84581911) = 143327232 * k + 126872867 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 126872867) = 214990848 * k + 190309301 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 190309301) = 322486272 * k + 285463952 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 285463952) = 161243136 * k + 142731976 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 142731976) = 80621568 * k + 71365988 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 71365988) = 40310784 * k + 35682994 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 35682994) = 20155392 * k + 17841497 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 17841497) = 30233088 * k + 26762246 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 26762246) = 15116544 * k + 13381123 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 13381123) = 22674816 * k + 20071685 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 20071685) = 34012224 * k + 30107528 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 30107528) = 17006112 * k + 15053764 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 15053764) = 8503056 * k + 7526882 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 7526882) = 4251528 * k + 3763441 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3763441) = 6377292 * k + 5645162 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 5645162) = 3188646 * k + 2822581 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2822581) = 4782969 * k + 4233872 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_29369 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (29369 + 32768 * k)) = 531441 * k + 476318 ∧
    shortcutStep^[21] (9 * (82 + 576 * (29369 + 32768 * k)) - 1) = 531441 * k + 476318 := by
  constructor
  · have arg_eq : 82 + 576 * (29369 + 32768 * k) = 18874368 * k + 16916626 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16916626) = 9437184 * k + 8458313 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8458313) = 14155776 * k + 12687470 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12687470) = 7077888 * k + 6343735 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6343735) = 10616832 * k + 9515603 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9515603) = 15925248 * k + 14273405 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14273405) = 23887872 * k + 21410108 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 21410108) = 11943936 * k + 10705054 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10705054) = 5971968 * k + 5352527 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5352527) = 8957952 * k + 8028791 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8028791) = 13436928 * k + 12043187 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12043187) = 20155392 * k + 18064781 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18064781) = 30233088 * k + 27097172 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 27097172) = 15116544 * k + 13548586 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 13548586) = 7558272 * k + 6774293 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6774293) = 11337408 * k + 10161440 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10161440) = 5668704 * k + 5080720 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5080720) = 2834352 * k + 2540360 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2540360) = 1417176 * k + 1270180 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1270180) = 708588 * k + 635090 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 635090) = 354294 * k + 317545 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 317545) = 531441 * k + 476318 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (29369 + 32768 * k)) - 1 = 169869312 * k + 152249633 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 152249633) = 254803968 * k + 228374450 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 228374450) = 127401984 * k + 114187225 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 114187225) = 191102976 * k + 171280838 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 171280838) = 95551488 * k + 85640419 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 85640419) = 143327232 * k + 128460629 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 128460629) = 214990848 * k + 192690944 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 192690944) = 107495424 * k + 96345472 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 96345472) = 53747712 * k + 48172736 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 48172736) = 26873856 * k + 24086368 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 24086368) = 13436928 * k + 12043184 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12043184) = 6718464 * k + 6021592 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6021592) = 3359232 * k + 3010796 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3010796) = 1679616 * k + 1505398 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1505398) = 839808 * k + 752699 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 752699) = 1259712 * k + 1129049 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1129049) = 1889568 * k + 1693574 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1693574) = 944784 * k + 846787 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 846787) = 1417176 * k + 1270181 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1270181) = 2125764 * k + 1905272 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1905272) = 1062882 * k + 952636 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 952636) = 531441 * k + 476318 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_29965 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (29965 + 32768 * k)) = 531441 * k + 485984 ∧
    shortcutStep^[21] (9 * (82 + 576 * (29965 + 32768 * k)) - 1) = 531441 * k + 485984 := by
  constructor
  · have arg_eq : 82 + 576 * (29965 + 32768 * k) = 18874368 * k + 17259922 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17259922) = 9437184 * k + 8629961 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8629961) = 14155776 * k + 12944942 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12944942) = 7077888 * k + 6472471 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6472471) = 10616832 * k + 9708707 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9708707) = 15925248 * k + 14563061 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14563061) = 23887872 * k + 21844592 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 21844592) = 11943936 * k + 10922296 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10922296) = 5971968 * k + 5461148 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5461148) = 2985984 * k + 2730574 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2730574) = 1492992 * k + 1365287 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 1365287) = 2239488 * k + 2047931 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 2047931) = 3359232 * k + 3071897 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3071897) = 5038848 * k + 4607846 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4607846) = 2519424 * k + 2303923 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2303923) = 3779136 * k + 3455885 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3455885) = 5668704 * k + 5183828 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5183828) = 2834352 * k + 2591914 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2591914) = 1417176 * k + 1295957 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1295957) = 2125764 * k + 1943936 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1943936) = 1062882 * k + 971968 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 971968) = 531441 * k + 485984 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (29965 + 32768 * k)) - 1 = 169869312 * k + 155339297 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 155339297) = 254803968 * k + 233008946 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 233008946) = 127401984 * k + 116504473 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 116504473) = 191102976 * k + 174756710 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 174756710) = 95551488 * k + 87378355 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 87378355) = 143327232 * k + 131067533 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 131067533) = 214990848 * k + 196601300 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 196601300) = 107495424 * k + 98300650 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 98300650) = 53747712 * k + 49150325 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 49150325) = 80621568 * k + 73725488 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 73725488) = 40310784 * k + 36862744 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 36862744) = 20155392 * k + 18431372 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18431372) = 10077696 * k + 9215686 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9215686) = 5038848 * k + 4607843 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4607843) = 7558272 * k + 6911765 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6911765) = 11337408 * k + 10367648 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10367648) = 5668704 * k + 5183824 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5183824) = 2834352 * k + 2591912 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2591912) = 1417176 * k + 1295956 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1295956) = 708588 * k + 647978 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 647978) = 354294 * k + 323989 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 323989) = 531441 * k + 485984 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_30137 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (30137 + 32768 * k)) = 531441 * k + 488774 ∧
    shortcutStep^[21] (9 * (82 + 576 * (30137 + 32768 * k)) - 1) = 531441 * k + 488774 := by
  constructor
  · have arg_eq : 82 + 576 * (30137 + 32768 * k) = 18874368 * k + 17358994 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17358994) = 9437184 * k + 8679497 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8679497) = 14155776 * k + 13019246 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13019246) = 7077888 * k + 6509623 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6509623) = 10616832 * k + 9764435 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9764435) = 15925248 * k + 14646653 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14646653) = 23887872 * k + 21969980 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 21969980) = 11943936 * k + 10984990 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 10984990) = 5971968 * k + 5492495 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5492495) = 8957952 * k + 8238743 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8238743) = 13436928 * k + 12358115 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12358115) = 20155392 * k + 18537173 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18537173) = 30233088 * k + 27805760 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 27805760) = 15116544 * k + 13902880 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 13902880) = 7558272 * k + 6951440 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 6951440) = 3779136 * k + 3475720 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3475720) = 1889568 * k + 1737860 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1737860) = 944784 * k + 868930 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 868930) = 472392 * k + 434465 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 434465) = 708588 * k + 651698 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 651698) = 354294 * k + 325849 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 325849) = 531441 * k + 488774 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (30137 + 32768 * k)) - 1 = 169869312 * k + 156230945 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 156230945) = 254803968 * k + 234346418 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 234346418) = 127401984 * k + 117173209 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 117173209) = 191102976 * k + 175759814 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 175759814) = 95551488 * k + 87879907 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 87879907) = 143327232 * k + 131819861 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 131819861) = 214990848 * k + 197729792 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 197729792) = 107495424 * k + 98864896 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 98864896) = 53747712 * k + 49432448 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 49432448) = 26873856 * k + 24716224 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 24716224) = 13436928 * k + 12358112 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12358112) = 6718464 * k + 6179056 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6179056) = 3359232 * k + 3089528 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3089528) = 1679616 * k + 1544764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1544764) = 839808 * k + 772382 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 772382) = 419904 * k + 386191 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 386191) = 629856 * k + 579287 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 579287) = 944784 * k + 868931 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 868931) = 1417176 * k + 1303397 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1303397) = 2125764 * k + 1955096 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1955096) = 1062882 * k + 977548 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 977548) = 531441 * k + 488774 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_30733 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (30733 + 32768 * k)) = 531441 * k + 498440 ∧
    shortcutStep^[21] (9 * (82 + 576 * (30733 + 32768 * k)) - 1) = 531441 * k + 498440 := by
  constructor
  · have arg_eq : 82 + 576 * (30733 + 32768 * k) = 18874368 * k + 17702290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17702290) = 9437184 * k + 8851145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8851145) = 14155776 * k + 13276718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13276718) = 7077888 * k + 6638359 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6638359) = 10616832 * k + 9957539 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9957539) = 15925248 * k + 14936309 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14936309) = 23887872 * k + 22404464 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22404464) = 11943936 * k + 11202232 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11202232) = 5971968 * k + 5601116 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5601116) = 2985984 * k + 2800558 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2800558) = 1492992 * k + 1400279 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 1400279) = 2239488 * k + 2100419 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 2100419) = 3359232 * k + 3150629 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3150629) = 5038848 * k + 4725944 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4725944) = 2519424 * k + 2362972 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2362972) = 1259712 * k + 1181486 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1181486) = 629856 * k + 590743 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 590743) = 944784 * k + 886115 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 886115) = 1417176 * k + 1329173 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1329173) = 2125764 * k + 1993760 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1993760) = 1062882 * k + 996880 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 996880) = 531441 * k + 498440 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (30733 + 32768 * k)) - 1 = 169869312 * k + 159320609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 159320609) = 254803968 * k + 238980914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 238980914) = 127401984 * k + 119490457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 119490457) = 191102976 * k + 179235686 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 179235686) = 95551488 * k + 89617843 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 89617843) = 143327232 * k + 134426765 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 134426765) = 214990848 * k + 201640148 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 201640148) = 107495424 * k + 100820074 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 100820074) = 53747712 * k + 50410037 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 50410037) = 80621568 * k + 75615056 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 75615056) = 40310784 * k + 37807528 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 37807528) = 20155392 * k + 18903764 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18903764) = 10077696 * k + 9451882 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9451882) = 5038848 * k + 4725941 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4725941) = 7558272 * k + 7088912 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7088912) = 3779136 * k + 3544456 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3544456) = 1889568 * k + 1772228 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1772228) = 944784 * k + 886114 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 886114) = 472392 * k + 443057 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 443057) = 708588 * k + 664586 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 664586) = 354294 * k + 332293 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 332293) = 531441 * k + 498440 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_30753 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (30753 + 32768 * k)) = 531441 * k + 498764 ∧
    shortcutStep^[21] (9 * (82 + 576 * (30753 + 32768 * k)) - 1) = 531441 * k + 498764 := by
  constructor
  · have arg_eq : 82 + 576 * (30753 + 32768 * k) = 18874368 * k + 17713810 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17713810) = 9437184 * k + 8856905 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8856905) = 14155776 * k + 13285358 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13285358) = 7077888 * k + 6642679 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6642679) = 10616832 * k + 9964019 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9964019) = 15925248 * k + 14946029 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14946029) = 23887872 * k + 22419044 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22419044) = 11943936 * k + 11209522 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11209522) = 5971968 * k + 5604761 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5604761) = 8957952 * k + 8407142 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8407142) = 4478976 * k + 4203571 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 4203571) = 6718464 * k + 6305357 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6305357) = 10077696 * k + 9458036 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9458036) = 5038848 * k + 4729018 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4729018) = 2519424 * k + 2364509 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2364509) = 3779136 * k + 3546764 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3546764) = 1889568 * k + 1773382 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1773382) = 944784 * k + 886691 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 886691) = 1417176 * k + 1330037 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1330037) = 2125764 * k + 1995056 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1995056) = 1062882 * k + 997528 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 997528) = 531441 * k + 498764 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (30753 + 32768 * k)) - 1 = 169869312 * k + 159424289 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 159424289) = 254803968 * k + 239136434 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 239136434) = 127401984 * k + 119568217 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 119568217) = 191102976 * k + 179352326 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 179352326) = 95551488 * k + 89676163 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 89676163) = 143327232 * k + 134514245 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 134514245) = 214990848 * k + 201771368 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 201771368) = 107495424 * k + 100885684 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 100885684) = 53747712 * k + 50442842 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 50442842) = 26873856 * k + 25221421 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25221421) = 40310784 * k + 37832132 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 37832132) = 20155392 * k + 18916066 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18916066) = 10077696 * k + 9458033 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9458033) = 15116544 * k + 14187050 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14187050) = 7558272 * k + 7093525 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7093525) = 11337408 * k + 10640288 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10640288) = 5668704 * k + 5320144 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5320144) = 2834352 * k + 2660072 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2660072) = 1417176 * k + 1330036 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1330036) = 708588 * k + 665018 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 665018) = 354294 * k + 332509 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 332509) = 531441 * k + 498764 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_30875 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (30875 + 32768 * k)) = 4782969 * k + 4506680 ∧
    shortcutStep^[21] (9 * (82 + 576 * (30875 + 32768 * k)) - 1) = 4782969 * k + 4506680 := by
  constructor
  · have arg_eq : 82 + 576 * (30875 + 32768 * k) = 18874368 * k + 17784082 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17784082) = 9437184 * k + 8892041 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8892041) = 14155776 * k + 13338062 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13338062) = 7077888 * k + 6669031 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6669031) = 10616832 * k + 10003547 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10003547) = 15925248 * k + 15005321 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15005321) = 23887872 * k + 22507982 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22507982) = 11943936 * k + 11253991 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11253991) = 17915904 * k + 16880987 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 16880987) = 26873856 * k + 25321481 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25321481) = 40310784 * k + 37982222 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 37982222) = 20155392 * k + 18991111 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 18991111) = 30233088 * k + 28486667 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 28486667) = 45349632 * k + 42730001 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 42730001) = 68024448 * k + 64095002 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 64095002) = 34012224 * k + 32047501 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 32047501) = 51018336 * k + 48071252 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (51018336 * k + 48071252) = 25509168 * k + 24035626 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 24035626) = 12754584 * k + 12017813 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 12017813) = 19131876 * k + 18026720 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 18026720) = 9565938 * k + 9013360 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 9013360) = 4782969 * k + 4506680 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (30875 + 32768 * k)) - 1 = 169869312 * k + 160056737 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 160056737) = 254803968 * k + 240085106 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 240085106) = 127401984 * k + 120042553 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 120042553) = 191102976 * k + 180063830 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 180063830) = 95551488 * k + 90031915 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 90031915) = 143327232 * k + 135047873 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 135047873) = 214990848 * k + 202571810 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 202571810) = 107495424 * k + 101285905 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 101285905) = 161243136 * k + 151928858 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 151928858) = 80621568 * k + 75964429 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 75964429) = 120932352 * k + 113946644 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (120932352 * k + 113946644) = 60466176 * k + 56973322 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 56973322) = 30233088 * k + 28486661 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 28486661) = 45349632 * k + 42729992 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 42729992) = 22674816 * k + 21364996 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 21364996) = 11337408 * k + 10682498 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10682498) = 5668704 * k + 5341249 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5341249) = 8503056 * k + 8011874 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8011874) = 4251528 * k + 4005937 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4005937) = 6377292 * k + 6008906 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6008906) = 3188646 * k + 3004453 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3004453) = 4782969 * k + 4506680 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31454 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31454 + 32768 * k)) = 1594323 * k + 1530398 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31454 + 32768 * k)) - 1) = 1594323 * k + 1530398 := by
  constructor
  · have arg_eq : 82 + 576 * (31454 + 32768 * k) = 18874368 * k + 18117586 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18117586) = 9437184 * k + 9058793 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9058793) = 14155776 * k + 13588190 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13588190) = 7077888 * k + 6794095 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6794095) = 10616832 * k + 10191143 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10191143) = 15925248 * k + 15286715 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15286715) = 23887872 * k + 22930073 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22930073) = 35831808 * k + 34395110 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 34395110) = 17915904 * k + 17197555 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 17197555) = 26873856 * k + 25796333 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25796333) = 40310784 * k + 38694500 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 38694500) = 20155392 * k + 19347250 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19347250) = 10077696 * k + 9673625 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9673625) = 15116544 * k + 14510438 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14510438) = 7558272 * k + 7255219 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7255219) = 11337408 * k + 10882829 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10882829) = 17006112 * k + 16324244 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 16324244) = 8503056 * k + 8162122 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8162122) = 4251528 * k + 4081061 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4081061) = 6377292 * k + 6121592 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6121592) = 3188646 * k + 3060796 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3060796) = 1594323 * k + 1530398 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31454 + 32768 * k)) - 1 = 169869312 * k + 163058273 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 163058273) = 254803968 * k + 244587410 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 244587410) = 127401984 * k + 122293705 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 122293705) = 191102976 * k + 183440558 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 183440558) = 95551488 * k + 91720279 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 91720279) = 143327232 * k + 137580419 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 137580419) = 214990848 * k + 206370629 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 206370629) = 322486272 * k + 309555944 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 309555944) = 161243136 * k + 154777972 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 154777972) = 80621568 * k + 77388986 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 77388986) = 40310784 * k + 38694493 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 38694493) = 60466176 * k + 58041740 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 58041740) = 30233088 * k + 29020870 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29020870) = 15116544 * k + 14510435 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14510435) = 22674816 * k + 21765653 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 21765653) = 34012224 * k + 32648480 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 32648480) = 17006112 * k + 16324240 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 16324240) = 8503056 * k + 8162120 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8162120) = 4251528 * k + 4081060 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4081060) = 2125764 * k + 2040530 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2040530) = 1062882 * k + 1020265 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1020265) = 1594323 * k + 1530398 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31523 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31523 + 32768 * k)) = 14348907 * k + 13803797 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31523 + 32768 * k)) - 1) = 14348907 * k + 13803797 := by
  constructor
  · have arg_eq : 82 + 576 * (31523 + 32768 * k) = 18874368 * k + 18157330 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18157330) = 9437184 * k + 9078665 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9078665) = 14155776 * k + 13617998 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13617998) = 7077888 * k + 6808999 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6808999) = 10616832 * k + 10213499 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10213499) = 15925248 * k + 15320249 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15320249) = 23887872 * k + 22980374 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22980374) = 11943936 * k + 11490187 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11490187) = 17915904 * k + 17235281 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 17235281) = 26873856 * k + 25852922 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25852922) = 13436928 * k + 12926461 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12926461) = 20155392 * k + 19389692 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19389692) = 10077696 * k + 9694846 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9694846) = 5038848 * k + 4847423 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4847423) = 7558272 * k + 7271135 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7271135) = 11337408 * k + 10906703 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10906703) = 17006112 * k + 16360055 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 16360055) = 25509168 * k + 24540083 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (25509168 * k + 24540083) = 38263752 * k + 36810125 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (38263752 * k + 36810125) = 57395628 * k + 55215188 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (57395628 * k + 55215188) = 28697814 * k + 27607594 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (28697814 * k + 27607594) = 14348907 * k + 13803797 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31523 + 32768 * k)) - 1 = 169869312 * k + 163415969 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 163415969) = 254803968 * k + 245123954 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 245123954) = 127401984 * k + 122561977 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 122561977) = 191102976 * k + 183842966 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 183842966) = 95551488 * k + 91921483 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 91921483) = 143327232 * k + 137882225 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 137882225) = 214990848 * k + 206823338 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 206823338) = 107495424 * k + 103411669 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 103411669) = 161243136 * k + 155117504 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 155117504) = 80621568 * k + 77558752 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 77558752) = 40310784 * k + 38779376 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 38779376) = 20155392 * k + 19389688 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19389688) = 10077696 * k + 9694844 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9694844) = 5038848 * k + 4847422 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4847422) = 2519424 * k + 2423711 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2423711) = 3779136 * k + 3635567 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3635567) = 5668704 * k + 5453351 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5453351) = 8503056 * k + 8180027 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8180027) = 12754584 * k + 12270041 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (12754584 * k + 12270041) = 19131876 * k + 18405062 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (19131876 * k + 18405062) = 9565938 * k + 9202531 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (9565938 * k + 9202531) = 14348907 * k + 13803797 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31545 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31545 + 32768 * k)) = 1594323 * k + 1534826 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31545 + 32768 * k)) - 1) = 1594323 * k + 1534826 := by
  constructor
  · have arg_eq : 82 + 576 * (31545 + 32768 * k) = 18874368 * k + 18170002 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18170002) = 9437184 * k + 9085001 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9085001) = 14155776 * k + 13627502 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13627502) = 7077888 * k + 6813751 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6813751) = 10616832 * k + 10220627 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10220627) = 15925248 * k + 15330941 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15330941) = 23887872 * k + 22996412 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 22996412) = 11943936 * k + 11498206 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11498206) = 5971968 * k + 5749103 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5749103) = 8957952 * k + 8623655 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8623655) = 13436928 * k + 12935483 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12935483) = 20155392 * k + 19403225 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19403225) = 30233088 * k + 29104838 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29104838) = 15116544 * k + 14552419 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14552419) = 22674816 * k + 21828629 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 21828629) = 34012224 * k + 32742944 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 32742944) = 17006112 * k + 16371472 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 16371472) = 8503056 * k + 8185736 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8185736) = 4251528 * k + 4092868 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4092868) = 2125764 * k + 2046434 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2046434) = 1062882 * k + 1023217 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1023217) = 1594323 * k + 1534826 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31545 + 32768 * k)) - 1 = 169869312 * k + 163530017 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 163530017) = 254803968 * k + 245295026 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 245295026) = 127401984 * k + 122647513 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 122647513) = 191102976 * k + 183971270 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 183971270) = 95551488 * k + 91985635 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 91985635) = 143327232 * k + 137978453 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 137978453) = 214990848 * k + 206967680 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 206967680) = 107495424 * k + 103483840 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 103483840) = 53747712 * k + 51741920 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 51741920) = 26873856 * k + 25870960 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25870960) = 13436928 * k + 12935480 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12935480) = 6718464 * k + 6467740 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6467740) = 3359232 * k + 3233870 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3233870) = 1679616 * k + 1616935 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1616935) = 2519424 * k + 2425403 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2425403) = 3779136 * k + 3638105 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3638105) = 5668704 * k + 5457158 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5457158) = 2834352 * k + 2728579 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2728579) = 4251528 * k + 4092869 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4092869) = 6377292 * k + 6139304 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6139304) = 3188646 * k + 3069652 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3069652) = 1594323 * k + 1534826 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31705 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31705 + 32768 * k)) = 1594323 * k + 1542611 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31705 + 32768 * k)) - 1) = 1594323 * k + 1542611 := by
  constructor
  · have arg_eq : 82 + 576 * (31705 + 32768 * k) = 18874368 * k + 18262162 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18262162) = 9437184 * k + 9131081 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9131081) = 14155776 * k + 13696622 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13696622) = 7077888 * k + 6848311 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6848311) = 10616832 * k + 10272467 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10272467) = 15925248 * k + 15408701 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15408701) = 23887872 * k + 23113052 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 23113052) = 11943936 * k + 11556526 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11556526) = 5971968 * k + 5778263 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5778263) = 8957952 * k + 8667395 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8667395) = 13436928 * k + 13001093 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13001093) = 20155392 * k + 19501640 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19501640) = 10077696 * k + 9750820 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9750820) = 5038848 * k + 4875410 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4875410) = 2519424 * k + 2437705 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2437705) = 3779136 * k + 3656558 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3656558) = 1889568 * k + 1828279 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1828279) = 2834352 * k + 2742419 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2742419) = 4251528 * k + 4113629 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4113629) = 6377292 * k + 6170444 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6170444) = 3188646 * k + 3085222 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3085222) = 1594323 * k + 1542611 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31705 + 32768 * k)) - 1 = 169869312 * k + 164359457 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 164359457) = 254803968 * k + 246539186 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 246539186) = 127401984 * k + 123269593 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123269593) = 191102976 * k + 184904390 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 184904390) = 95551488 * k + 92452195 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92452195) = 143327232 * k + 138678293 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 138678293) = 214990848 * k + 208017440 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 208017440) = 107495424 * k + 104008720 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 104008720) = 53747712 * k + 52004360 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 52004360) = 26873856 * k + 26002180 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26002180) = 13436928 * k + 13001090 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13001090) = 6718464 * k + 6500545 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6500545) = 10077696 * k + 9750818 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9750818) = 5038848 * k + 4875409 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4875409) = 7558272 * k + 7313114 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7313114) = 3779136 * k + 3656557 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3656557) = 5668704 * k + 5484836 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5484836) = 2834352 * k + 2742418 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2742418) = 1417176 * k + 1371209 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1371209) = 2125764 * k + 2056814 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2056814) = 1062882 * k + 1028407 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1028407) = 1594323 * k + 1542611 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31710 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31710 + 32768 * k)) = 1594323 * k + 1542854 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31710 + 32768 * k)) - 1) = 1594323 * k + 1542854 := by
  constructor
  · have arg_eq : 82 + 576 * (31710 + 32768 * k) = 18874368 * k + 18265042 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18265042) = 9437184 * k + 9132521 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9132521) = 14155776 * k + 13698782 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13698782) = 7077888 * k + 6849391 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6849391) = 10616832 * k + 10274087 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10274087) = 15925248 * k + 15411131 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15411131) = 23887872 * k + 23116697 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 23116697) = 35831808 * k + 34675046 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 34675046) = 17915904 * k + 17337523 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 17337523) = 26873856 * k + 26006285 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26006285) = 40310784 * k + 39009428 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 39009428) = 20155392 * k + 19504714 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19504714) = 10077696 * k + 9752357 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9752357) = 15116544 * k + 14628536 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14628536) = 7558272 * k + 7314268 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7314268) = 3779136 * k + 3657134 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3657134) = 1889568 * k + 1828567 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1828567) = 2834352 * k + 2742851 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2742851) = 4251528 * k + 4114277 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4114277) = 6377292 * k + 6171416 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6171416) = 3188646 * k + 3085708 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3085708) = 1594323 * k + 1542854 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31710 + 32768 * k)) - 1 = 169869312 * k + 164385377 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 164385377) = 254803968 * k + 246578066 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 246578066) = 127401984 * k + 123289033 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123289033) = 191102976 * k + 184933550 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 184933550) = 95551488 * k + 92466775 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92466775) = 143327232 * k + 138700163 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 138700163) = 214990848 * k + 208050245 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 208050245) = 322486272 * k + 312075368 := by
      rw [step_odd (by omega)]; omega
    have s7 : shortcutStep (322486272 * k + 312075368) = 161243136 * k + 156037684 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 156037684) = 80621568 * k + 78018842 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 78018842) = 40310784 * k + 39009421 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 39009421) = 60466176 * k + 58514132 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (60466176 * k + 58514132) = 30233088 * k + 29257066 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29257066) = 15116544 * k + 14628533 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14628533) = 22674816 * k + 21942800 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 21942800) = 11337408 * k + 10971400 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10971400) = 5668704 * k + 5485700 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5485700) = 2834352 * k + 2742850 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2742850) = 1417176 * k + 1371425 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1371425) = 2125764 * k + 2057138 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2057138) = 1062882 * k + 1028569 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1028569) = 1594323 * k + 1542854 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31747 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31747 + 32768 * k)) = 1594323 * k + 1544654 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31747 + 32768 * k)) - 1) = 1594323 * k + 1544654 := by
  constructor
  · have arg_eq : 82 + 576 * (31747 + 32768 * k) = 18874368 * k + 18286354 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18286354) = 9437184 * k + 9143177 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9143177) = 14155776 * k + 13714766 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13714766) = 7077888 * k + 6857383 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6857383) = 10616832 * k + 10286075 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10286075) = 15925248 * k + 15429113 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15429113) = 23887872 * k + 23143670 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 23143670) = 11943936 * k + 11571835 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11571835) = 17915904 * k + 17357753 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (17915904 * k + 17357753) = 26873856 * k + 26036630 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26036630) = 13436928 * k + 13018315 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13018315) = 20155392 * k + 19527473 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19527473) = 30233088 * k + 29291210 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29291210) = 15116544 * k + 14645605 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14645605) = 22674816 * k + 21968408 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 21968408) = 11337408 * k + 10984204 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10984204) = 5668704 * k + 5492102 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5492102) = 2834352 * k + 2746051 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2746051) = 4251528 * k + 4119077 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4119077) = 6377292 * k + 6178616 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6178616) = 3188646 * k + 3089308 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3089308) = 1594323 * k + 1544654 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31747 + 32768 * k)) - 1 = 169869312 * k + 164577185 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 164577185) = 254803968 * k + 246865778 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 246865778) = 127401984 * k + 123432889 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123432889) = 191102976 * k + 185149334 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 185149334) = 95551488 * k + 92574667 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92574667) = 143327232 * k + 138862001 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 138862001) = 214990848 * k + 208293002 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 208293002) = 107495424 * k + 104146501 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 104146501) = 161243136 * k + 156219752 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (161243136 * k + 156219752) = 80621568 * k + 78109876 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 78109876) = 40310784 * k + 39054938 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 39054938) = 20155392 * k + 19527469 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19527469) = 30233088 * k + 29291204 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29291204) = 15116544 * k + 14645602 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14645602) = 7558272 * k + 7322801 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7322801) = 11337408 * k + 10984202 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10984202) = 5668704 * k + 5492101 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5492101) = 8503056 * k + 8238152 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 8238152) = 4251528 * k + 4119076 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4119076) = 2125764 * k + 2059538 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2059538) = 1062882 * k + 1029769 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1029769) = 1594323 * k + 1544654 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_31801 (k : ℕ) :
    shortcutStep^[21] (82 + 576 * (31801 + 32768 * k)) = 1594323 * k + 1547282 ∧
    shortcutStep^[21] (9 * (82 + 576 * (31801 + 32768 * k)) - 1) = 1594323 * k + 1547282 := by
  constructor
  · have arg_eq : 82 + 576 * (31801 + 32768 * k) = 18874368 * k + 18317458 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18317458) = 9437184 * k + 9158729 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9158729) = 14155776 * k + 13738094 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13738094) = 7077888 * k + 6869047 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6869047) = 10616832 * k + 10303571 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10303571) = 15925248 * k + 15455357 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15455357) = 23887872 * k + 23183036 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (23887872 * k + 23183036) = 11943936 * k + 11591518 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (11943936 * k + 11591518) = 5971968 * k + 5795759 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5795759) = 8957952 * k + 8693639 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 8693639) = 13436928 * k + 13040459 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13040459) = 20155392 * k + 19560689 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19560689) = 30233088 * k + 29341034 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 29341034) = 15116544 * k + 14670517 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14670517) = 22674816 * k + 22005776 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 22005776) = 11337408 * k + 11002888 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 11002888) = 5668704 * k + 5501444 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5501444) = 2834352 * k + 2750722 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2750722) = 1417176 * k + 1375361 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1375361) = 2125764 * k + 2063042 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2063042) = 1062882 * k + 1031521 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1031521) = 1594323 * k + 1547282 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (82 + 576 * (31801 + 32768 * k)) - 1 = 169869312 * k + 164857121 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 164857121) = 254803968 * k + 247285682 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 247285682) = 127401984 * k + 123642841 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123642841) = 191102976 * k + 185464262 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 185464262) = 95551488 * k + 92732131 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92732131) = 143327232 * k + 139098197 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 139098197) = 214990848 * k + 208647296 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (214990848 * k + 208647296) = 107495424 * k + 104323648 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (107495424 * k + 104323648) = 53747712 * k + 52161824 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 52161824) = 26873856 * k + 26080912 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26080912) = 13436928 * k + 13040456 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13040456) = 6718464 * k + 6520228 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6520228) = 3359232 * k + 3260114 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3260114) = 1679616 * k + 1630057 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1630057) = 2519424 * k + 2445086 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2445086) = 1259712 * k + 1222543 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1222543) = 1889568 * k + 1833815 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1833815) = 2834352 * k + 2750723 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2750723) = 4251528 * k + 4126085 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4126085) = 6377292 * k + 6189128 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6189128) = 3188646 * k + 3094564 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3094564) = 1594323 * k + 1547282 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

end CollatzConjecture.QBDirectMeeting21H
