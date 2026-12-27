import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard18 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard18

open CollatzConjecture.QBDirectMeeting

theorem meet23_24510 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (24510 + 32768 * k)) = 4782969 * k + 3577727 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (24510 + 32768 * k)) - 1) = 4782969 * k + 3577727 := by
  constructor
  · have arg_eq : 2098 + 2304 * (24510 + 32768 * k) = 75497472 * k + 56473138 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 56473138) = 37748736 * k + 28236569 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 28236569) = 56623104 * k + 42354854 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 42354854) = 28311552 * k + 21177427 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 21177427) = 42467328 * k + 31766141 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 31766141) = 63700992 * k + 47649212 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 47649212) = 31850496 * k + 23824606 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23824606) = 15925248 * k + 11912303 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11912303) = 23887872 * k + 17868455 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17868455) = 35831808 * k + 26802683 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 26802683) = 53747712 * k + 40204025 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 40204025) = 80621568 * k + 60306038 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 60306038) = 40310784 * k + 30153019 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 30153019) = 60466176 * k + 45229529 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 45229529) = 90699264 * k + 67844294 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 67844294) = 45349632 * k + 33922147 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 33922147) = 68024448 * k + 50883221 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 50883221) = 102036672 * k + 76324832 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 76324832) = 51018336 * k + 38162416 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 38162416) = 25509168 * k + 19081208 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 19081208) = 12754584 * k + 9540604 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9540604) = 6377292 * k + 4770302 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4770302) = 3188646 * k + 2385151 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2385151) = 4782969 * k + 3577727 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (24510 + 32768 * k)) - 1 = 679477248 * k + 508258241 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 508258241) = 1019215872 * k + 762387362 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 762387362) = 509607936 * k + 381193681 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 381193681) = 764411904 * k + 571790522 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 571790522) = 382205952 * k + 285895261 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 285895261) = 573308928 * k + 428842892 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 428842892) = 286654464 * k + 214421446 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 214421446) = 143327232 * k + 107210723 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 107210723) = 214990848 * k + 160816085 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 160816085) = 322486272 * k + 241224128 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 241224128) = 161243136 * k + 120612064 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 120612064) = 80621568 * k + 60306032 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 60306032) = 40310784 * k + 30153016 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 30153016) = 20155392 * k + 15076508 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 15076508) = 10077696 * k + 7538254 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7538254) = 5038848 * k + 3769127 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3769127) = 7558272 * k + 5653691 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5653691) = 11337408 * k + 8480537 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8480537) = 17006112 * k + 12720806 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12720806) = 8503056 * k + 6360403 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6360403) = 12754584 * k + 9540605 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9540605) = 19131876 * k + 14310908 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 14310908) = 9565938 * k + 7155454 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7155454) = 4782969 * k + 3577727 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_25069 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (25069 + 32768 * k)) = 4782969 * k + 3659321 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (25069 + 32768 * k)) - 1) = 4782969 * k + 3659321 := by
  constructor
  · have arg_eq : 2098 + 2304 * (25069 + 32768 * k) = 75497472 * k + 57761074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 57761074) = 37748736 * k + 28880537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 28880537) = 56623104 * k + 43320806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 43320806) = 28311552 * k + 21660403 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 21660403) = 42467328 * k + 32490605 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 32490605) = 63700992 * k + 48735908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 48735908) = 31850496 * k + 24367954 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 24367954) = 15925248 * k + 12183977 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12183977) = 23887872 * k + 18275966 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18275966) = 11943936 * k + 9137983 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9137983) = 17915904 * k + 13706975 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 13706975) = 26873856 * k + 20560463 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 20560463) = 40310784 * k + 30840695 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 30840695) = 60466176 * k + 46261043 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 46261043) = 90699264 * k + 69391565 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 69391565) = 136048896 * k + 104087348 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 104087348) = 68024448 * k + 52043674 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 52043674) = 34012224 * k + 26021837 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 26021837) = 51018336 * k + 39032756 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 39032756) = 25509168 * k + 19516378 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 19516378) = 12754584 * k + 9758189 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9758189) = 19131876 * k + 14637284 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 14637284) = 9565938 * k + 7318642 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7318642) = 4782969 * k + 3659321 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (25069 + 32768 * k)) - 1 = 679477248 * k + 519849665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 519849665) = 1019215872 * k + 779774498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 779774498) = 509607936 * k + 389887249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 389887249) = 764411904 * k + 584830874 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 584830874) = 382205952 * k + 292415437 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 292415437) = 573308928 * k + 438623156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 438623156) = 286654464 * k + 219311578 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 219311578) = 143327232 * k + 109655789 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 109655789) = 214990848 * k + 164483684 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 164483684) = 107495424 * k + 82241842 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 82241842) = 53747712 * k + 41120921 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 41120921) = 80621568 * k + 61681382 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 61681382) = 40310784 * k + 30840691 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 30840691) = 60466176 * k + 46261037 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 46261037) = 90699264 * k + 69391556 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 69391556) = 45349632 * k + 34695778 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 34695778) = 22674816 * k + 17347889 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 17347889) = 34012224 * k + 26021834 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 26021834) = 17006112 * k + 13010917 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13010917) = 25509168 * k + 19516376 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 19516376) = 12754584 * k + 9758188 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9758188) = 6377292 * k + 4879094 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4879094) = 3188646 * k + 2439547 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2439547) = 4782969 * k + 3659321 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_25460 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (25460 + 32768 * k)) = 1594323 * k + 1238798 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (25460 + 32768 * k)) - 1) = 1594323 * k + 1238798 := by
  constructor
  · have arg_eq : 2098 + 2304 * (25460 + 32768 * k) = 75497472 * k + 58661938 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 58661938) = 37748736 * k + 29330969 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 29330969) = 56623104 * k + 43996454 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 43996454) = 28311552 * k + 21998227 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 21998227) = 42467328 * k + 32997341 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 32997341) = 63700992 * k + 49496012 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 49496012) = 31850496 * k + 24748006 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 24748006) = 15925248 * k + 12374003 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12374003) = 23887872 * k + 18561005 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18561005) = 35831808 * k + 27841508 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 27841508) = 17915904 * k + 13920754 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 13920754) = 8957952 * k + 6960377 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 6960377) = 13436928 * k + 10440566 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 10440566) = 6718464 * k + 5220283 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5220283) = 10077696 * k + 7830425 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7830425) = 15116544 * k + 11745638 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11745638) = 7558272 * k + 5872819 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5872819) = 11337408 * k + 8809229 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8809229) = 17006112 * k + 13213844 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13213844) = 8503056 * k + 6606922 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6606922) = 4251528 * k + 3303461 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3303461) = 6377292 * k + 4955192 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4955192) = 3188646 * k + 2477596 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2477596) = 1594323 * k + 1238798 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (25460 + 32768 * k)) - 1 = 679477248 * k + 527957441 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 527957441) = 1019215872 * k + 791936162 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 791936162) = 509607936 * k + 395968081 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 395968081) = 764411904 * k + 593952122 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 593952122) = 382205952 * k + 296976061 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 296976061) = 573308928 * k + 445464092 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 445464092) = 286654464 * k + 222732046 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 222732046) = 143327232 * k + 111366023 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 111366023) = 214990848 * k + 167049035 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 167049035) = 322486272 * k + 250573553 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 250573553) = 483729408 * k + 375860330 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 375860330) = 241864704 * k + 187930165 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 187930165) = 362797056 * k + 281895248 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 281895248) = 181398528 * k + 140947624 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 140947624) = 90699264 * k + 70473812 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 70473812) = 45349632 * k + 35236906 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 35236906) = 22674816 * k + 17618453 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 17618453) = 34012224 * k + 26427680 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 26427680) = 17006112 * k + 13213840 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13213840) = 8503056 * k + 6606920 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6606920) = 4251528 * k + 3303460 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3303460) = 2125764 * k + 1651730 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1651730) = 1062882 * k + 825865 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 825865) = 1594323 * k + 1238798 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_25716 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (25716 + 32768 * k)) = 1594323 * k + 1251254 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (25716 + 32768 * k)) - 1) = 1594323 * k + 1251254 := by
  constructor
  · have arg_eq : 2098 + 2304 * (25716 + 32768 * k) = 75497472 * k + 59251762 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 59251762) = 37748736 * k + 29625881 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 29625881) = 56623104 * k + 44438822 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 44438822) = 28311552 * k + 22219411 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22219411) = 42467328 * k + 33329117 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 33329117) = 63700992 * k + 49993676 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 49993676) = 31850496 * k + 24996838 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 24996838) = 15925248 * k + 12498419 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12498419) = 23887872 * k + 18747629 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18747629) = 35831808 * k + 28121444 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28121444) = 17915904 * k + 14060722 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14060722) = 8957952 * k + 7030361 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7030361) = 13436928 * k + 10545542 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 10545542) = 6718464 * k + 5272771 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5272771) = 10077696 * k + 7909157 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7909157) = 15116544 * k + 11863736 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11863736) = 7558272 * k + 5931868 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5931868) = 3779136 * k + 2965934 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2965934) = 1889568 * k + 1482967 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1482967) = 2834352 * k + 2224451 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2224451) = 4251528 * k + 3336677 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3336677) = 6377292 * k + 5005016 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5005016) = 3188646 * k + 2502508 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2502508) = 1594323 * k + 1251254 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (25716 + 32768 * k)) - 1 = 679477248 * k + 533265857 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 533265857) = 1019215872 * k + 799898786 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 799898786) = 509607936 * k + 399949393 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 399949393) = 764411904 * k + 599924090 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 599924090) = 382205952 * k + 299962045 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 299962045) = 573308928 * k + 449943068 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 449943068) = 286654464 * k + 224971534 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 224971534) = 143327232 * k + 112485767 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 112485767) = 214990848 * k + 168728651 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 168728651) = 322486272 * k + 253092977 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 253092977) = 483729408 * k + 379639466 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (483729408 * k + 379639466) = 241864704 * k + 189819733 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 189819733) = 362797056 * k + 284729600 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 284729600) = 181398528 * k + 142364800 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 142364800) = 90699264 * k + 71182400 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 71182400) = 45349632 * k + 35591200 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 35591200) = 22674816 * k + 17795600 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 17795600) = 11337408 * k + 8897800 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8897800) = 5668704 * k + 4448900 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4448900) = 2834352 * k + 2224450 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2224450) = 1417176 * k + 1112225 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1112225) = 2125764 * k + 1668338 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1668338) = 1062882 * k + 834169 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 834169) = 1594323 * k + 1251254 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_25773 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (25773 + 32768 * k)) = 4782969 * k + 3762080 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (25773 + 32768 * k)) - 1) = 4782969 * k + 3762080 := by
  constructor
  · have arg_eq : 2098 + 2304 * (25773 + 32768 * k) = 75497472 * k + 59383090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 59383090) = 37748736 * k + 29691545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 29691545) = 56623104 * k + 44537318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 44537318) = 28311552 * k + 22268659 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22268659) = 42467328 * k + 33402989 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 33402989) = 63700992 * k + 50104484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 50104484) = 31850496 * k + 25052242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25052242) = 15925248 * k + 12526121 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12526121) = 23887872 * k + 18789182 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18789182) = 11943936 * k + 9394591 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9394591) = 17915904 * k + 14091887 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14091887) = 26873856 * k + 21137831 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21137831) = 40310784 * k + 31706747 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 31706747) = 60466176 * k + 47560121 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 47560121) = 90699264 * k + 71340182 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 71340182) = 45349632 * k + 35670091 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 35670091) = 68024448 * k + 53505137 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 53505137) = 102036672 * k + 80257706 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 80257706) = 51018336 * k + 40128853 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 40128853) = 76527504 * k + 60193280 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 60193280) = 38263752 * k + 30096640 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 30096640) = 19131876 * k + 15048320 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15048320) = 9565938 * k + 7524160 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7524160) = 4782969 * k + 3762080 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (25773 + 32768 * k)) - 1 = 679477248 * k + 534447809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 534447809) = 1019215872 * k + 801671714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 801671714) = 509607936 * k + 400835857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 400835857) = 764411904 * k + 601253786 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 601253786) = 382205952 * k + 300626893 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 300626893) = 573308928 * k + 450940340 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 450940340) = 286654464 * k + 225470170 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 225470170) = 143327232 * k + 112735085 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 112735085) = 214990848 * k + 169102628 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 169102628) = 107495424 * k + 84551314 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 84551314) = 53747712 * k + 42275657 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 42275657) = 80621568 * k + 63413486 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 63413486) = 40310784 * k + 31706743 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 31706743) = 60466176 * k + 47560115 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 47560115) = 90699264 * k + 71340173 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 71340173) = 136048896 * k + 107010260 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 107010260) = 68024448 * k + 53505130 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 53505130) = 34012224 * k + 26752565 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 26752565) = 51018336 * k + 40128848 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 40128848) = 25509168 * k + 20064424 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 20064424) = 12754584 * k + 10032212 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10032212) = 6377292 * k + 5016106 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5016106) = 3188646 * k + 2508053 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2508053) = 4782969 * k + 3762080 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_25774 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (25774 + 32768 * k)) = 4782969 * k + 3762227 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (25774 + 32768 * k)) - 1) = 4782969 * k + 3762227 := by
  constructor
  · have arg_eq : 2098 + 2304 * (25774 + 32768 * k) = 75497472 * k + 59385394 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 59385394) = 37748736 * k + 29692697 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 29692697) = 56623104 * k + 44539046 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 44539046) = 28311552 * k + 22269523 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22269523) = 42467328 * k + 33404285 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 33404285) = 63700992 * k + 50106428 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 50106428) = 31850496 * k + 25053214 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25053214) = 15925248 * k + 12526607 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12526607) = 23887872 * k + 18789911 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18789911) = 35831808 * k + 28184867 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28184867) = 53747712 * k + 42277301 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 42277301) = 80621568 * k + 63415952 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 63415952) = 40310784 * k + 31707976 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 31707976) = 20155392 * k + 15853988 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 15853988) = 10077696 * k + 7926994 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7926994) = 5038848 * k + 3963497 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3963497) = 7558272 * k + 5945246 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5945246) = 3779136 * k + 2972623 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2972623) = 5668704 * k + 4458935 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4458935) = 8503056 * k + 6688403 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6688403) = 12754584 * k + 10032605 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10032605) = 19131876 * k + 15048908 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15048908) = 9565938 * k + 7524454 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7524454) = 4782969 * k + 3762227 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (25774 + 32768 * k)) - 1 = 679477248 * k + 534468545 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 534468545) = 1019215872 * k + 801702818 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 801702818) = 509607936 * k + 400851409 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 400851409) = 764411904 * k + 601277114 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 601277114) = 382205952 * k + 300638557 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 300638557) = 573308928 * k + 450957836 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 450957836) = 286654464 * k + 225478918 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 225478918) = 143327232 * k + 112739459 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 112739459) = 214990848 * k + 169109189 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 169109189) = 322486272 * k + 253663784 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 253663784) = 161243136 * k + 126831892 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 126831892) = 80621568 * k + 63415946 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 63415946) = 40310784 * k + 31707973 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 31707973) = 60466176 * k + 47561960 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 47561960) = 30233088 * k + 23780980 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 23780980) = 15116544 * k + 11890490 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11890490) = 7558272 * k + 5945245 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5945245) = 11337408 * k + 8917868 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8917868) = 5668704 * k + 4458934 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4458934) = 2834352 * k + 2229467 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2229467) = 4251528 * k + 3344201 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3344201) = 6377292 * k + 5016302 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5016302) = 3188646 * k + 2508151 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2508151) = 4782969 * k + 3762227 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26009 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26009 + 32768 * k)) = 1594323 * k + 1265510 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26009 + 32768 * k)) - 1) = 1594323 * k + 1265510 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26009 + 32768 * k) = 75497472 * k + 59926834 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 59926834) = 37748736 * k + 29963417 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 29963417) = 56623104 * k + 44945126 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 44945126) = 28311552 * k + 22472563 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22472563) = 42467328 * k + 33708845 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 33708845) = 63700992 * k + 50563268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 50563268) = 31850496 * k + 25281634 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25281634) = 15925248 * k + 12640817 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12640817) = 23887872 * k + 18961226 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18961226) = 11943936 * k + 9480613 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9480613) = 17915904 * k + 14220920 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14220920) = 8957952 * k + 7110460 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7110460) = 4478976 * k + 3555230 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3555230) = 2239488 * k + 1777615 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1777615) = 3359232 * k + 2666423 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2666423) = 5038848 * k + 3999635 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3999635) = 7558272 * k + 5999453 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5999453) = 11337408 * k + 8999180 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8999180) = 5668704 * k + 4499590 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4499590) = 2834352 * k + 2249795 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2249795) = 4251528 * k + 3374693 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3374693) = 6377292 * k + 5062040 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5062040) = 3188646 * k + 2531020 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2531020) = 1594323 * k + 1265510 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26009 + 32768 * k)) - 1 = 679477248 * k + 539341505 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 539341505) = 1019215872 * k + 809012258 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 809012258) = 509607936 * k + 404506129 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 404506129) = 764411904 * k + 606759194 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 606759194) = 382205952 * k + 303379597 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 303379597) = 573308928 * k + 455069396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 455069396) = 286654464 * k + 227534698 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 227534698) = 143327232 * k + 113767349 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 113767349) = 214990848 * k + 170651024 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 170651024) = 107495424 * k + 85325512 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 85325512) = 53747712 * k + 42662756 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 42662756) = 26873856 * k + 21331378 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21331378) = 13436928 * k + 10665689 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 10665689) = 20155392 * k + 15998534 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 15998534) = 10077696 * k + 7999267 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7999267) = 15116544 * k + 11998901 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11998901) = 22674816 * k + 17998352 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 17998352) = 11337408 * k + 8999176 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8999176) = 5668704 * k + 4499588 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4499588) = 2834352 * k + 2249794 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2249794) = 1417176 * k + 1124897 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1124897) = 2125764 * k + 1687346 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1687346) = 1062882 * k + 843673 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 843673) = 1594323 * k + 1265510 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26054 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26054 + 32768 * k)) = 4782969 * k + 3803096 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26054 + 32768 * k)) - 1) = 4782969 * k + 3803096 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26054 + 32768 * k) = 75497472 * k + 60030514 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60030514) = 37748736 * k + 30015257 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30015257) = 56623104 * k + 45022886 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45022886) = 28311552 * k + 22511443 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22511443) = 42467328 * k + 33767165 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 33767165) = 63700992 * k + 50650748 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 50650748) = 31850496 * k + 25325374 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25325374) = 15925248 * k + 12662687 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12662687) = 23887872 * k + 18994031 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 18994031) = 35831808 * k + 28491047 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28491047) = 53747712 * k + 42736571 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 42736571) = 80621568 * k + 64104857 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 64104857) = 120932352 * k + 96157286 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 96157286) = 60466176 * k + 48078643 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 48078643) = 90699264 * k + 72117965 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 72117965) = 136048896 * k + 108176948 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 108176948) = 68024448 * k + 54088474 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 54088474) = 34012224 * k + 27044237 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27044237) = 51018336 * k + 40566356 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 40566356) = 25509168 * k + 20283178 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 20283178) = 12754584 * k + 10141589 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10141589) = 19131876 * k + 15212384 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15212384) = 9565938 * k + 7606192 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7606192) = 4782969 * k + 3803096 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26054 + 32768 * k)) - 1 = 679477248 * k + 540274625 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 540274625) = 1019215872 * k + 810411938 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 810411938) = 509607936 * k + 405205969 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 405205969) = 764411904 * k + 607808954 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 607808954) = 382205952 * k + 303904477 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 303904477) = 573308928 * k + 455856716 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 455856716) = 286654464 * k + 227928358 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 227928358) = 143327232 * k + 113964179 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 113964179) = 214990848 * k + 170946269 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 170946269) = 322486272 * k + 256419404 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 256419404) = 161243136 * k + 128209702 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 128209702) = 80621568 * k + 64104851 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 64104851) = 120932352 * k + 96157277 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 96157277) = 181398528 * k + 144235916 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 144235916) = 90699264 * k + 72117958 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 72117958) = 45349632 * k + 36058979 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36058979) = 68024448 * k + 54088469 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 54088469) = 102036672 * k + 81132704 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 81132704) = 51018336 * k + 40566352 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 40566352) = 25509168 * k + 20283176 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 20283176) = 12754584 * k + 10141588 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10141588) = 6377292 * k + 5070794 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5070794) = 3188646 * k + 2535397 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2535397) = 4782969 * k + 3803096 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26237 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26237 + 32768 * k)) = 4782969 * k + 3829808 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26237 + 32768 * k)) - 1) = 4782969 * k + 3829808 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26237 + 32768 * k) = 75497472 * k + 60452146 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60452146) = 37748736 * k + 30226073 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30226073) = 56623104 * k + 45339110 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45339110) = 28311552 * k + 22669555 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22669555) = 42467328 * k + 34004333 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34004333) = 63700992 * k + 51006500 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51006500) = 31850496 * k + 25503250 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25503250) = 15925248 * k + 12751625 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12751625) = 23887872 * k + 19127438 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19127438) = 11943936 * k + 9563719 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9563719) = 17915904 * k + 14345579 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14345579) = 26873856 * k + 21518369 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21518369) = 40310784 * k + 32277554 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32277554) = 20155392 * k + 16138777 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16138777) = 30233088 * k + 24208166 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24208166) = 15116544 * k + 12104083 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12104083) = 22674816 * k + 18156125 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18156125) = 34012224 * k + 27234188 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27234188) = 17006112 * k + 13617094 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13617094) = 8503056 * k + 6808547 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6808547) = 12754584 * k + 10212821 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10212821) = 19131876 * k + 15319232 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15319232) = 9565938 * k + 7659616 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7659616) = 4782969 * k + 3829808 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26237 + 32768 * k)) - 1 = 679477248 * k + 544069313 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 544069313) = 1019215872 * k + 816103970 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 816103970) = 509607936 * k + 408051985 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 408051985) = 764411904 * k + 612077978 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 612077978) = 382205952 * k + 306038989 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 306038989) = 573308928 * k + 459058484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 459058484) = 286654464 * k + 229529242 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 229529242) = 143327232 * k + 114764621 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 114764621) = 214990848 * k + 172146932 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 172146932) = 107495424 * k + 86073466 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 86073466) = 53747712 * k + 43036733 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43036733) = 80621568 * k + 64555100 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 64555100) = 40310784 * k + 32277550 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32277550) = 20155392 * k + 16138775 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16138775) = 30233088 * k + 24208163 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24208163) = 45349632 * k + 36312245 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36312245) = 68024448 * k + 54468368 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 54468368) = 34012224 * k + 27234184 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27234184) = 17006112 * k + 13617092 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13617092) = 8503056 * k + 6808546 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6808546) = 4251528 * k + 3404273 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3404273) = 6377292 * k + 5106410 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5106410) = 3188646 * k + 2553205 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2553205) = 4782969 * k + 3829808 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26330 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26330 + 32768 * k)) = 531441 * k + 427043 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26330 + 32768 * k)) - 1) = 531441 * k + 427043 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26330 + 32768 * k) = 75497472 * k + 60666418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60666418) = 37748736 * k + 30333209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30333209) = 56623104 * k + 45499814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45499814) = 28311552 * k + 22749907 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22749907) = 42467328 * k + 34124861 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34124861) = 63700992 * k + 51187292 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51187292) = 31850496 * k + 25593646 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25593646) = 15925248 * k + 12796823 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12796823) = 23887872 * k + 19195235 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19195235) = 35831808 * k + 28792853 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28792853) = 53747712 * k + 43189280 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43189280) = 26873856 * k + 21594640 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21594640) = 13436928 * k + 10797320 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 10797320) = 6718464 * k + 5398660 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 5398660) = 3359232 * k + 2699330 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2699330) = 1679616 * k + 1349665 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1349665) = 2519424 * k + 2024498 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2024498) = 1259712 * k + 1012249 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1012249) = 1889568 * k + 1518374 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1518374) = 944784 * k + 759187 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 759187) = 1417176 * k + 1138781 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1138781) = 2125764 * k + 1708172 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1708172) = 1062882 * k + 854086 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 854086) = 531441 * k + 427043 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26330 + 32768 * k)) - 1 = 679477248 * k + 545997761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 545997761) = 1019215872 * k + 818996642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 818996642) = 509607936 * k + 409498321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 409498321) = 764411904 * k + 614247482 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 614247482) = 382205952 * k + 307123741 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 307123741) = 573308928 * k + 460685612 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 460685612) = 286654464 * k + 230342806 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 230342806) = 143327232 * k + 115171403 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115171403) = 214990848 * k + 172757105 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 172757105) = 322486272 * k + 259135658 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 259135658) = 161243136 * k + 129567829 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 129567829) = 241864704 * k + 194351744 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 194351744) = 120932352 * k + 97175872 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 97175872) = 60466176 * k + 48587936 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 48587936) = 30233088 * k + 24293968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24293968) = 15116544 * k + 12146984 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12146984) = 7558272 * k + 6073492 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6073492) = 3779136 * k + 3036746 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3036746) = 1889568 * k + 1518373 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1518373) = 2834352 * k + 2277560 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2277560) = 1417176 * k + 1138780 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1138780) = 708588 * k + 569390 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 569390) = 354294 * k + 284695 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 284695) = 531441 * k + 427043 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26365 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26365 + 32768 * k)) = 4782969 * k + 3848492 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26365 + 32768 * k)) - 1) = 4782969 * k + 3848492 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26365 + 32768 * k) = 75497472 * k + 60747058 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60747058) = 37748736 * k + 30373529 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30373529) = 56623104 * k + 45560294 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45560294) = 28311552 * k + 22780147 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22780147) = 42467328 * k + 34170221 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34170221) = 63700992 * k + 51255332 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51255332) = 31850496 * k + 25627666 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25627666) = 15925248 * k + 12813833 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12813833) = 23887872 * k + 19220750 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19220750) = 11943936 * k + 9610375 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9610375) = 17915904 * k + 14415563 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14415563) = 26873856 * k + 21623345 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21623345) = 40310784 * k + 32435018 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32435018) = 20155392 * k + 16217509 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16217509) = 30233088 * k + 24326264 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24326264) = 15116544 * k + 12163132 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12163132) = 7558272 * k + 6081566 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6081566) = 3779136 * k + 3040783 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3040783) = 5668704 * k + 4561175 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4561175) = 8503056 * k + 6841763 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6841763) = 12754584 * k + 10262645 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10262645) = 19131876 * k + 15393968 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15393968) = 9565938 * k + 7696984 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7696984) = 4782969 * k + 3848492 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26365 + 32768 * k)) - 1 = 679477248 * k + 546723521 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 546723521) = 1019215872 * k + 820085282 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 820085282) = 509607936 * k + 410042641 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 410042641) = 764411904 * k + 615063962 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 615063962) = 382205952 * k + 307531981 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 307531981) = 573308928 * k + 461297972 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 461297972) = 286654464 * k + 230648986 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 230648986) = 143327232 * k + 115324493 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115324493) = 214990848 * k + 172986740 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 172986740) = 107495424 * k + 86493370 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 86493370) = 53747712 * k + 43246685 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43246685) = 80621568 * k + 64870028 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 64870028) = 40310784 * k + 32435014 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32435014) = 20155392 * k + 16217507 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16217507) = 30233088 * k + 24326261 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24326261) = 45349632 * k + 36489392 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36489392) = 22674816 * k + 18244696 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18244696) = 11337408 * k + 9122348 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9122348) = 5668704 * k + 4561174 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4561174) = 2834352 * k + 2280587 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2280587) = 4251528 * k + 3420881 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3420881) = 6377292 * k + 5131322 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5131322) = 3188646 * k + 2565661 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2565661) = 4782969 * k + 3848492 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26393 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26393 + 32768 * k)) = 1594323 * k + 1284194 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26393 + 32768 * k)) - 1) = 1594323 * k + 1284194 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26393 + 32768 * k) = 75497472 * k + 60811570 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60811570) = 37748736 * k + 30405785 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30405785) = 56623104 * k + 45608678 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45608678) = 28311552 * k + 22804339 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22804339) = 42467328 * k + 34206509 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34206509) = 63700992 * k + 51309764 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51309764) = 31850496 * k + 25654882 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25654882) = 15925248 * k + 12827441 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12827441) = 23887872 * k + 19241162 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19241162) = 11943936 * k + 9620581 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9620581) = 17915904 * k + 14430872 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14430872) = 8957952 * k + 7215436 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 7215436) = 4478976 * k + 3607718 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3607718) = 2239488 * k + 1803859 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1803859) = 3359232 * k + 2705789 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2705789) = 5038848 * k + 4058684 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 4058684) = 2519424 * k + 2029342 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 2029342) = 1259712 * k + 1014671 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 1014671) = 1889568 * k + 1522007 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1522007) = 2834352 * k + 2283011 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2283011) = 4251528 * k + 3424517 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3424517) = 6377292 * k + 5136776 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5136776) = 3188646 * k + 2568388 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2568388) = 1594323 * k + 1284194 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26393 + 32768 * k)) - 1 = 679477248 * k + 547304129 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 547304129) = 1019215872 * k + 820956194 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 820956194) = 509607936 * k + 410478097 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 410478097) = 764411904 * k + 615717146 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 615717146) = 382205952 * k + 307858573 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 307858573) = 573308928 * k + 461787860 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 461787860) = 286654464 * k + 230893930 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 230893930) = 143327232 * k + 115446965 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115446965) = 214990848 * k + 173170448 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 173170448) = 107495424 * k + 86585224 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 86585224) = 53747712 * k + 43292612 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43292612) = 26873856 * k + 21646306 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21646306) = 13436928 * k + 10823153 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 10823153) = 20155392 * k + 16234730 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16234730) = 10077696 * k + 8117365 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8117365) = 15116544 * k + 12176048 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12176048) = 7558272 * k + 6088024 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6088024) = 3779136 * k + 3044012 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 3044012) = 1889568 * k + 1522006 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1522006) = 944784 * k + 761003 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 761003) = 1417176 * k + 1141505 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1141505) = 2125764 * k + 1712258 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1712258) = 1062882 * k + 856129 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 856129) = 1594323 * k + 1284194 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26402 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26402 + 32768 * k)) = 4782969 * k + 3853892 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26402 + 32768 * k)) - 1) = 4782969 * k + 3853892 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26402 + 32768 * k) = 75497472 * k + 60832306 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60832306) = 37748736 * k + 30416153 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30416153) = 56623104 * k + 45624230 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45624230) = 28311552 * k + 22812115 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22812115) = 42467328 * k + 34218173 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34218173) = 63700992 * k + 51327260 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51327260) = 31850496 * k + 25663630 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25663630) = 15925248 * k + 12831815 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12831815) = 23887872 * k + 19247723 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19247723) = 35831808 * k + 28871585 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28871585) = 53747712 * k + 43307378 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43307378) = 26873856 * k + 21653689 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21653689) = 40310784 * k + 32480534 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32480534) = 20155392 * k + 16240267 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16240267) = 30233088 * k + 24360401 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24360401) = 45349632 * k + 36540602 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36540602) = 22674816 * k + 18270301 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18270301) = 34012224 * k + 27405452 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27405452) = 17006112 * k + 13702726 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13702726) = 8503056 * k + 6851363 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6851363) = 12754584 * k + 10277045 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10277045) = 19131876 * k + 15415568 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15415568) = 9565938 * k + 7707784 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7707784) = 4782969 * k + 3853892 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26402 + 32768 * k)) - 1 = 679477248 * k + 547490753 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 547490753) = 1019215872 * k + 821236130 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 821236130) = 509607936 * k + 410618065 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 410618065) = 764411904 * k + 615927098 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 615927098) = 382205952 * k + 307963549 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 307963549) = 573308928 * k + 461945324 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 461945324) = 286654464 * k + 230972662 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 230972662) = 143327232 * k + 115486331 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115486331) = 214990848 * k + 173229497 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 173229497) = 322486272 * k + 259844246 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 259844246) = 161243136 * k + 129922123 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 129922123) = 241864704 * k + 194883185 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 194883185) = 362797056 * k + 292324778 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 292324778) = 181398528 * k + 146162389 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 146162389) = 272097792 * k + 219243584 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 219243584) = 136048896 * k + 109621792 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 109621792) = 68024448 * k + 54810896 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 54810896) = 34012224 * k + 27405448 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27405448) = 17006112 * k + 13702724 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13702724) = 8503056 * k + 6851362 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6851362) = 4251528 * k + 3425681 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3425681) = 6377292 * k + 5138522 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5138522) = 3188646 * k + 2569261 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2569261) = 4782969 * k + 3853892 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26434 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26434 + 32768 * k)) = 4782969 * k + 3858563 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26434 + 32768 * k)) - 1) = 4782969 * k + 3858563 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26434 + 32768 * k) = 75497472 * k + 60906034 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 60906034) = 37748736 * k + 30453017 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30453017) = 56623104 * k + 45679526 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45679526) = 28311552 * k + 22839763 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22839763) = 42467328 * k + 34259645 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34259645) = 63700992 * k + 51389468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51389468) = 31850496 * k + 25694734 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25694734) = 15925248 * k + 12847367 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12847367) = 23887872 * k + 19271051 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19271051) = 35831808 * k + 28906577 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 28906577) = 53747712 * k + 43359866 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43359866) = 26873856 * k + 21679933 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21679933) = 40310784 * k + 32519900 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32519900) = 20155392 * k + 16259950 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 16259950) = 10077696 * k + 8129975 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 8129975) = 15116544 * k + 12194963 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12194963) = 22674816 * k + 18292445 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18292445) = 34012224 * k + 27438668 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27438668) = 17006112 * k + 13719334 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13719334) = 8503056 * k + 6859667 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6859667) = 12754584 * k + 10289501 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 10289501) = 19131876 * k + 15434252 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 15434252) = 9565938 * k + 7717126 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7717126) = 4782969 * k + 3858563 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26434 + 32768 * k)) - 1 = 679477248 * k + 548154305 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 548154305) = 1019215872 * k + 822231458 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 822231458) = 509607936 * k + 411115729 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 411115729) = 764411904 * k + 616673594 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 616673594) = 382205952 * k + 308336797 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 308336797) = 573308928 * k + 462505196 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 462505196) = 286654464 * k + 231252598 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 231252598) = 143327232 * k + 115626299 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115626299) = 214990848 * k + 173439449 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 173439449) = 322486272 * k + 260159174 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 260159174) = 161243136 * k + 130079587 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 130079587) = 241864704 * k + 195119381 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 195119381) = 362797056 * k + 292679072 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 292679072) = 181398528 * k + 146339536 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 146339536) = 90699264 * k + 73169768 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 73169768) = 45349632 * k + 36584884 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36584884) = 22674816 * k + 18292442 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18292442) = 11337408 * k + 9146221 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9146221) = 17006112 * k + 13719332 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13719332) = 8503056 * k + 6859666 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6859666) = 4251528 * k + 3429833 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3429833) = 6377292 * k + 5144750 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5144750) = 3188646 * k + 2572375 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2572375) = 4782969 * k + 3858563 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_26509 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (26509 + 32768 * k)) = 1594323 * k + 1289837 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (26509 + 32768 * k)) - 1) = 1594323 * k + 1289837 := by
  constructor
  · have arg_eq : 2098 + 2304 * (26509 + 32768 * k) = 75497472 * k + 61078834 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 61078834) = 37748736 * k + 30539417 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 30539417) = 56623104 * k + 45809126 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 45809126) = 28311552 * k + 22904563 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 22904563) = 42467328 * k + 34356845 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 34356845) = 63700992 * k + 51535268 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 51535268) = 31850496 * k + 25767634 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 25767634) = 15925248 * k + 12883817 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 12883817) = 23887872 * k + 19325726 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 19325726) = 11943936 * k + 9662863 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 9662863) = 17915904 * k + 14494295 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 14494295) = 26873856 * k + 21741443 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 21741443) = 40310784 * k + 32612165 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32612165) = 60466176 * k + 48918248 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 48918248) = 30233088 * k + 24459124 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24459124) = 15116544 * k + 12229562 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 12229562) = 7558272 * k + 6114781 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 6114781) = 11337408 * k + 9172172 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 9172172) = 5668704 * k + 4586086 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4586086) = 2834352 * k + 2293043 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2293043) = 4251528 * k + 3439565 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3439565) = 6377292 * k + 5159348 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 5159348) = 3188646 * k + 2579674 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2579674) = 1594323 * k + 1289837 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (26509 + 32768 * k)) - 1 = 679477248 * k + 549709505 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 549709505) = 1019215872 * k + 824564258 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 824564258) = 509607936 * k + 412282129 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 412282129) = 764411904 * k + 618423194 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 618423194) = 382205952 * k + 309211597 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 309211597) = 573308928 * k + 463817396 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 463817396) = 286654464 * k + 231908698 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 231908698) = 143327232 * k + 115954349 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 115954349) = 214990848 * k + 173931524 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 173931524) = 107495424 * k + 86965762 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 86965762) = 53747712 * k + 43482881 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 43482881) = 80621568 * k + 65224322 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 65224322) = 40310784 * k + 32612161 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 32612161) = 60466176 * k + 48918242 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 48918242) = 30233088 * k + 24459121 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 24459121) = 45349632 * k + 36688682 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 36688682) = 22674816 * k + 18344341 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 18344341) = 34012224 * k + 27516512 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 27516512) = 17006112 * k + 13758256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 13758256) = 8503056 * k + 6879128 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6879128) = 4251528 * k + 3439564 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3439564) = 2125764 * k + 1719782 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1719782) = 1062882 * k + 859891 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 859891) = 1594323 * k + 1289837 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard18
