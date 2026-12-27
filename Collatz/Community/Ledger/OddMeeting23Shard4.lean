import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard4 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard4

open CollatzConjecture.QBDirectMeeting

theorem meet21_4913 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (4913 + 8192 * k)) = 531441 * k + 318782 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (4913 + 8192 * k)) - 1) = 531441 * k + 318782 := by
  constructor
  · have arg_eq : 2098 + 2304 * (4913 + 8192 * k) = 18874368 * k + 11321650 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 11321650) = 9437184 * k + 5660825 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 5660825) = 14155776 * k + 8491238 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 8491238) = 7077888 * k + 4245619 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4245619) = 10616832 * k + 6368429 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6368429) = 15925248 * k + 9552644 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 9552644) = 7962624 * k + 4776322 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 4776322) = 3981312 * k + 2388161 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2388161) = 5971968 * k + 3582242 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3582242) = 2985984 * k + 1791121 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1791121) = 4478976 * k + 2686682 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2686682) = 2239488 * k + 1343341 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1343341) = 3359232 * k + 2015012 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2015012) = 1679616 * k + 1007506 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1007506) = 839808 * k + 503753 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 503753) = 1259712 * k + 755630 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 755630) = 629856 * k + 377815 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 377815) = 944784 * k + 566723 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 566723) = 1417176 * k + 850085 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 850085) = 2125764 * k + 1275128 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1275128) = 1062882 * k + 637564 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 637564) = 531441 * k + 318782 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (4913 + 8192 * k)) - 1 = 169869312 * k + 101894849 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 101894849) = 254803968 * k + 152842274 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 152842274) = 127401984 * k + 76421137 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 76421137) = 191102976 * k + 114631706 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 114631706) = 95551488 * k + 57315853 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 57315853) = 143327232 * k + 85973780 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 85973780) = 71663616 * k + 42986890 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 42986890) = 35831808 * k + 21493445 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 21493445) = 53747712 * k + 32240168 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 32240168) = 26873856 * k + 16120084 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 16120084) = 13436928 * k + 8060042 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8060042) = 6718464 * k + 4030021 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4030021) = 10077696 * k + 6045032 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6045032) = 5038848 * k + 3022516 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3022516) = 2519424 * k + 1511258 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1511258) = 1259712 * k + 755629 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 755629) = 1889568 * k + 1133444 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1133444) = 944784 * k + 566722 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 566722) = 472392 * k + 283361 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 283361) = 708588 * k + 425042 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 425042) = 354294 * k + 212521 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 212521) = 531441 * k + 318782 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5398 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5398 + 8192 * k)) = 1594323 * k + 1050734 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5398 + 8192 * k)) - 1) = 1594323 * k + 1050734 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5398 + 8192 * k) = 18874368 * k + 12439090 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12439090) = 9437184 * k + 6219545 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6219545) = 14155776 * k + 9329318 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9329318) = 7077888 * k + 4664659 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4664659) = 10616832 * k + 6996989 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 6996989) = 15925248 * k + 10495484 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10495484) = 7962624 * k + 5247742 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5247742) = 3981312 * k + 2623871 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2623871) = 5971968 * k + 3935807 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3935807) = 8957952 * k + 5903711 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5903711) = 13436928 * k + 8855567 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8855567) = 20155392 * k + 13283351 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13283351) = 30233088 * k + 19925027 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 19925027) = 45349632 * k + 29887541 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (45349632 * k + 29887541) = 68024448 * k + 44831312 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (68024448 * k + 44831312) = 34012224 * k + 22415656 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (34012224 * k + 22415656) = 17006112 * k + 11207828 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (17006112 * k + 11207828) = 8503056 * k + 5603914 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5603914) = 4251528 * k + 2801957 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2801957) = 6377292 * k + 4202936 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4202936) = 3188646 * k + 2101468 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2101468) = 1594323 * k + 1050734 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5398 + 8192 * k)) - 1 = 169869312 * k + 111951809 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 111951809) = 254803968 * k + 167927714 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 167927714) = 127401984 * k + 83963857 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 83963857) = 191102976 * k + 125945786 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 125945786) = 95551488 * k + 62972893 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 62972893) = 143327232 * k + 94459340 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 94459340) = 71663616 * k + 47229670 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 47229670) = 35831808 * k + 23614835 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 23614835) = 53747712 * k + 35422253 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 35422253) = 80621568 * k + 53133380 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 53133380) = 40310784 * k + 26566690 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 26566690) = 20155392 * k + 13283345 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13283345) = 30233088 * k + 19925018 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 19925018) = 15116544 * k + 9962509 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 9962509) = 22674816 * k + 14943764 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 14943764) = 11337408 * k + 7471882 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7471882) = 5668704 * k + 3735941 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3735941) = 8503056 * k + 5603912 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (8503056 * k + 5603912) = 4251528 * k + 2801956 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2801956) = 2125764 * k + 1400978 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1400978) = 1062882 * k + 700489 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 700489) = 1594323 * k + 1050734 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5454 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5454 + 8192 * k)) = 1594323 * k + 1061633 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5454 + 8192 * k)) - 1) = 1594323 * k + 1061633 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5454 + 8192 * k) = 18874368 * k + 12568114 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12568114) = 9437184 * k + 6284057 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6284057) = 14155776 * k + 9426086 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9426086) = 7077888 * k + 4713043 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4713043) = 10616832 * k + 7069565 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7069565) = 15925248 * k + 10604348 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10604348) = 7962624 * k + 5302174 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5302174) = 3981312 * k + 2651087 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2651087) = 5971968 * k + 3976631 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3976631) = 8957952 * k + 5964947 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 5964947) = 13436928 * k + 8947421 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8947421) = 20155392 * k + 13421132 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13421132) = 10077696 * k + 6710566 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6710566) = 5038848 * k + 3355283 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3355283) = 7558272 * k + 5032925 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5032925) = 11337408 * k + 7549388 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7549388) = 5668704 * k + 3774694 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3774694) = 2834352 * k + 1887347 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1887347) = 4251528 * k + 2831021 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2831021) = 6377292 * k + 4246532 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4246532) = 3188646 * k + 2123266 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2123266) = 1594323 * k + 1061633 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5454 + 8192 * k)) - 1 = 169869312 * k + 113113025 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 113113025) = 254803968 * k + 169669538 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 169669538) = 127401984 * k + 84834769 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 84834769) = 191102976 * k + 127252154 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 127252154) = 95551488 * k + 63626077 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 63626077) = 143327232 * k + 95439116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 95439116) = 71663616 * k + 47719558 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 47719558) = 35831808 * k + 23859779 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 23859779) = 53747712 * k + 35789669 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 35789669) = 80621568 * k + 53684504 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 53684504) = 40310784 * k + 26842252 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 26842252) = 20155392 * k + 13421126 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13421126) = 10077696 * k + 6710563 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6710563) = 15116544 * k + 10065845 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10065845) = 22674816 * k + 15098768 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (22674816 * k + 15098768) = 11337408 * k + 7549384 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7549384) = 5668704 * k + 3774692 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3774692) = 2834352 * k + 1887346 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1887346) = 1417176 * k + 943673 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 943673) = 2125764 * k + 1415510 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1415510) = 1062882 * k + 707755 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 707755) = 1594323 * k + 1061633 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5461 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5461 + 8192 * k)) = 531441 * k + 354332 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5461 + 8192 * k)) - 1) = 531441 * k + 354332 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5461 + 8192 * k) = 18874368 * k + 12584242 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12584242) = 9437184 * k + 6292121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6292121) = 14155776 * k + 9438182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9438182) = 7077888 * k + 4719091 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4719091) = 10616832 * k + 7078637 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7078637) = 15925248 * k + 10617956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10617956) = 7962624 * k + 5308978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5308978) = 3981312 * k + 2654489 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2654489) = 5971968 * k + 3981734 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 3981734) = 2985984 * k + 1990867 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 1990867) = 4478976 * k + 2986301 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 2986301) = 6718464 * k + 4479452 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4479452) = 3359232 * k + 2239726 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2239726) = 1679616 * k + 1119863 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1119863) = 2519424 * k + 1679795 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1679795) = 3779136 * k + 2519693 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2519693) = 5668704 * k + 3779540 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3779540) = 2834352 * k + 1889770 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1889770) = 1417176 * k + 944885 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 944885) = 2125764 * k + 1417328 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1417328) = 1062882 * k + 708664 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 708664) = 531441 * k + 354332 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5461 + 8192 * k)) - 1 = 169869312 * k + 113258177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 113258177) = 254803968 * k + 169887266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 169887266) = 127401984 * k + 84943633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 84943633) = 191102976 * k + 127415450 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 127415450) = 95551488 * k + 63707725 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 63707725) = 143327232 * k + 95561588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 95561588) = 71663616 * k + 47780794 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 47780794) = 35831808 * k + 23890397 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 23890397) = 53747712 * k + 35835596 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 35835596) = 26873856 * k + 17917798 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 17917798) = 13436928 * k + 8958899 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 8958899) = 20155392 * k + 13438349 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13438349) = 30233088 * k + 20157524 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 20157524) = 15116544 * k + 10078762 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10078762) = 7558272 * k + 5039381 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5039381) = 11337408 * k + 7559072 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 7559072) = 5668704 * k + 3779536 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 3779536) = 2834352 * k + 1889768 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1889768) = 1417176 * k + 944884 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 944884) = 708588 * k + 472442 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 472442) = 354294 * k + 236221 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 236221) = 531441 * k + 354332 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5533 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5533 + 8192 * k)) = 531441 * k + 359003 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5533 + 8192 * k)) - 1) = 531441 * k + 359003 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5533 + 8192 * k) = 18874368 * k + 12750130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12750130) = 9437184 * k + 6375065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6375065) = 14155776 * k + 9562598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9562598) = 7077888 * k + 4781299 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4781299) = 10616832 * k + 7171949 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7171949) = 15925248 * k + 10757924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10757924) = 7962624 * k + 5378962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5378962) = 3981312 * k + 2689481 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2689481) = 5971968 * k + 4034222 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4034222) = 2985984 * k + 2017111 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2017111) = 4478976 * k + 3025667 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3025667) = 6718464 * k + 4538501 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4538501) = 10077696 * k + 6807752 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6807752) = 5038848 * k + 3403876 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3403876) = 2519424 * k + 1701938 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1701938) = 1259712 * k + 850969 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 850969) = 1889568 * k + 1276454 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1276454) = 944784 * k + 638227 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 638227) = 1417176 * k + 957341 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 957341) = 2125764 * k + 1436012 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1436012) = 1062882 * k + 718006 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 718006) = 531441 * k + 359003 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5533 + 8192 * k)) - 1 = 169869312 * k + 114751169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 114751169) = 254803968 * k + 172126754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 172126754) = 127401984 * k + 86063377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 86063377) = 191102976 * k + 129095066 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 129095066) = 95551488 * k + 64547533 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 64547533) = 143327232 * k + 96821300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 96821300) = 71663616 * k + 48410650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 48410650) = 35831808 * k + 24205325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 24205325) = 53747712 * k + 36307988 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 36307988) = 26873856 * k + 18153994 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 18153994) = 13436928 * k + 9076997 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9076997) = 20155392 * k + 13615496 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13615496) = 10077696 * k + 6807748 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6807748) = 5038848 * k + 3403874 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3403874) = 2519424 * k + 1701937 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1701937) = 3779136 * k + 2552906 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2552906) = 1889568 * k + 1276453 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1276453) = 2834352 * k + 1914680 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1914680) = 1417176 * k + 957340 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 957340) = 708588 * k + 478670 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 478670) = 354294 * k + 239335 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 239335) = 531441 * k + 359003 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5545 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5545 + 8192 * k)) = 1594323 * k + 1079345 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5545 + 8192 * k)) - 1) = 1594323 * k + 1079345 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5545 + 8192 * k) = 18874368 * k + 12777778 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12777778) = 9437184 * k + 6388889 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6388889) = 14155776 * k + 9583334 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9583334) = 7077888 * k + 4791667 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4791667) = 10616832 * k + 7187501 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7187501) = 15925248 * k + 10781252 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10781252) = 7962624 * k + 5390626 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5390626) = 3981312 * k + 2695313 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2695313) = 5971968 * k + 4042970 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4042970) = 2985984 * k + 2021485 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2021485) = 4478976 * k + 3032228 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3032228) = 2239488 * k + 1516114 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1516114) = 1119744 * k + 758057 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 758057) = 1679616 * k + 1137086 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1137086) = 839808 * k + 568543 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 568543) = 1259712 * k + 852815 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 852815) = 1889568 * k + 1279223 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1279223) = 2834352 * k + 1918835 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1918835) = 4251528 * k + 2878253 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2878253) = 6377292 * k + 4317380 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4317380) = 3188646 * k + 2158690 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2158690) = 1594323 * k + 1079345 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5545 + 8192 * k)) - 1 = 169869312 * k + 115000001 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 115000001) = 254803968 * k + 172500002 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 172500002) = 127401984 * k + 86250001 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 86250001) = 191102976 * k + 129375002 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 129375002) = 95551488 * k + 64687501 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 64687501) = 143327232 * k + 97031252 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 97031252) = 71663616 * k + 48515626 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 48515626) = 35831808 * k + 24257813 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 24257813) = 53747712 * k + 36386720 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 36386720) = 26873856 * k + 18193360 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 18193360) = 13436928 * k + 9096680 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9096680) = 6718464 * k + 4548340 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4548340) = 3359232 * k + 2274170 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2274170) = 1679616 * k + 1137085 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1137085) = 2519424 * k + 1705628 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1705628) = 1259712 * k + 852814 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 852814) = 629856 * k + 426407 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 426407) = 944784 * k + 639611 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 639611) = 1417176 * k + 959417 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 959417) = 2125764 * k + 1439126 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1439126) = 1062882 * k + 719563 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 719563) = 1594323 * k + 1079345 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5550 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5550 + 8192 * k)) = 1594323 * k + 1080317 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5550 + 8192 * k)) - 1) = 1594323 * k + 1080317 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5550 + 8192 * k) = 18874368 * k + 12789298 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 12789298) = 9437184 * k + 6394649 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6394649) = 14155776 * k + 9591974 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9591974) = 7077888 * k + 4795987 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4795987) = 10616832 * k + 7193981 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7193981) = 15925248 * k + 10790972 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10790972) = 7962624 * k + 5395486 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5395486) = 3981312 * k + 2697743 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2697743) = 5971968 * k + 4046615 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4046615) = 8957952 * k + 6069923 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (8957952 * k + 6069923) = 13436928 * k + 9104885 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9104885) = 20155392 * k + 13657328 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13657328) = 10077696 * k + 6828664 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6828664) = 5038848 * k + 3414332 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 3414332) = 2519424 * k + 1707166 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1707166) = 1259712 * k + 853583 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 853583) = 1889568 * k + 1280375 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1280375) = 2834352 * k + 1920563 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 1920563) = 4251528 * k + 2880845 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 2880845) = 6377292 * k + 4321268 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4321268) = 3188646 * k + 2160634 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2160634) = 1594323 * k + 1080317 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5550 + 8192 * k)) - 1 = 169869312 * k + 115103681 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 115103681) = 254803968 * k + 172655522 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 172655522) = 127401984 * k + 86327761 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 86327761) = 191102976 * k + 129491642 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 129491642) = 95551488 * k + 64745821 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 64745821) = 143327232 * k + 97118732 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 97118732) = 71663616 * k + 48559366 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 48559366) = 35831808 * k + 24279683 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 24279683) = 53747712 * k + 36419525 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 36419525) = 80621568 * k + 54629288 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (80621568 * k + 54629288) = 40310784 * k + 27314644 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 27314644) = 20155392 * k + 13657322 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13657322) = 10077696 * k + 6828661 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 6828661) = 15116544 * k + 10242992 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10242992) = 7558272 * k + 5121496 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5121496) = 3779136 * k + 2560748 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2560748) = 1889568 * k + 1280374 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1280374) = 944784 * k + 640187 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 640187) = 1417176 * k + 960281 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 960281) = 2125764 * k + 1440422 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1440422) = 1062882 * k + 720211 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 720211) = 1594323 * k + 1080317 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_5653 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (5653 + 8192 * k)) = 531441 * k + 366788 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (5653 + 8192 * k)) - 1) = 531441 * k + 366788 := by
  constructor
  · have arg_eq : 2098 + 2304 * (5653 + 8192 * k) = 18874368 * k + 13026610 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 13026610) = 9437184 * k + 6513305 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 6513305) = 14155776 * k + 9769958 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 9769958) = 7077888 * k + 4884979 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 4884979) = 10616832 * k + 7327469 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7327469) = 15925248 * k + 10991204 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 10991204) = 7962624 * k + 5495602 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5495602) = 3981312 * k + 2747801 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2747801) = 5971968 * k + 4121702 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4121702) = 2985984 * k + 2060851 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2060851) = 4478976 * k + 3091277 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3091277) = 6718464 * k + 4636916 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4636916) = 3359232 * k + 2318458 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 2318458) = 1679616 * k + 1159229 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1679616 * k + 1159229) = 2519424 * k + 1738844 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 1738844) = 1259712 * k + 869422 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 869422) = 629856 * k + 434711 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 434711) = 944784 * k + 652067 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 652067) = 1417176 * k + 978101 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 978101) = 2125764 * k + 1467152 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1467152) = 1062882 * k + 733576 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 733576) = 531441 * k + 366788 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (5653 + 8192 * k)) - 1 = 169869312 * k + 117239489 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 117239489) = 254803968 * k + 175859234 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 175859234) = 127401984 * k + 87929617 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 87929617) = 191102976 * k + 131894426 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 131894426) = 95551488 * k + 65947213 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 65947213) = 143327232 * k + 98920820 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 98920820) = 71663616 * k + 49460410 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 49460410) = 35831808 * k + 24730205 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 24730205) = 53747712 * k + 37095308 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 37095308) = 26873856 * k + 18547654 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 18547654) = 13436928 * k + 9273827 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9273827) = 20155392 * k + 13910741 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 13910741) = 30233088 * k + 20866112 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (30233088 * k + 20866112) = 15116544 * k + 10433056 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 10433056) = 7558272 * k + 5216528 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5216528) = 3779136 * k + 2608264 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2608264) = 1889568 * k + 1304132 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1304132) = 944784 * k + 652066 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 652066) = 472392 * k + 326033 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 326033) = 708588 * k + 489050 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 489050) = 354294 * k + 244525 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 244525) = 531441 * k + 366788 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_6093 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (6093 + 8192 * k)) = 1594323 * k + 1185995 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (6093 + 8192 * k)) - 1) = 1594323 * k + 1185995 := by
  constructor
  · have arg_eq : 2098 + 2304 * (6093 + 8192 * k) = 18874368 * k + 14040370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 14040370) = 9437184 * k + 7020185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 7020185) = 14155776 * k + 10530278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 10530278) = 7077888 * k + 5265139 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 5265139) = 10616832 * k + 7897709 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 7897709) = 15925248 * k + 11846564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 11846564) = 7962624 * k + 5923282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 5923282) = 3981312 * k + 2961641 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 2961641) = 5971968 * k + 4442462 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 4442462) = 2985984 * k + 2221231 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2221231) = 4478976 * k + 3331847 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 3331847) = 6718464 * k + 4997771 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 4997771) = 10077696 * k + 7496657 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7496657) = 15116544 * k + 11244986 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11244986) = 7558272 * k + 5622493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5622493) = 11337408 * k + 8433740 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 8433740) = 5668704 * k + 4216870 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4216870) = 2834352 * k + 2108435 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2108435) = 4251528 * k + 3162653 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 3162653) = 6377292 * k + 4743980 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 4743980) = 3188646 * k + 2371990 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 2371990) = 1594323 * k + 1185995 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (6093 + 8192 * k)) - 1 = 169869312 * k + 126363329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 126363329) = 254803968 * k + 189544994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 189544994) = 127401984 * k + 94772497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 94772497) = 191102976 * k + 142158746 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 142158746) = 95551488 * k + 71079373 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 71079373) = 143327232 * k + 106619060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 106619060) = 71663616 * k + 53309530 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 53309530) = 35831808 * k + 26654765 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 26654765) = 53747712 * k + 39982148 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 39982148) = 26873856 * k + 19991074 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 19991074) = 13436928 * k + 9995537 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 9995537) = 20155392 * k + 14993306 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 14993306) = 10077696 * k + 7496653 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 7496653) = 15116544 * k + 11244980 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 11244980) = 7558272 * k + 5622490 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 5622490) = 3779136 * k + 2811245 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 2811245) = 5668704 * k + 4216868 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 4216868) = 2834352 * k + 2108434 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2108434) = 1417176 * k + 1054217 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1054217) = 2125764 * k + 1581326 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 1581326) = 1062882 * k + 790663 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 790663) = 1594323 * k + 1185995 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7283 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (7283 + 8192 * k)) = 177147 * k + 157511 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (7283 + 8192 * k)) - 1) = 177147 * k + 157511 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7283 + 8192 * k) = 18874368 * k + 16782130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 16782130) = 9437184 * k + 8391065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8391065) = 14155776 * k + 12586598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 12586598) = 7077888 * k + 6293299 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6293299) = 10616832 * k + 9439949 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 9439949) = 15925248 * k + 14159924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 14159924) = 7962624 * k + 7079962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 7079962) = 3981312 * k + 3539981 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 3539981) = 5971968 * k + 5309972 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5309972) = 2985984 * k + 2654986 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2654986) = 1492992 * k + 1327493 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1492992 * k + 1327493) = 2239488 * k + 1991240 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 1991240) = 1119744 * k + 995620 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 995620) = 559872 * k + 497810 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (559872 * k + 497810) = 279936 * k + 248905 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (279936 * k + 248905) = 419904 * k + 373358 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (419904 * k + 373358) = 209952 * k + 186679 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (209952 * k + 186679) = 314928 * k + 280019 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 280019) = 472392 * k + 420029 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 420029) = 708588 * k + 630044 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 630044) = 354294 * k + 315022 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 315022) = 177147 * k + 157511 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (7283 + 8192 * k)) - 1 = 169869312 * k + 151039169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 151039169) = 254803968 * k + 226558754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 226558754) = 127401984 * k + 113279377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 113279377) = 191102976 * k + 169919066 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 169919066) = 95551488 * k + 84959533 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 84959533) = 143327232 * k + 127439300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 127439300) = 71663616 * k + 63719650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 63719650) = 35831808 * k + 31859825 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 31859825) = 53747712 * k + 47789738 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 47789738) = 26873856 * k + 23894869 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 23894869) = 40310784 * k + 35842304 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (40310784 * k + 35842304) = 20155392 * k + 17921152 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 17921152) = 10077696 * k + 8960576 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 8960576) = 5038848 * k + 4480288 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4480288) = 2519424 * k + 2240144 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2240144) = 1259712 * k + 1120072 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1120072) = 629856 * k + 560036 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 560036) = 314928 * k + 280018 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 280018) = 157464 * k + 140009 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (157464 * k + 140009) = 236196 * k + 210014 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 210014) = 118098 * k + 105007 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 105007) = 177147 * k + 157511 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7741 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (7741 + 8192 * k)) = 1594323 * k + 1506728 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (7741 + 8192 * k)) - 1) = 1594323 * k + 1506728 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7741 + 8192 * k) = 18874368 * k + 17837362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 17837362) = 9437184 * k + 8918681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 8918681) = 14155776 * k + 13378022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13378022) = 7077888 * k + 6689011 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6689011) = 10616832 * k + 10033517 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10033517) = 15925248 * k + 15050276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15050276) = 7962624 * k + 7525138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 7525138) = 3981312 * k + 3762569 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 3762569) = 5971968 * k + 5643854 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5643854) = 2985984 * k + 2821927 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2821927) = 4478976 * k + 4232891 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 4232891) = 6718464 * k + 6349337 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6349337) = 10077696 * k + 9524006 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9524006) = 5038848 * k + 4762003 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4762003) = 7558272 * k + 7143005 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7143005) = 11337408 * k + 10714508 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (11337408 * k + 10714508) = 5668704 * k + 5357254 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5357254) = 2834352 * k + 2678627 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2678627) = 4251528 * k + 4017941 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4017941) = 6377292 * k + 6026912 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6026912) = 3188646 * k + 3013456 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3013456) = 1594323 * k + 1506728 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (7741 + 8192 * k)) - 1 = 169869312 * k + 160536257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 160536257) = 254803968 * k + 240804386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 240804386) = 127401984 * k + 120402193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 120402193) = 191102976 * k + 180603290 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 180603290) = 95551488 * k + 90301645 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 90301645) = 143327232 * k + 135452468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 135452468) = 71663616 * k + 67726234 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 67726234) = 35831808 * k + 33863117 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 33863117) = 53747712 * k + 50794676 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 50794676) = 26873856 * k + 25397338 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25397338) = 13436928 * k + 12698669 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12698669) = 20155392 * k + 19048004 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19048004) = 10077696 * k + 9524002 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9524002) = 5038848 * k + 4762001 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4762001) = 7558272 * k + 7143002 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7143002) = 3779136 * k + 3571501 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3571501) = 5668704 * k + 5357252 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (5668704 * k + 5357252) = 2834352 * k + 2678626 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2678626) = 1417176 * k + 1339313 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1339313) = 2125764 * k + 2008970 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2008970) = 1062882 * k + 1004485 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1004485) = 1594323 * k + 1506728 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7837 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (7837 + 8192 * k)) = 1594323 * k + 1525412 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (7837 + 8192 * k)) - 1) = 1594323 * k + 1525412 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7837 + 8192 * k) = 18874368 * k + 18058546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18058546) = 9437184 * k + 9029273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9029273) = 14155776 * k + 13543910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13543910) = 7077888 * k + 6771955 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6771955) = 10616832 * k + 10157933 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10157933) = 15925248 * k + 15236900 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15236900) = 7962624 * k + 7618450 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 7618450) = 3981312 * k + 3809225 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 3809225) = 5971968 * k + 5713838 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5713838) = 2985984 * k + 2856919 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2856919) = 4478976 * k + 4285379 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 4285379) = 6718464 * k + 6428069 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6428069) = 10077696 * k + 9642104 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9642104) = 5038848 * k + 4821052 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4821052) = 2519424 * k + 2410526 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2410526) = 1259712 * k + 1205263 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1205263) = 1889568 * k + 1807895 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1807895) = 2834352 * k + 2711843 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2711843) = 4251528 * k + 4067765 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (4251528 * k + 4067765) = 6377292 * k + 6101648 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (6377292 * k + 6101648) = 3188646 * k + 3050824 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (3188646 * k + 3050824) = 1594323 * k + 1525412 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (7837 + 8192 * k)) - 1 = 169869312 * k + 162526913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 162526913) = 254803968 * k + 243790370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 243790370) = 127401984 * k + 121895185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 121895185) = 191102976 * k + 182842778 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 182842778) = 95551488 * k + 91421389 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 91421389) = 143327232 * k + 137132084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 137132084) = 71663616 * k + 68566042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 68566042) = 35831808 * k + 34283021 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 34283021) = 53747712 * k + 51424532 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 51424532) = 26873856 * k + 25712266 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 25712266) = 13436928 * k + 12856133 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 12856133) = 20155392 * k + 19284200 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (20155392 * k + 19284200) = 10077696 * k + 9642100 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9642100) = 5038848 * k + 4821050 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4821050) = 2519424 * k + 2410525 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2410525) = 3779136 * k + 3615788 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3615788) = 1889568 * k + 1807894 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1807894) = 944784 * k + 903947 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 903947) = 1417176 * k + 1355921 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1355921) = 2125764 * k + 2033882 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2033882) = 1062882 * k + 1016941 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1016941) = 1594323 * k + 1525412 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7961 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (7961 + 8192 * k)) = 177147 * k + 172172 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (7961 + 8192 * k)) - 1) = 177147 * k + 172172 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7961 + 8192 * k) = 18874368 * k + 18344242 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18344242) = 9437184 * k + 9172121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9172121) = 14155776 * k + 13758182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13758182) = 7077888 * k + 6879091 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6879091) = 10616832 * k + 10318637 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10318637) = 15925248 * k + 15477956 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15477956) = 7962624 * k + 7738978 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 7738978) = 3981312 * k + 3869489 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 3869489) = 5971968 * k + 5804234 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5804234) = 2985984 * k + 2902117 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2902117) = 4478976 * k + 4353176 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 4353176) = 2239488 * k + 2176588 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 2176588) = 1119744 * k + 1088294 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1119744 * k + 1088294) = 559872 * k + 544147 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (559872 * k + 544147) = 839808 * k + 816221 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (839808 * k + 816221) = 1259712 * k + 1224332 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (1259712 * k + 1224332) = 629856 * k + 612166 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (629856 * k + 612166) = 314928 * k + 306083 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (314928 * k + 306083) = 472392 * k + 459125 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 459125) = 708588 * k + 688688 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 688688) = 354294 * k + 344344 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 344344) = 177147 * k + 172172 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (7961 + 8192 * k)) - 1 = 169869312 * k + 165098177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 165098177) = 254803968 * k + 247647266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 247647266) = 127401984 * k + 123823633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123823633) = 191102976 * k + 185735450 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 185735450) = 95551488 * k + 92867725 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92867725) = 143327232 * k + 139301588 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 139301588) = 71663616 * k + 69650794 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 69650794) = 35831808 * k + 34825397 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 34825397) = 53747712 * k + 52238096 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 52238096) = 26873856 * k + 26119048 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26119048) = 13436928 * k + 13059524 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13059524) = 6718464 * k + 6529762 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6529762) = 3359232 * k + 3264881 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3264881) = 5038848 * k + 4897322 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4897322) = 2519424 * k + 2448661 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (2519424 * k + 2448661) = 3779136 * k + 3672992 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3672992) = 1889568 * k + 1836496 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1836496) = 944784 * k + 918248 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 918248) = 472392 * k + 459124 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (472392 * k + 459124) = 236196 * k + 229562 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (236196 * k + 229562) = 118098 * k + 114781 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (118098 * k + 114781) = 177147 * k + 172172 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet21_7969 (k : ℕ) :
    shortcutStep^[21] (2098 + 2304 * (7969 + 8192 * k)) = 531441 * k + 517034 ∧
    shortcutStep^[21] (9 * (2098 + 2304 * (7969 + 8192 * k)) - 1) = 531441 * k + 517034 := by
  constructor
  · have arg_eq : 2098 + 2304 * (7969 + 8192 * k) = 18874368 * k + 18362674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (18874368 * k + 18362674) = 9437184 * k + 9181337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (9437184 * k + 9181337) = 14155776 * k + 13772006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (14155776 * k + 13772006) = 7077888 * k + 6886003 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (7077888 * k + 6886003) = 10616832 * k + 10329005 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (10616832 * k + 10329005) = 15925248 * k + 15493508 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (15925248 * k + 15493508) = 7962624 * k + 7746754 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (7962624 * k + 7746754) = 3981312 * k + 3873377 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3981312 * k + 3873377) = 5971968 * k + 5810066 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5971968 * k + 5810066) = 2985984 * k + 2905033 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2985984 * k + 2905033) = 4478976 * k + 4357550 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (4478976 * k + 4357550) = 2239488 * k + 2178775 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2239488 * k + 2178775) = 3359232 * k + 3268163 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (3359232 * k + 3268163) = 5038848 * k + 4902245 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (5038848 * k + 4902245) = 7558272 * k + 7353368 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7353368) = 3779136 * k + 3676684 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3676684) = 1889568 * k + 1838342 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1838342) = 944784 * k + 919171 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (944784 * k + 919171) = 1417176 * k + 1378757 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1378757) = 2125764 * k + 2068136 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2125764 * k + 2068136) = 1062882 * k + 1034068 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1062882 * k + 1034068) = 531441 * k + 517034 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  · have arg_eq : 9 * (2098 + 2304 * (7969 + 8192 * k)) - 1 = 169869312 * k + 165264065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (169869312 * k + 165264065) = 254803968 * k + 247896098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (254803968 * k + 247896098) = 127401984 * k + 123948049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (127401984 * k + 123948049) = 191102976 * k + 185922074 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (191102976 * k + 185922074) = 95551488 * k + 92961037 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (95551488 * k + 92961037) = 143327232 * k + 139441556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (143327232 * k + 139441556) = 71663616 * k + 69720778 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (71663616 * k + 69720778) = 35831808 * k + 34860389 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (35831808 * k + 34860389) = 53747712 * k + 52290584 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (53747712 * k + 52290584) = 26873856 * k + 26145292 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (26873856 * k + 26145292) = 13436928 * k + 13072646 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (13436928 * k + 13072646) = 6718464 * k + 6536323 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (6718464 * k + 6536323) = 10077696 * k + 9804485 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (10077696 * k + 9804485) = 15116544 * k + 14706728 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (15116544 * k + 14706728) = 7558272 * k + 7353364 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (7558272 * k + 7353364) = 3779136 * k + 3676682 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (3779136 * k + 3676682) = 1889568 * k + 1838341 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (1889568 * k + 1838341) = 2834352 * k + 2757512 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2834352 * k + 2757512) = 1417176 * k + 1378756 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1417176 * k + 1378756) = 708588 * k + 689378 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (708588 * k + 689378) = 354294 * k + 344689 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (354294 * k + 344689) = 531441 * k + 517034 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem meet22_33 (k : ℕ) :
    shortcutStep^[22] (2098 + 2304 * (33 + 16384 * k)) = 4782969 * k + 9902 ∧
    shortcutStep^[22] (9 * (2098 + 2304 * (33 + 16384 * k)) - 1) = 4782969 * k + 9902 := by
  constructor
  · have arg_eq : 2098 + 2304 * (33 + 16384 * k) = 37748736 * k + 78130 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (37748736 * k + 78130) = 18874368 * k + 39065 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (18874368 * k + 39065) = 28311552 * k + 58598 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (28311552 * k + 58598) = 14155776 * k + 29299 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (14155776 * k + 29299) = 21233664 * k + 43949 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (21233664 * k + 43949) = 31850496 * k + 65924 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (31850496 * k + 65924) = 15925248 * k + 32962 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (15925248 * k + 32962) = 7962624 * k + 16481 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (7962624 * k + 16481) = 11943936 * k + 24722 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (11943936 * k + 24722) = 5971968 * k + 12361 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (5971968 * k + 12361) = 8957952 * k + 18542 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (8957952 * k + 18542) = 4478976 * k + 9271 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (4478976 * k + 9271) = 6718464 * k + 13907 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (6718464 * k + 13907) = 10077696 * k + 20861 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (10077696 * k + 20861) = 15116544 * k + 31292 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 31292) = 7558272 * k + 15646 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 15646) = 3779136 * k + 7823 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 7823) = 5668704 * k + 11735 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (5668704 * k + 11735) = 8503056 * k + 17603 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (8503056 * k + 17603) = 12754584 * k + 26405 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (12754584 * k + 26405) = 19131876 * k + 39608 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (19131876 * k + 39608) = 9565938 * k + 19804 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (9565938 * k + 19804) = 4782969 * k + 9902 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]
  · have arg_eq : 9 * (2098 + 2304 * (33 + 16384 * k)) - 1 = 339738624 * k + 703169 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (339738624 * k + 703169) = 509607936 * k + 1054754 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (509607936 * k + 1054754) = 254803968 * k + 527377 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (254803968 * k + 527377) = 382205952 * k + 791066 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (382205952 * k + 791066) = 191102976 * k + 395533 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (191102976 * k + 395533) = 286654464 * k + 593300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (286654464 * k + 593300) = 143327232 * k + 296650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (143327232 * k + 296650) = 71663616 * k + 148325 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (71663616 * k + 148325) = 107495424 * k + 222488 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (107495424 * k + 222488) = 53747712 * k + 111244 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (53747712 * k + 111244) = 26873856 * k + 55622 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (26873856 * k + 55622) = 13436928 * k + 27811 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (13436928 * k + 27811) = 20155392 * k + 41717 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (20155392 * k + 41717) = 30233088 * k + 62576 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (30233088 * k + 62576) = 15116544 * k + 31288 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (15116544 * k + 31288) = 7558272 * k + 15644 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (7558272 * k + 15644) = 3779136 * k + 7822 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (3779136 * k + 7822) = 1889568 * k + 3911 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1889568 * k + 3911) = 2834352 * k + 5867 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (2834352 * k + 5867) = 4251528 * k + 8801 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (4251528 * k + 8801) = 6377292 * k + 13202 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (6377292 * k + 13202) = 3188646 * k + 6601 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (3188646 * k + 6601) = 4782969 * k + 9902 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21]

end CollatzConjecture.OddMeeting23Shard4
