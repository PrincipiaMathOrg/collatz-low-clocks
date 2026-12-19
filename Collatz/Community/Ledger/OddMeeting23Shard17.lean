import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard17 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddMeeting23Shard17

open CollatzConjecture.QBDirectMeeting

theorem meet23_21741 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (21741 + 32768 * k)) = 14348907 * k + 9520652 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (21741 + 32768 * k)) - 1) = 14348907 * k + 9520652 := by
  constructor
  · have arg_eq : 2098 + 2304 * (21741 + 32768 * k) = 75497472 * k + 50093362 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 50093362) = 37748736 * k + 25046681 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 25046681) = 56623104 * k + 37570022 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 37570022) = 28311552 * k + 18785011 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18785011) = 42467328 * k + 28177517 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 28177517) = 63700992 * k + 42266276 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 42266276) = 31850496 * k + 21133138 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 21133138) = 15925248 * k + 10566569 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10566569) = 23887872 * k + 15849854 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15849854) = 11943936 * k + 7924927 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7924927) = 17915904 * k + 11887391 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11887391) = 26873856 * k + 17831087 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 17831087) = 40310784 * k + 26746631 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26746631) = 60466176 * k + 40119947 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 40119947) = 90699264 * k + 60179921 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 60179921) = 136048896 * k + 90269882 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 90269882) = 68024448 * k + 45134941 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 45134941) = 102036672 * k + 67702412 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 67702412) = 51018336 * k + 33851206 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 33851206) = 25509168 * k + 16925603 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 16925603) = 38263752 * k + 25388405 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 25388405) = 57395628 * k + 38082608 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 38082608) = 28697814 * k + 19041304 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 19041304) = 14348907 * k + 9520652 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (21741 + 32768 * k)) - 1 = 679477248 * k + 450840257 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 450840257) = 1019215872 * k + 676260386 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 676260386) = 509607936 * k + 338130193 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 338130193) = 764411904 * k + 507195290 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 507195290) = 382205952 * k + 253597645 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 253597645) = 573308928 * k + 380396468 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 380396468) = 286654464 * k + 190198234 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 190198234) = 143327232 * k + 95099117 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 95099117) = 214990848 * k + 142648676 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 142648676) = 107495424 * k + 71324338 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 71324338) = 53747712 * k + 35662169 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 35662169) = 80621568 * k + 53493254 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 53493254) = 40310784 * k + 26746627 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26746627) = 60466176 * k + 40119941 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 40119941) = 90699264 * k + 60179912 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 60179912) = 45349632 * k + 30089956 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 30089956) = 22674816 * k + 15044978 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15044978) = 11337408 * k + 7522489 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7522489) = 17006112 * k + 11283734 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11283734) = 8503056 * k + 5641867 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5641867) = 12754584 * k + 8462801 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8462801) = 19131876 * k + 12694202 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 12694202) = 9565938 * k + 6347101 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6347101) = 14348907 * k + 9520652 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_21821 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (21821 + 32768 * k)) = 4782969 * k + 3185228 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (21821 + 32768 * k)) - 1) = 4782969 * k + 3185228 := by
  constructor
  · have arg_eq : 2098 + 2304 * (21821 + 32768 * k) = 75497472 * k + 50277682 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 50277682) = 37748736 * k + 25138841 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 25138841) = 56623104 * k + 37708262 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 37708262) = 28311552 * k + 18854131 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18854131) = 42467328 * k + 28281197 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 28281197) = 63700992 * k + 42421796 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 42421796) = 31850496 * k + 21210898 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 21210898) = 15925248 * k + 10605449 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10605449) = 23887872 * k + 15908174 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15908174) = 11943936 * k + 7954087 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7954087) = 17915904 * k + 11931131 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11931131) = 26873856 * k + 17896697 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 17896697) = 40310784 * k + 26845046 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26845046) = 20155392 * k + 13422523 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13422523) = 30233088 * k + 20133785 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 20133785) = 45349632 * k + 30200678 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 30200678) = 22674816 * k + 15100339 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15100339) = 34012224 * k + 22650509 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 22650509) = 51018336 * k + 33975764 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 33975764) = 25509168 * k + 16987882 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 16987882) = 12754584 * k + 8493941 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8493941) = 19131876 * k + 12740912 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 12740912) = 9565938 * k + 6370456 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6370456) = 4782969 * k + 3185228 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (21821 + 32768 * k)) - 1 = 679477248 * k + 452499137 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 452499137) = 1019215872 * k + 678748706 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 678748706) = 509607936 * k + 339374353 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 339374353) = 764411904 * k + 509061530 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 509061530) = 382205952 * k + 254530765 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 254530765) = 573308928 * k + 381796148 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 381796148) = 286654464 * k + 190898074 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 190898074) = 143327232 * k + 95449037 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 95449037) = 214990848 * k + 143173556 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 143173556) = 107495424 * k + 71586778 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 71586778) = 53747712 * k + 35793389 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 35793389) = 80621568 * k + 53690084 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 53690084) = 40310784 * k + 26845042 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26845042) = 20155392 * k + 13422521 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13422521) = 30233088 * k + 20133782 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 20133782) = 15116544 * k + 10066891 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10066891) = 22674816 * k + 15100337 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15100337) = 34012224 * k + 22650506 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 22650506) = 17006112 * k + 11325253 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11325253) = 25509168 * k + 16987880 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 16987880) = 12754584 * k + 8493940 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8493940) = 6377292 * k + 4246970 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4246970) = 3188646 * k + 2123485 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2123485) = 4782969 * k + 3185228 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_21905 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (21905 + 32768 * k)) = 531441 * k + 355277 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (21905 + 32768 * k)) - 1) = 531441 * k + 355277 := by
  constructor
  · have arg_eq : 2098 + 2304 * (21905 + 32768 * k) = 75497472 * k + 50471218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 50471218) = 37748736 * k + 25235609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 25235609) = 56623104 * k + 37853414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 37853414) = 28311552 * k + 18926707 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 18926707) = 42467328 * k + 28390061 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 28390061) = 63700992 * k + 42585092 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 42585092) = 31850496 * k + 21292546 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 21292546) = 15925248 * k + 10646273 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 10646273) = 23887872 * k + 15969410 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 15969410) = 11943936 * k + 7984705 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 7984705) = 17915904 * k + 11977058 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 11977058) = 8957952 * k + 5988529 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 5988529) = 13436928 * k + 8982794 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 8982794) = 6718464 * k + 4491397 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4491397) = 10077696 * k + 6737096 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6737096) = 5038848 * k + 3368548 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3368548) = 2519424 * k + 1684274 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1684274) = 1259712 * k + 842137 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 842137) = 1889568 * k + 1263206 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1263206) = 944784 * k + 631603 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 631603) = 1417176 * k + 947405 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 947405) = 2125764 * k + 1421108 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1421108) = 1062882 * k + 710554 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 710554) = 531441 * k + 355277 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (21905 + 32768 * k)) - 1 = 679477248 * k + 454240961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 454240961) = 1019215872 * k + 681361442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 681361442) = 509607936 * k + 340680721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 340680721) = 764411904 * k + 511021082 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 511021082) = 382205952 * k + 255510541 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 255510541) = 573308928 * k + 383265812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 383265812) = 286654464 * k + 191632906 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 191632906) = 143327232 * k + 95816453 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 95816453) = 214990848 * k + 143724680 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 143724680) = 107495424 * k + 71862340 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 71862340) = 53747712 * k + 35931170 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 35931170) = 26873856 * k + 17965585 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 17965585) = 40310784 * k + 26948378 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 26948378) = 20155392 * k + 13474189 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13474189) = 30233088 * k + 20211284 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 20211284) = 15116544 * k + 10105642 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10105642) = 7558272 * k + 5052821 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5052821) = 11337408 * k + 7579232 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7579232) = 5668704 * k + 3789616 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3789616) = 2834352 * k + 1894808 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1894808) = 1417176 * k + 947404 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 947404) = 708588 * k + 473702 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 473702) = 354294 * k + 236851 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 236851) = 531441 * k + 355277 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_22702 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (22702 + 32768 * k)) = 1594323 * k + 1104608 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (22702 + 32768 * k)) - 1) = 1594323 * k + 1104608 := by
  constructor
  · have arg_eq : 2098 + 2304 * (22702 + 32768 * k) = 75497472 * k + 52307506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 52307506) = 37748736 * k + 26153753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26153753) = 56623104 * k + 39230630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 39230630) = 28311552 * k + 19615315 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 19615315) = 42467328 * k + 29422973 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 29422973) = 63700992 * k + 44134460 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 44134460) = 31850496 * k + 22067230 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22067230) = 15925248 * k + 11033615 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11033615) = 23887872 * k + 16550423 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16550423) = 35831808 * k + 24825635 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 24825635) = 53747712 * k + 37238453 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 37238453) = 80621568 * k + 55857680 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 55857680) = 40310784 * k + 27928840 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 27928840) = 20155392 * k + 13964420 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 13964420) = 10077696 * k + 6982210 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 6982210) = 5038848 * k + 3491105 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3491105) = 7558272 * k + 5236658 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5236658) = 3779136 * k + 2618329 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2618329) = 5668704 * k + 3927494 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3927494) = 2834352 * k + 1963747 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 1963747) = 4251528 * k + 2945621 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2945621) = 6377292 * k + 4418432 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4418432) = 3188646 * k + 2209216 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2209216) = 1594323 * k + 1104608 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (22702 + 32768 * k)) - 1 = 679477248 * k + 470767553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 470767553) = 1019215872 * k + 706151330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 706151330) = 509607936 * k + 353075665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 353075665) = 764411904 * k + 529613498 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 529613498) = 382205952 * k + 264806749 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 264806749) = 573308928 * k + 397210124 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 397210124) = 286654464 * k + 198605062 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 198605062) = 143327232 * k + 99302531 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 99302531) = 214990848 * k + 148953797 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 148953797) = 322486272 * k + 223430696 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 223430696) = 161243136 * k + 111715348 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 111715348) = 80621568 * k + 55857674 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 55857674) = 40310784 * k + 27928837 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 27928837) = 60466176 * k + 41893256 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 41893256) = 30233088 * k + 20946628 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 20946628) = 15116544 * k + 10473314 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10473314) = 7558272 * k + 5236657 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5236657) = 11337408 * k + 7854986 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7854986) = 5668704 * k + 3927493 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3927493) = 8503056 * k + 5891240 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5891240) = 4251528 * k + 2945620 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2945620) = 2125764 * k + 1472810 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1472810) = 1062882 * k + 736405 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 736405) = 1594323 * k + 1104608 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_22726 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (22726 + 32768 * k)) = 14348907 * k + 9951977 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (22726 + 32768 * k)) - 1) = 14348907 * k + 9951977 := by
  constructor
  · have arg_eq : 2098 + 2304 * (22726 + 32768 * k) = 75497472 * k + 52362802 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 52362802) = 37748736 * k + 26181401 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26181401) = 56623104 * k + 39272102 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 39272102) = 28311552 * k + 19636051 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 19636051) = 42467328 * k + 29454077 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 29454077) = 63700992 * k + 44181116 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 44181116) = 31850496 * k + 22090558 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22090558) = 15925248 * k + 11045279 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11045279) = 23887872 * k + 16567919 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16567919) = 35831808 * k + 24851879 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 24851879) = 53747712 * k + 37277819 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 37277819) = 80621568 * k + 55916729 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 55916729) = 120932352 * k + 83875094 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 83875094) = 60466176 * k + 41937547 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 41937547) = 90699264 * k + 62906321 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 62906321) = 136048896 * k + 94359482 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 94359482) = 68024448 * k + 47179741 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 47179741) = 102036672 * k + 70769612 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 70769612) = 51018336 * k + 35384806 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 35384806) = 25509168 * k + 17692403 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 17692403) = 38263752 * k + 26538605 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 26538605) = 57395628 * k + 39807908 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 39807908) = 28697814 * k + 19903954 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 19903954) = 14348907 * k + 9951977 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (22726 + 32768 * k)) - 1 = 679477248 * k + 471265217 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 471265217) = 1019215872 * k + 706897826 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 706897826) = 509607936 * k + 353448913 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 353448913) = 764411904 * k + 530173370 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 530173370) = 382205952 * k + 265086685 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 265086685) = 573308928 * k + 397630028 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 397630028) = 286654464 * k + 198815014 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 198815014) = 143327232 * k + 99407507 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 99407507) = 214990848 * k + 149111261 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 149111261) = 322486272 * k + 223666892 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 223666892) = 161243136 * k + 111833446 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 111833446) = 80621568 * k + 55916723 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 55916723) = 120932352 * k + 83875085 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 83875085) = 181398528 * k + 125812628 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 125812628) = 90699264 * k + 62906314 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 62906314) = 45349632 * k + 31453157 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 31453157) = 68024448 * k + 47179736 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 47179736) = 34012224 * k + 23589868 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 23589868) = 17006112 * k + 11794934 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11794934) = 8503056 * k + 5897467 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5897467) = 12754584 * k + 8846201 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8846201) = 19131876 * k + 13269302 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 13269302) = 9565938 * k + 6634651 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6634651) = 14348907 * k + 9951977 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_22806 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (22806 + 32768 * k)) = 4782969 * k + 3329003 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (22806 + 32768 * k)) - 1) = 4782969 * k + 3329003 := by
  constructor
  · have arg_eq : 2098 + 2304 * (22806 + 32768 * k) = 75497472 * k + 52547122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 52547122) = 37748736 * k + 26273561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26273561) = 56623104 * k + 39410342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 39410342) = 28311552 * k + 19705171 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 19705171) = 42467328 * k + 29557757 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 29557757) = 63700992 * k + 44336636 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 44336636) = 31850496 * k + 22168318 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22168318) = 15925248 * k + 11084159 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11084159) = 23887872 * k + 16626239 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16626239) = 35831808 * k + 24939359 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 24939359) = 53747712 * k + 37409039 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 37409039) = 80621568 * k + 56113559 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 56113559) = 120932352 * k + 84170339 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 84170339) = 181398528 * k + 126255509 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 126255509) = 272097792 * k + 189383264 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 189383264) = 136048896 * k + 94691632 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 94691632) = 68024448 * k + 47345816 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 47345816) = 34012224 * k + 23672908 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 23672908) = 17006112 * k + 11836454 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11836454) = 8503056 * k + 5918227 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5918227) = 12754584 * k + 8877341 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8877341) = 19131876 * k + 13316012 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 13316012) = 9565938 * k + 6658006 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6658006) = 4782969 * k + 3329003 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (22806 + 32768 * k)) - 1 = 679477248 * k + 472924097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 472924097) = 1019215872 * k + 709386146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 709386146) = 509607936 * k + 354693073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 354693073) = 764411904 * k + 532039610 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 532039610) = 382205952 * k + 266019805 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 266019805) = 573308928 * k + 399029708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 399029708) = 286654464 * k + 199514854 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 199514854) = 143327232 * k + 99757427 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 99757427) = 214990848 * k + 149636141 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 149636141) = 322486272 * k + 224454212 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 224454212) = 161243136 * k + 112227106 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 112227106) = 80621568 * k + 56113553 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 56113553) = 120932352 * k + 84170330 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 84170330) = 60466176 * k + 42085165 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 42085165) = 90699264 * k + 63127748 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 63127748) = 45349632 * k + 31563874 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 31563874) = 22674816 * k + 15781937 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15781937) = 34012224 * k + 23672906 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 23672906) = 17006112 * k + 11836453 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11836453) = 25509168 * k + 17754680 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 17754680) = 12754584 * k + 8877340 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8877340) = 6377292 * k + 4438670 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4438670) = 3188646 * k + 2219335 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2219335) = 4782969 * k + 3329003 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_22989 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (22989 + 32768 * k)) = 4782969 * k + 3355715 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (22989 + 32768 * k)) - 1) = 4782969 * k + 3355715 := by
  constructor
  · have arg_eq : 2098 + 2304 * (22989 + 32768 * k) = 75497472 * k + 52968754 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 52968754) = 37748736 * k + 26484377 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26484377) = 56623104 * k + 39726566 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 39726566) = 28311552 * k + 19863283 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 19863283) = 42467328 * k + 29794925 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 29794925) = 63700992 * k + 44692388 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 44692388) = 31850496 * k + 22346194 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22346194) = 15925248 * k + 11173097 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11173097) = 23887872 * k + 16759646 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16759646) = 11943936 * k + 8379823 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8379823) = 17915904 * k + 12569735 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 12569735) = 26873856 * k + 18854603 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 18854603) = 40310784 * k + 28281905 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 28281905) = 60466176 * k + 42422858 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 42422858) = 30233088 * k + 21211429 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 21211429) = 45349632 * k + 31817144 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 31817144) = 22674816 * k + 15908572 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15908572) = 11337408 * k + 7954286 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7954286) = 5668704 * k + 3977143 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 3977143) = 8503056 * k + 5965715 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5965715) = 12754584 * k + 8948573 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 8948573) = 19131876 * k + 13422860 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 13422860) = 9565938 * k + 6711430 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6711430) = 4782969 * k + 3355715 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (22989 + 32768 * k)) - 1 = 679477248 * k + 476718785 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 476718785) = 1019215872 * k + 715078178 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 715078178) = 509607936 * k + 357539089 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 357539089) = 764411904 * k + 536308634 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 536308634) = 382205952 * k + 268154317 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 268154317) = 573308928 * k + 402231476 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 402231476) = 286654464 * k + 201115738 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 201115738) = 143327232 * k + 100557869 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 100557869) = 214990848 * k + 150836804 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 150836804) = 107495424 * k + 75418402 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 75418402) = 53747712 * k + 37709201 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 37709201) = 80621568 * k + 56563802 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 56563802) = 40310784 * k + 28281901 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 28281901) = 60466176 * k + 42422852 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 42422852) = 30233088 * k + 21211426 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 21211426) = 15116544 * k + 10605713 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10605713) = 22674816 * k + 15908570 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 15908570) = 11337408 * k + 7954285 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 7954285) = 17006112 * k + 11931428 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 11931428) = 8503056 * k + 5965714 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 5965714) = 4251528 * k + 2982857 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 2982857) = 6377292 * k + 4474286 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4474286) = 3188646 * k + 2237143 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2237143) = 4782969 * k + 3355715 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_23145 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (23145 + 32768 * k)) = 1594323 * k + 1126163 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (23145 + 32768 * k)) - 1) = 1594323 * k + 1126163 := by
  constructor
  · have arg_eq : 2098 + 2304 * (23145 + 32768 * k) = 75497472 * k + 53328178 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 53328178) = 37748736 * k + 26664089 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26664089) = 56623104 * k + 39996134 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 39996134) = 28311552 * k + 19998067 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 19998067) = 42467328 * k + 29997101 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 29997101) = 63700992 * k + 44995652 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 44995652) = 31850496 * k + 22497826 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22497826) = 15925248 * k + 11248913 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11248913) = 23887872 * k + 16873370 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16873370) = 11943936 * k + 8436685 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8436685) = 17915904 * k + 12655028 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 12655028) = 8957952 * k + 6327514 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 6327514) = 4478976 * k + 3163757 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3163757) = 6718464 * k + 4745636 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4745636) = 3359232 * k + 2372818 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2372818) = 1679616 * k + 1186409 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (1679616 * k + 1186409) = 2519424 * k + 1779614 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1779614) = 1259712 * k + 889807 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (1259712 * k + 889807) = 1889568 * k + 1334711 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1334711) = 2834352 * k + 2002067 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2002067) = 4251528 * k + 3003101 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3003101) = 6377292 * k + 4504652 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4504652) = 3188646 * k + 2252326 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2252326) = 1594323 * k + 1126163 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (23145 + 32768 * k)) - 1 = 679477248 * k + 479953601 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 479953601) = 1019215872 * k + 719930402 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 719930402) = 509607936 * k + 359965201 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 359965201) = 764411904 * k + 539947802 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 539947802) = 382205952 * k + 269973901 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 269973901) = 573308928 * k + 404960852 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 404960852) = 286654464 * k + 202480426 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 202480426) = 143327232 * k + 101240213 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 101240213) = 214990848 * k + 151860320 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 151860320) = 107495424 * k + 75930160 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 75930160) = 53747712 * k + 37965080 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 37965080) = 26873856 * k + 18982540 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 18982540) = 13436928 * k + 9491270 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 9491270) = 6718464 * k + 4745635 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4745635) = 10077696 * k + 7118453 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7118453) = 15116544 * k + 10677680 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10677680) = 7558272 * k + 5338840 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5338840) = 3779136 * k + 2669420 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2669420) = 1889568 * k + 1334710 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1334710) = 944784 * k + 667355 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 667355) = 1417176 * k + 1001033 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1001033) = 2125764 * k + 1501550 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1501550) = 1062882 * k + 750775 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 750775) = 1594323 * k + 1126163 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_23293 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (23293 + 32768 * k)) = 1594323 * k + 1133363 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (23293 + 32768 * k)) - 1) = 1594323 * k + 1133363 := by
  constructor
  · have arg_eq : 2098 + 2304 * (23293 + 32768 * k) = 75497472 * k + 53669170 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 53669170) = 37748736 * k + 26834585 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 26834585) = 56623104 * k + 40251878 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 40251878) = 28311552 * k + 20125939 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20125939) = 42467328 * k + 30188909 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 30188909) = 63700992 * k + 45283364 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 45283364) = 31850496 * k + 22641682 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22641682) = 15925248 * k + 11320841 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11320841) = 23887872 * k + 16981262 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 16981262) = 11943936 * k + 8490631 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8490631) = 17915904 * k + 12735947 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 12735947) = 26873856 * k + 19103921 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19103921) = 40310784 * k + 28655882 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 28655882) = 20155392 * k + 14327941 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14327941) = 30233088 * k + 21491912 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 21491912) = 15116544 * k + 10745956 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10745956) = 7558272 * k + 5372978 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5372978) = 3779136 * k + 2686489 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2686489) = 5668704 * k + 4029734 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4029734) = 2834352 * k + 2014867 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2014867) = 4251528 * k + 3022301 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3022301) = 6377292 * k + 4533452 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4533452) = 3188646 * k + 2266726 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2266726) = 1594323 * k + 1133363 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (23293 + 32768 * k)) - 1 = 679477248 * k + 483022529 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 483022529) = 1019215872 * k + 724533794 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 724533794) = 509607936 * k + 362266897 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 362266897) = 764411904 * k + 543400346 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 543400346) = 382205952 * k + 271700173 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 271700173) = 573308928 * k + 407550260 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 407550260) = 286654464 * k + 203775130 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 203775130) = 143327232 * k + 101887565 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 101887565) = 214990848 * k + 152831348 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 152831348) = 107495424 * k + 76415674 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 76415674) = 53747712 * k + 38207837 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 38207837) = 80621568 * k + 57311756 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 57311756) = 40310784 * k + 28655878 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 28655878) = 20155392 * k + 14327939 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14327939) = 30233088 * k + 21491909 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 21491909) = 45349632 * k + 32237864 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 32237864) = 22674816 * k + 16118932 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 16118932) = 11337408 * k + 8059466 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8059466) = 5668704 * k + 4029733 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4029733) = 8503056 * k + 6044600 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6044600) = 4251528 * k + 3022300 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3022300) = 2125764 * k + 1511150 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1511150) = 1062882 * k + 755575 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 755575) = 1594323 * k + 1133363 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_23577 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (23577 + 32768 * k)) = 531441 * k + 382394 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (23577 + 32768 * k)) - 1) = 531441 * k + 382394 := by
  constructor
  · have arg_eq : 2098 + 2304 * (23577 + 32768 * k) = 75497472 * k + 54323506 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 54323506) = 37748736 * k + 27161753 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 27161753) = 56623104 * k + 40742630 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 40742630) = 28311552 * k + 20371315 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20371315) = 42467328 * k + 30556973 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 30556973) = 63700992 * k + 45835460 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 45835460) = 31850496 * k + 22917730 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 22917730) = 15925248 * k + 11458865 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11458865) = 23887872 * k + 17188298 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17188298) = 11943936 * k + 8594149 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8594149) = 17915904 * k + 12891224 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 12891224) = 8957952 * k + 6445612 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 6445612) = 4478976 * k + 3222806 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (4478976 * k + 3222806) = 2239488 * k + 1611403 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (2239488 * k + 1611403) = 3359232 * k + 2417105 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (3359232 * k + 2417105) = 5038848 * k + 3625658 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3625658) = 2519424 * k + 1812829 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (2519424 * k + 1812829) = 3779136 * k + 2719244 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2719244) = 1889568 * k + 1359622 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1359622) = 944784 * k + 679811 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (944784 * k + 679811) = 1417176 * k + 1019717 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1019717) = 2125764 * k + 1529576 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1529576) = 1062882 * k + 764788 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 764788) = 531441 * k + 382394 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (23577 + 32768 * k)) - 1 = 679477248 * k + 488911553 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 488911553) = 1019215872 * k + 733367330 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 733367330) = 509607936 * k + 366683665 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 366683665) = 764411904 * k + 550025498 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 550025498) = 382205952 * k + 275012749 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 275012749) = 573308928 * k + 412519124 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 412519124) = 286654464 * k + 206259562 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 206259562) = 143327232 * k + 103129781 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 103129781) = 214990848 * k + 154694672 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 154694672) = 107495424 * k + 77347336 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 77347336) = 53747712 * k + 38673668 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 38673668) = 26873856 * k + 19336834 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19336834) = 13436928 * k + 9668417 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 9668417) = 20155392 * k + 14502626 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14502626) = 10077696 * k + 7251313 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7251313) = 15116544 * k + 10876970 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 10876970) = 7558272 * k + 5438485 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5438485) = 11337408 * k + 8157728 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8157728) = 5668704 * k + 4078864 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4078864) = 2834352 * k + 2039432 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2039432) = 1417176 * k + 1019716 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1019716) = 708588 * k + 509858 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (708588 * k + 509858) = 354294 * k + 254929 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (354294 * k + 254929) = 531441 * k + 382394 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_23762 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (23762 + 32768 * k)) = 4782969 * k + 3468545 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (23762 + 32768 * k)) - 1) = 4782969 * k + 3468545 := by
  constructor
  · have arg_eq : 2098 + 2304 * (23762 + 32768 * k) = 75497472 * k + 54749746 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 54749746) = 37748736 * k + 27374873 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 27374873) = 56623104 * k + 41062310 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 41062310) = 28311552 * k + 20531155 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20531155) = 42467328 * k + 30796733 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 30796733) = 63700992 * k + 46195100 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 46195100) = 31850496 * k + 23097550 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23097550) = 15925248 * k + 11548775 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11548775) = 23887872 * k + 17323163 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17323163) = 35831808 * k + 25984745 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 25984745) = 53747712 * k + 38977118 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 38977118) = 26873856 * k + 19488559 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19488559) = 40310784 * k + 29232839 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 29232839) = 60466176 * k + 43849259 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 43849259) = 90699264 * k + 65773889 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 65773889) = 136048896 * k + 98660834 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 98660834) = 68024448 * k + 49330417 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 49330417) = 102036672 * k + 73995626 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 73995626) = 51018336 * k + 36997813 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 36997813) = 76527504 * k + 55496720 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 55496720) = 38263752 * k + 27748360 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 27748360) = 19131876 * k + 13874180 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 13874180) = 9565938 * k + 6937090 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6937090) = 4782969 * k + 3468545 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (23762 + 32768 * k)) - 1 = 679477248 * k + 492747713 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 492747713) = 1019215872 * k + 739121570 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 739121570) = 509607936 * k + 369560785 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 369560785) = 764411904 * k + 554341178 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 554341178) = 382205952 * k + 277170589 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 277170589) = 573308928 * k + 415755884 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 415755884) = 286654464 * k + 207877942 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 207877942) = 143327232 * k + 103938971 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 103938971) = 214990848 * k + 155908457 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 155908457) = 322486272 * k + 233862686 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 233862686) = 161243136 * k + 116931343 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 116931343) = 241864704 * k + 175397015 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (241864704 * k + 175397015) = 362797056 * k + 263095523 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (362797056 * k + 263095523) = 544195584 * k + 394643285 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (544195584 * k + 394643285) = 816293376 * k + 591964928 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (816293376 * k + 591964928) = 408146688 * k + 295982464 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (408146688 * k + 295982464) = 204073344 * k + 147991232 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (204073344 * k + 147991232) = 102036672 * k + 73995616 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 73995616) = 51018336 * k + 36997808 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 36997808) = 25509168 * k + 18498904 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 18498904) = 12754584 * k + 9249452 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9249452) = 6377292 * k + 4624726 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4624726) = 3188646 * k + 2312363 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2312363) = 4782969 * k + 3468545 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_23830 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (23830 + 32768 * k)) = 14348907 * k + 10435412 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (23830 + 32768 * k)) - 1) = 14348907 * k + 10435412 := by
  constructor
  · have arg_eq : 2098 + 2304 * (23830 + 32768 * k) = 75497472 * k + 54906418 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 54906418) = 37748736 * k + 27453209 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 27453209) = 56623104 * k + 41179814 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 41179814) = 28311552 * k + 20589907 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20589907) = 42467328 * k + 30884861 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 30884861) = 63700992 * k + 46327292 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 46327292) = 31850496 * k + 23163646 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23163646) = 15925248 * k + 11581823 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11581823) = 23887872 * k + 17372735 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17372735) = 35831808 * k + 26059103 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (35831808 * k + 26059103) = 53747712 * k + 39088655 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 39088655) = 80621568 * k + 58632983 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 58632983) = 120932352 * k + 87949475 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 87949475) = 181398528 * k + 131924213 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 131924213) = 272097792 * k + 197886320 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (272097792 * k + 197886320) = 136048896 * k + 98943160 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (136048896 * k + 98943160) = 68024448 * k + 49471580 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 49471580) = 34012224 * k + 24735790 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 24735790) = 17006112 * k + 12367895 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12367895) = 25509168 * k + 18551843 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (25509168 * k + 18551843) = 38263752 * k + 27827765 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 27827765) = 57395628 * k + 41741648 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (57395628 * k + 41741648) = 28697814 * k + 20870824 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (28697814 * k + 20870824) = 14348907 * k + 10435412 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (23830 + 32768 * k)) - 1 = 679477248 * k + 494157761 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 494157761) = 1019215872 * k + 741236642 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 741236642) = 509607936 * k + 370618321 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 370618321) = 764411904 * k + 555927482 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 555927482) = 382205952 * k + 277963741 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 277963741) = 573308928 * k + 416945612 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 416945612) = 286654464 * k + 208472806 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 208472806) = 143327232 * k + 104236403 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 104236403) = 214990848 * k + 156354605 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 156354605) = 322486272 * k + 234531908 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (322486272 * k + 234531908) = 161243136 * k + 117265954 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (161243136 * k + 117265954) = 80621568 * k + 58632977 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 58632977) = 120932352 * k + 87949466 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 87949466) = 60466176 * k + 43974733 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (60466176 * k + 43974733) = 90699264 * k + 65962100 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 65962100) = 45349632 * k + 32981050 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 32981050) = 22674816 * k + 16490525 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 16490525) = 34012224 * k + 24735788 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 24735788) = 17006112 * k + 12367894 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12367894) = 8503056 * k + 6183947 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6183947) = 12754584 * k + 9275921 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9275921) = 19131876 * k + 13913882 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 13913882) = 9565938 * k + 6956941 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 6956941) = 14348907 * k + 10435412 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_24081 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (24081 + 32768 * k)) = 1594323 * k + 1171703 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (24081 + 32768 * k)) - 1) = 1594323 * k + 1171703 := by
  constructor
  · have arg_eq : 2098 + 2304 * (24081 + 32768 * k) = 75497472 * k + 55484722 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 55484722) = 37748736 * k + 27742361 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 27742361) = 56623104 * k + 41613542 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 41613542) = 28311552 * k + 20806771 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20806771) = 42467328 * k + 31210157 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 31210157) = 63700992 * k + 46815236 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 46815236) = 31850496 * k + 23407618 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23407618) = 15925248 * k + 11703809 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11703809) = 23887872 * k + 17555714 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17555714) = 11943936 * k + 8777857 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8777857) = 17915904 * k + 13166786 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 13166786) = 8957952 * k + 6583393 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 6583393) = 13436928 * k + 9875090 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 9875090) = 6718464 * k + 4937545 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4937545) = 10077696 * k + 7406318 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7406318) = 5038848 * k + 3703159 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3703159) = 7558272 * k + 5554739 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5554739) = 11337408 * k + 8332109 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8332109) = 17006112 * k + 12498164 := by
      rw [step_odd (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12498164) = 8503056 * k + 6249082 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6249082) = 4251528 * k + 3124541 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3124541) = 6377292 * k + 4686812 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4686812) = 3188646 * k + 2343406 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2343406) = 1594323 * k + 1171703 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (24081 + 32768 * k)) - 1 = 679477248 * k + 499362497 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 499362497) = 1019215872 * k + 749043746 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 749043746) = 509607936 * k + 374521873 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 374521873) = 764411904 * k + 561782810 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 561782810) = 382205952 * k + 280891405 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 280891405) = 573308928 * k + 421337108 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 421337108) = 286654464 * k + 210668554 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 210668554) = 143327232 * k + 105334277 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 105334277) = 214990848 * k + 158001416 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 158001416) = 107495424 * k + 79000708 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 79000708) = 53747712 * k + 39500354 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 39500354) = 26873856 * k + 19750177 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19750177) = 40310784 * k + 29625266 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 29625266) = 20155392 * k + 14812633 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14812633) = 30233088 * k + 22218950 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 22218950) = 15116544 * k + 11109475 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11109475) = 22674816 * k + 16664213 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 16664213) = 34012224 * k + 24996320 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 24996320) = 17006112 * k + 12498160 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12498160) = 8503056 * k + 6249080 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6249080) = 4251528 * k + 3124540 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3124540) = 2125764 * k + 1562270 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1562270) = 1062882 * k + 781135 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 781135) = 1594323 * k + 1171703 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_24165 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (24165 + 32768 * k)) = 4782969 * k + 3527369 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (24165 + 32768 * k)) - 1) = 4782969 * k + 3527369 := by
  constructor
  · have arg_eq : 2098 + 2304 * (24165 + 32768 * k) = 75497472 * k + 55678258 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 55678258) = 37748736 * k + 27839129 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 27839129) = 56623104 * k + 41758694 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 41758694) = 28311552 * k + 20879347 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 20879347) = 42467328 * k + 31319021 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 31319021) = 63700992 * k + 46978532 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 46978532) = 31850496 * k + 23489266 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23489266) = 15925248 * k + 11744633 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11744633) = 23887872 * k + 17616950 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17616950) = 11943936 * k + 8808475 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8808475) = 17915904 * k + 13212713 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 13212713) = 26873856 * k + 19819070 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19819070) = 13436928 * k + 9909535 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 9909535) = 20155392 * k + 14864303 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14864303) = 30233088 * k + 22296455 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 22296455) = 45349632 * k + 33444683 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 33444683) = 68024448 * k + 50167025 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 50167025) = 102036672 * k + 75250538 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (102036672 * k + 75250538) = 51018336 * k + 37625269 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (51018336 * k + 37625269) = 76527504 * k + 56437904 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (76527504 * k + 56437904) = 38263752 * k + 28218952 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (38263752 * k + 28218952) = 19131876 * k + 14109476 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (19131876 * k + 14109476) = 9565938 * k + 7054738 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (9565938 * k + 7054738) = 4782969 * k + 3527369 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (24165 + 32768 * k)) - 1 = 679477248 * k + 501104321 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 501104321) = 1019215872 * k + 751656482 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 751656482) = 509607936 * k + 375828241 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 375828241) = 764411904 * k + 563742362 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 563742362) = 382205952 * k + 281871181 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 281871181) = 573308928 * k + 422806772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 422806772) = 286654464 * k + 211403386 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 211403386) = 143327232 * k + 105701693 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 105701693) = 214990848 * k + 158552540 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 158552540) = 107495424 * k + 79276270 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 79276270) = 53747712 * k + 39638135 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 39638135) = 80621568 * k + 59457203 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (80621568 * k + 59457203) = 120932352 * k + 89185805 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (120932352 * k + 89185805) = 181398528 * k + 133778708 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (181398528 * k + 133778708) = 90699264 * k + 66889354 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (90699264 * k + 66889354) = 45349632 * k + 33444677 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (45349632 * k + 33444677) = 68024448 * k + 50167016 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (68024448 * k + 50167016) = 34012224 * k + 25083508 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (34012224 * k + 25083508) = 17006112 * k + 12541754 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (17006112 * k + 12541754) = 8503056 * k + 6270877 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (8503056 * k + 6270877) = 12754584 * k + 9406316 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (12754584 * k + 9406316) = 6377292 * k + 4703158 := by
      rw [step_even (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4703158) = 3188646 * k + 2351579 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2351579) = 4782969 * k + 3527369 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

theorem meet23_24337 (k : ℕ) :
    shortcutStep^[23] (2098 + 2304 * (24337 + 32768 * k)) = 1594323 * k + 1184159 ∧
    shortcutStep^[23] (9 * (2098 + 2304 * (24337 + 32768 * k)) - 1) = 1594323 * k + 1184159 := by
  constructor
  · have arg_eq : 2098 + 2304 * (24337 + 32768 * k) = 75497472 * k + 56074546 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (75497472 * k + 56074546) = 37748736 * k + 28037273 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (37748736 * k + 28037273) = 56623104 * k + 42055910 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (56623104 * k + 42055910) = 28311552 * k + 21027955 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (28311552 * k + 21027955) = 42467328 * k + 31541933 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (42467328 * k + 31541933) = 63700992 * k + 47312900 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (63700992 * k + 47312900) = 31850496 * k + 23656450 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (31850496 * k + 23656450) = 15925248 * k + 11828225 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (15925248 * k + 11828225) = 23887872 * k + 17742338 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (23887872 * k + 17742338) = 11943936 * k + 8871169 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (11943936 * k + 8871169) = 17915904 * k + 13306754 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (17915904 * k + 13306754) = 8957952 * k + 6653377 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (8957952 * k + 6653377) = 13436928 * k + 9980066 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (13436928 * k + 9980066) = 6718464 * k + 4990033 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (6718464 * k + 4990033) = 10077696 * k + 7485050 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (10077696 * k + 7485050) = 5038848 * k + 3742525 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (5038848 * k + 3742525) = 7558272 * k + 5613788 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (7558272 * k + 5613788) = 3779136 * k + 2806894 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (3779136 * k + 2806894) = 1889568 * k + 1403447 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1889568 * k + 1403447) = 2834352 * k + 2105171 := by
      rw [step_odd (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2105171) = 4251528 * k + 3157757 := by
      rw [step_odd (by omega)]; omega
    have s20 : shortcutStep (4251528 * k + 3157757) = 6377292 * k + 4736636 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (6377292 * k + 4736636) = 3188646 * k + 2368318 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (3188646 * k + 2368318) = 1594323 * k + 1184159 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  · have arg_eq : 9 * (2098 + 2304 * (24337 + 32768 * k)) - 1 = 679477248 * k + 504670913 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (679477248 * k + 504670913) = 1019215872 * k + 757006370 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (1019215872 * k + 757006370) = 509607936 * k + 378503185 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (509607936 * k + 378503185) = 764411904 * k + 567754778 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (764411904 * k + 567754778) = 382205952 * k + 283877389 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (382205952 * k + 283877389) = 573308928 * k + 425816084 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (573308928 * k + 425816084) = 286654464 * k + 212908042 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (286654464 * k + 212908042) = 143327232 * k + 106454021 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (143327232 * k + 106454021) = 214990848 * k + 159681032 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (214990848 * k + 159681032) = 107495424 * k + 79840516 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (107495424 * k + 79840516) = 53747712 * k + 39920258 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (53747712 * k + 39920258) = 26873856 * k + 19960129 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (26873856 * k + 19960129) = 40310784 * k + 29940194 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (40310784 * k + 29940194) = 20155392 * k + 14970097 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (20155392 * k + 14970097) = 30233088 * k + 22455146 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (30233088 * k + 22455146) = 15116544 * k + 11227573 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (15116544 * k + 11227573) = 22674816 * k + 16841360 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (22674816 * k + 16841360) = 11337408 * k + 8420680 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (11337408 * k + 8420680) = 5668704 * k + 4210340 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (5668704 * k + 4210340) = 2834352 * k + 2105170 := by
      rw [step_even (by omega)]; omega
    have s19 : shortcutStep (2834352 * k + 2105170) = 1417176 * k + 1052585 := by
      rw [step_even (by omega)]; omega
    have s20 : shortcutStep (1417176 * k + 1052585) = 2125764 * k + 1578878 := by
      rw [step_odd (by omega)]; omega
    have s21 : shortcutStep (2125764 * k + 1578878) = 1062882 * k + 789439 := by
      rw [step_even (by omega)]; omega
    have s22 : shortcutStep (1062882 * k + 789439) = 1594323 * k + 1184159 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]

end CollatzConjecture.OddMeeting23Shard17
