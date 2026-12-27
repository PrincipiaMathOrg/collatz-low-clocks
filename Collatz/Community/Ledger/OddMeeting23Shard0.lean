import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19

/-! OddMeeting23Shard0 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Shard 0/21 of odd-branch t<=23 meeting certs (311 certs, 15/shard):
B=2098+2304q and Y=9B-1 meet at clock t for exactly-t q classes.
Consumer: OddPaidSource23 assembly, Paid any W / not Source any L
for h=7+8q. Kernel decide only. -/

namespace CollatzConjecture.OddMeeting23Shard0

open CollatzConjecture.QBDirectMeeting

theorem meet17_73 (k : ℕ) :
    shortcutStep^[17] (2098 + 2304 * (73 + 512 * k)) = 59049 * k + 8525 ∧
    shortcutStep^[17] (9 * (2098 + 2304 * (73 + 512 * k)) - 1) = 59049 * k + 8525 := by
  constructor
  · have arg_eq : 2098 + 2304 * (73 + 512 * k) = 1179648 * k + 170290 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 170290) = 589824 * k + 85145 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 85145) = 884736 * k + 127718 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 127718) = 442368 * k + 63859 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 63859) = 663552 * k + 95789 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 95789) = 995328 * k + 143684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 143684) = 497664 * k + 71842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (497664 * k + 71842) = 248832 * k + 35921 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (248832 * k + 35921) = 373248 * k + 53882 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 53882) = 186624 * k + 26941 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (186624 * k + 26941) = 279936 * k + 40412 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (279936 * k + 40412) = 139968 * k + 20206 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (139968 * k + 20206) = 69984 * k + 10103 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (69984 * k + 10103) = 104976 * k + 15155 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (104976 * k + 15155) = 157464 * k + 22733 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 22733) = 236196 * k + 34100 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 34100) = 118098 * k + 17050 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 17050) = 59049 * k + 8525 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (2098 + 2304 * (73 + 512 * k)) - 1 = 10616832 * k + 1532609 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 1532609) = 15925248 * k + 2298914 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 2298914) = 7962624 * k + 1149457 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 1149457) = 11943936 * k + 1724186 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 1724186) = 5971968 * k + 862093 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 862093) = 8957952 * k + 1293140 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 1293140) = 4478976 * k + 646570 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (4478976 * k + 646570) = 2239488 * k + 323285 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2239488 * k + 323285) = 3359232 * k + 484928 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 484928) = 1679616 * k + 242464 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 242464) = 839808 * k + 121232 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 121232) = 419904 * k + 60616 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 60616) = 209952 * k + 30308 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (209952 * k + 30308) = 104976 * k + 15154 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (104976 * k + 15154) = 52488 * k + 7577 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (52488 * k + 7577) = 78732 * k + 11366 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 11366) = 39366 * k + 5683 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (39366 * k + 5683) = 59049 * k + 8525 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet17_477 (k : ℕ) :
    shortcutStep^[17] (2098 + 2304 * (477 + 512 * k)) = 59049 * k + 55118 ∧
    shortcutStep^[17] (9 * (2098 + 2304 * (477 + 512 * k)) - 1) = 59049 * k + 55118 := by
  constructor
  · have arg_eq : 2098 + 2304 * (477 + 512 * k) = 1179648 * k + 1101106 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (1179648 * k + 1101106) = 589824 * k + 550553 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (589824 * k + 550553) = 884736 * k + 825830 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (884736 * k + 825830) = 442368 * k + 412915 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (442368 * k + 412915) = 663552 * k + 619373 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (663552 * k + 619373) = 995328 * k + 929060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (995328 * k + 929060) = 497664 * k + 464530 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (497664 * k + 464530) = 248832 * k + 232265 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (248832 * k + 232265) = 373248 * k + 348398 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (373248 * k + 348398) = 186624 * k + 174199 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (186624 * k + 174199) = 279936 * k + 261299 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (279936 * k + 261299) = 419904 * k + 391949 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (419904 * k + 391949) = 629856 * k + 587924 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 587924) = 314928 * k + 293962 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 293962) = 157464 * k + 146981 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 146981) = 236196 * k + 220472 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (236196 * k + 220472) = 118098 * k + 110236 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (118098 * k + 110236) = 59049 * k + 55118 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
  · have arg_eq : 9 * (2098 + 2304 * (477 + 512 * k)) - 1 = 10616832 * k + 9909953 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (10616832 * k + 9909953) = 15925248 * k + 14864930 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (15925248 * k + 14864930) = 7962624 * k + 7432465 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (7962624 * k + 7432465) = 11943936 * k + 11148698 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (11943936 * k + 11148698) = 5971968 * k + 5574349 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (5971968 * k + 5574349) = 8957952 * k + 8361524 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (8957952 * k + 8361524) = 4478976 * k + 4180762 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (4478976 * k + 4180762) = 2239488 * k + 2090381 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (2239488 * k + 2090381) = 3359232 * k + 3135572 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (3359232 * k + 3135572) = 1679616 * k + 1567786 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (1679616 * k + 1567786) = 839808 * k + 783893 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (839808 * k + 783893) = 1259712 * k + 1175840 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1259712 * k + 1175840) = 629856 * k + 587920 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (629856 * k + 587920) = 314928 * k + 293960 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (314928 * k + 293960) = 157464 * k + 146980 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (157464 * k + 146980) = 78732 * k + 73490 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (78732 * k + 73490) = 39366 * k + 36745 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (39366 * k + 36745) = 59049 * k + 55118 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]

theorem meet18_30 (k : ℕ) :
    shortcutStep^[18] (2098 + 2304 * (30 + 1024 * k)) = 177147 * k + 5348 ∧
    shortcutStep^[18] (9 * (2098 + 2304 * (30 + 1024 * k)) - 1) = 177147 * k + 5348 := by
  constructor
  · have arg_eq : 2098 + 2304 * (30 + 1024 * k) = 2359296 * k + 71218 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 71218) = 1179648 * k + 35609 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 35609) = 1769472 * k + 53414 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 53414) = 884736 * k + 26707 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 26707) = 1327104 * k + 40061 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 40061) = 1990656 * k + 60092 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 60092) = 995328 * k + 30046 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (995328 * k + 30046) = 497664 * k + 15023 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (497664 * k + 15023) = 746496 * k + 22535 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 22535) = 1119744 * k + 33803 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (1119744 * k + 33803) = 1679616 * k + 50705 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 50705) = 2519424 * k + 76058 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 76058) = 1259712 * k + 38029 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 38029) = 1889568 * k + 57044 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1889568 * k + 57044) = 944784 * k + 28522 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 28522) = 472392 * k + 14261 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 14261) = 708588 * k + 21392 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 21392) = 354294 * k + 10696 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 10696) = 177147 * k + 5348 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (2098 + 2304 * (30 + 1024 * k)) - 1 = 21233664 * k + 640961 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 640961) = 31850496 * k + 961442 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 961442) = 15925248 * k + 480721 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 480721) = 23887872 * k + 721082 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 721082) = 11943936 * k + 360541 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 360541) = 17915904 * k + 540812 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 540812) = 8957952 * k + 270406 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8957952 * k + 270406) = 4478976 * k + 135203 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 135203) = 6718464 * k + 202805 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 202805) = 10077696 * k + 304208 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (10077696 * k + 304208) = 5038848 * k + 152104 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (5038848 * k + 152104) = 2519424 * k + 76052 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 76052) = 1259712 * k + 38026 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 38026) = 629856 * k + 19013 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 19013) = 944784 * k + 28520 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (944784 * k + 28520) = 472392 * k + 14260 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 14260) = 236196 * k + 7130 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 7130) = 118098 * k + 3565 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 3565) = 177147 * k + 5348 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_93 (k : ℕ) :
    shortcutStep^[18] (2098 + 2304 * (93 + 1024 * k)) = 177147 * k + 16247 ∧
    shortcutStep^[18] (9 * (2098 + 2304 * (93 + 1024 * k)) - 1) = 177147 * k + 16247 := by
  constructor
  · have arg_eq : 2098 + 2304 * (93 + 1024 * k) = 2359296 * k + 216370 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 216370) = 1179648 * k + 108185 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 108185) = 1769472 * k + 162278 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 162278) = 884736 * k + 81139 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 81139) = 1327104 * k + 121709 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 121709) = 1990656 * k + 182564 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 182564) = 995328 * k + 91282 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (995328 * k + 91282) = 497664 * k + 45641 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (497664 * k + 45641) = 746496 * k + 68462 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 68462) = 373248 * k + 34231 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (373248 * k + 34231) = 559872 * k + 51347 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (559872 * k + 51347) = 839808 * k + 77021 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 77021) = 1259712 * k + 115532 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 115532) = 629856 * k + 57766 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 57766) = 314928 * k + 28883 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 28883) = 472392 * k + 43325 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 43325) = 708588 * k + 64988 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 64988) = 354294 * k + 32494 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 32494) = 177147 * k + 16247 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (2098 + 2304 * (93 + 1024 * k)) - 1 = 21233664 * k + 1947329 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 1947329) = 31850496 * k + 2920994 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 2920994) = 15925248 * k + 1460497 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 1460497) = 23887872 * k + 2190746 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 2190746) = 11943936 * k + 1095373 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 1095373) = 17915904 * k + 1643060 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 1643060) = 8957952 * k + 821530 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8957952 * k + 821530) = 4478976 * k + 410765 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 410765) = 6718464 * k + 616148 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 616148) = 3359232 * k + 308074 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 308074) = 1679616 * k + 154037 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 154037) = 2519424 * k + 231056 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (2519424 * k + 231056) = 1259712 * k + 115528 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 115528) = 629856 * k + 57764 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 57764) = 314928 * k + 28882 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 28882) = 157464 * k + 14441 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 14441) = 236196 * k + 21662 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 21662) = 118098 * k + 10831 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 10831) = 177147 * k + 16247 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_201 (k : ℕ) :
    shortcutStep^[18] (2098 + 2304 * (201 + 1024 * k)) = 177147 * k + 34931 ∧
    shortcutStep^[18] (9 * (2098 + 2304 * (201 + 1024 * k)) - 1) = 177147 * k + 34931 := by
  constructor
  · have arg_eq : 2098 + 2304 * (201 + 1024 * k) = 2359296 * k + 465202 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 465202) = 1179648 * k + 232601 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 232601) = 1769472 * k + 348902 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 348902) = 884736 * k + 174451 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 174451) = 1327104 * k + 261677 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 261677) = 1990656 * k + 392516 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 392516) = 995328 * k + 196258 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (995328 * k + 196258) = 497664 * k + 98129 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (497664 * k + 98129) = 746496 * k + 147194 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 147194) = 373248 * k + 73597 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (373248 * k + 73597) = 559872 * k + 110396 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (559872 * k + 110396) = 279936 * k + 55198 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (279936 * k + 55198) = 139968 * k + 27599 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (139968 * k + 27599) = 209952 * k + 41399 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 41399) = 314928 * k + 62099 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 62099) = 472392 * k + 93149 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (472392 * k + 93149) = 708588 * k + 139724 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (708588 * k + 139724) = 354294 * k + 69862 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (354294 * k + 69862) = 177147 * k + 34931 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (2098 + 2304 * (201 + 1024 * k)) - 1 = 21233664 * k + 4186817 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 4186817) = 31850496 * k + 6280226 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 6280226) = 15925248 * k + 3140113 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 3140113) = 23887872 * k + 4710170 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 4710170) = 11943936 * k + 2355085 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 2355085) = 17915904 * k + 3532628 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 3532628) = 8957952 * k + 1766314 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8957952 * k + 1766314) = 4478976 * k + 883157 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 883157) = 6718464 * k + 1324736 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 1324736) = 3359232 * k + 662368 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 662368) = 1679616 * k + 331184 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 331184) = 839808 * k + 165592 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 165592) = 419904 * k + 82796 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (419904 * k + 82796) = 209952 * k + 41398 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 41398) = 104976 * k + 20699 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (104976 * k + 20699) = 157464 * k + 31049 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 31049) = 236196 * k + 46574 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 46574) = 118098 * k + 23287 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 23287) = 177147 * k + 34931 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_433 (k : ℕ) :
    shortcutStep^[18] (2098 + 2304 * (433 + 1024 * k)) = 59049 * k + 25022 ∧
    shortcutStep^[18] (9 * (2098 + 2304 * (433 + 1024 * k)) - 1) = 59049 * k + 25022 := by
  constructor
  · have arg_eq : 2098 + 2304 * (433 + 1024 * k) = 2359296 * k + 999730 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 999730) = 1179648 * k + 499865 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 499865) = 1769472 * k + 749798 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 749798) = 884736 * k + 374899 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 374899) = 1327104 * k + 562349 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 562349) = 1990656 * k + 843524 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 843524) = 995328 * k + 421762 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (995328 * k + 421762) = 497664 * k + 210881 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (497664 * k + 210881) = 746496 * k + 316322 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 316322) = 373248 * k + 158161 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (373248 * k + 158161) = 559872 * k + 237242 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (559872 * k + 237242) = 279936 * k + 118621 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (279936 * k + 118621) = 419904 * k + 177932 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (419904 * k + 177932) = 209952 * k + 88966 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 88966) = 104976 * k + 44483 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (104976 * k + 44483) = 157464 * k + 66725 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 66725) = 236196 * k + 100088 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 100088) = 118098 * k + 50044 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 50044) = 59049 * k + 25022 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (2098 + 2304 * (433 + 1024 * k)) - 1 = 21233664 * k + 8997569 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 8997569) = 31850496 * k + 13496354 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 13496354) = 15925248 * k + 6748177 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 6748177) = 23887872 * k + 10122266 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 10122266) = 11943936 * k + 5061133 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 5061133) = 17915904 * k + 7591700 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 7591700) = 8957952 * k + 3795850 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8957952 * k + 3795850) = 4478976 * k + 1897925 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 1897925) = 6718464 * k + 2846888 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 2846888) = 3359232 * k + 1423444 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 1423444) = 1679616 * k + 711722 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 711722) = 839808 * k + 355861 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 355861) = 1259712 * k + 533792 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (1259712 * k + 533792) = 629856 * k + 266896 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (629856 * k + 266896) = 314928 * k + 133448 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 133448) = 157464 * k + 66724 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 66724) = 78732 * k + 33362 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (78732 * k + 33362) = 39366 * k + 16681 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (39366 * k + 16681) = 59049 * k + 25022 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet18_681 (k : ℕ) :
    shortcutStep^[18] (2098 + 2304 * (681 + 1024 * k)) = 59049 * k + 39323 ∧
    shortcutStep^[18] (9 * (2098 + 2304 * (681 + 1024 * k)) - 1) = 59049 * k + 39323 := by
  constructor
  · have arg_eq : 2098 + 2304 * (681 + 1024 * k) = 2359296 * k + 1571122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (2359296 * k + 1571122) = 1179648 * k + 785561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1179648 * k + 785561) = 1769472 * k + 1178342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1769472 * k + 1178342) = 884736 * k + 589171 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (884736 * k + 589171) = 1327104 * k + 883757 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1327104 * k + 883757) = 1990656 * k + 1325636 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1990656 * k + 1325636) = 995328 * k + 662818 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (995328 * k + 662818) = 497664 * k + 331409 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (497664 * k + 331409) = 746496 * k + 497114 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (746496 * k + 497114) = 373248 * k + 248557 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (373248 * k + 248557) = 559872 * k + 372836 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (559872 * k + 372836) = 279936 * k + 186418 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (279936 * k + 186418) = 139968 * k + 93209 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (139968 * k + 93209) = 209952 * k + 139814 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 139814) = 104976 * k + 69907 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (104976 * k + 69907) = 157464 * k + 104861 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 104861) = 236196 * k + 157292 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (236196 * k + 157292) = 118098 * k + 78646 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (118098 * k + 78646) = 59049 * k + 39323 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]
  · have arg_eq : 9 * (2098 + 2304 * (681 + 1024 * k)) - 1 = 21233664 * k + 14140097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (21233664 * k + 14140097) = 31850496 * k + 21210146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31850496 * k + 21210146) = 15925248 * k + 10605073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15925248 * k + 10605073) = 23887872 * k + 15907610 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23887872 * k + 15907610) = 11943936 * k + 7953805 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11943936 * k + 7953805) = 17915904 * k + 11930708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17915904 * k + 11930708) = 8957952 * k + 5965354 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8957952 * k + 5965354) = 4478976 * k + 2982677 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4478976 * k + 2982677) = 6718464 * k + 4474016 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (6718464 * k + 4474016) = 3359232 * k + 2237008 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (3359232 * k + 2237008) = 1679616 * k + 1118504 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1679616 * k + 1118504) = 839808 * k + 559252 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (839808 * k + 559252) = 419904 * k + 279626 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (419904 * k + 279626) = 209952 * k + 139813 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (209952 * k + 139813) = 314928 * k + 209720 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (314928 * k + 209720) = 157464 * k + 104860 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (157464 * k + 104860) = 78732 * k + 52430 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (78732 * k + 52430) = 39366 * k + 26215 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (39366 * k + 26215) = 59049 * k + 39323 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17]

theorem meet19_345 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (345 + 2048 * k)) = 59049 * k + 9974 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (345 + 2048 * k)) - 1) = 59049 * k + 9974 := by
  constructor
  · have arg_eq : 2098 + 2304 * (345 + 2048 * k) = 4718592 * k + 796978 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 796978) = 2359296 * k + 398489 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 398489) = 3538944 * k + 597734 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 597734) = 1769472 * k + 298867 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 298867) = 2654208 * k + 448301 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 448301) = 3981312 * k + 672452 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 672452) = 1990656 * k + 336226 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 336226) = 995328 * k + 168113 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 168113) = 1492992 * k + 252170 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 252170) = 746496 * k + 126085 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 126085) = 1119744 * k + 189128 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 189128) = 559872 * k + 94564 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 94564) = 279936 * k + 47282 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (279936 * k + 47282) = 139968 * k + 23641 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (139968 * k + 23641) = 209952 * k + 35462 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (209952 * k + 35462) = 104976 * k + 17731 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (104976 * k + 17731) = 157464 * k + 26597 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (157464 * k + 26597) = 236196 * k + 39896 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 39896) = 118098 * k + 19948 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 19948) = 59049 * k + 9974 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (345 + 2048 * k)) - 1 = 42467328 * k + 7172801 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 7172801) = 63700992 * k + 10759202 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 10759202) = 31850496 * k + 5379601 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 5379601) = 47775744 * k + 8069402 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 8069402) = 23887872 * k + 4034701 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 4034701) = 35831808 * k + 6052052 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 6052052) = 17915904 * k + 3026026 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 3026026) = 8957952 * k + 1513013 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 1513013) = 13436928 * k + 2269520 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 2269520) = 6718464 * k + 1134760 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 1134760) = 3359232 * k + 567380 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 567380) = 1679616 * k + 283690 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 283690) = 839808 * k + 141845 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 141845) = 1259712 * k + 212768 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 212768) = 629856 * k + 106384 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 106384) = 314928 * k + 53192 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 53192) = 157464 * k + 26596 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (157464 * k + 26596) = 78732 * k + 13298 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (78732 * k + 13298) = 39366 * k + 6649 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (39366 * k + 6649) = 59049 * k + 9974 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_861 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (861 + 2048 * k)) = 531441 * k + 223661 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (861 + 2048 * k)) - 1) = 531441 * k + 223661 := by
  constructor
  · have arg_eq : 2098 + 2304 * (861 + 2048 * k) = 4718592 * k + 1985842 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 1985842) = 2359296 * k + 992921 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 992921) = 3538944 * k + 1489382 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1489382) = 1769472 * k + 744691 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 744691) = 2654208 * k + 1117037 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1117037) = 3981312 * k + 1675556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1675556) = 1990656 * k + 837778 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 837778) = 995328 * k + 418889 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 418889) = 1492992 * k + 628334 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 628334) = 746496 * k + 314167 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 314167) = 1119744 * k + 471251 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 471251) = 1679616 * k + 706877 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 706877) = 2519424 * k + 1060316 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1060316) = 1259712 * k + 530158 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 530158) = 629856 * k + 265079 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 265079) = 944784 * k + 397619 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 397619) = 1417176 * k + 596429 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 596429) = 2125764 * k + 894644 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 894644) = 1062882 * k + 447322 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 447322) = 531441 * k + 223661 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (861 + 2048 * k)) - 1 = 42467328 * k + 17872577 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 17872577) = 63700992 * k + 26808866 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 26808866) = 31850496 * k + 13404433 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 13404433) = 47775744 * k + 20106650 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 20106650) = 23887872 * k + 10053325 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 10053325) = 35831808 * k + 15079988 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 15079988) = 17915904 * k + 7539994 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 7539994) = 8957952 * k + 3769997 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 3769997) = 13436928 * k + 5654996 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 5654996) = 6718464 * k + 2827498 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 2827498) = 3359232 * k + 1413749 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1413749) = 5038848 * k + 2120624 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2120624) = 2519424 * k + 1060312 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1060312) = 1259712 * k + 530156 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 530156) = 629856 * k + 265078 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 265078) = 314928 * k + 132539 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 132539) = 472392 * k + 198809 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 198809) = 708588 * k + 298214 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 298214) = 354294 * k + 149107 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 149107) = 531441 * k + 223661 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_937 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (937 + 2048 * k)) = 177147 * k + 81128 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (937 + 2048 * k)) - 1) = 177147 * k + 81128 := by
  constructor
  · have arg_eq : 2098 + 2304 * (937 + 2048 * k) = 4718592 * k + 2160946 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2160946) = 2359296 * k + 1080473 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1080473) = 3538944 * k + 1620710 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1620710) = 1769472 * k + 810355 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 810355) = 2654208 * k + 1215533 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1215533) = 3981312 * k + 1823300 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1823300) = 1990656 * k + 911650 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 911650) = 995328 * k + 455825 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 455825) = 1492992 * k + 683738 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 683738) = 746496 * k + 341869 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 341869) = 1119744 * k + 512804 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 512804) = 559872 * k + 256402 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 256402) = 279936 * k + 128201 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (279936 * k + 128201) = 419904 * k + 192302 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 192302) = 209952 * k + 96151 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (209952 * k + 96151) = 314928 * k + 144227 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 144227) = 472392 * k + 216341 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 216341) = 708588 * k + 324512 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 324512) = 354294 * k + 162256 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 162256) = 177147 * k + 81128 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (937 + 2048 * k)) - 1 = 42467328 * k + 19448513 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 19448513) = 63700992 * k + 29172770 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 29172770) = 31850496 * k + 14586385 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 14586385) = 47775744 * k + 21879578 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 21879578) = 23887872 * k + 10939789 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 10939789) = 35831808 * k + 16409684 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 16409684) = 17915904 * k + 8204842 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 8204842) = 8957952 * k + 4102421 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4102421) = 13436928 * k + 6153632 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 6153632) = 6718464 * k + 3076816 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3076816) = 3359232 * k + 1538408 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1538408) = 1679616 * k + 769204 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 769204) = 839808 * k + 384602 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 384602) = 419904 * k + 192301 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 192301) = 629856 * k + 288452 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 288452) = 314928 * k + 144226 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 144226) = 157464 * k + 72113 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (157464 * k + 72113) = 236196 * k + 108170 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 108170) = 118098 * k + 54085 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 54085) = 177147 * k + 81128 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_942 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (942 + 2048 * k)) = 177147 * k + 81560 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (942 + 2048 * k)) - 1) = 177147 * k + 81560 := by
  constructor
  · have arg_eq : 2098 + 2304 * (942 + 2048 * k) = 4718592 * k + 2172466 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2172466) = 2359296 * k + 1086233 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1086233) = 3538944 * k + 1629350 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1629350) = 1769472 * k + 814675 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 814675) = 2654208 * k + 1222013 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1222013) = 3981312 * k + 1833020 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1833020) = 1990656 * k + 916510 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 916510) = 995328 * k + 458255 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 458255) = 1492992 * k + 687383 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 687383) = 2239488 * k + 1031075 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (2239488 * k + 1031075) = 3359232 * k + 1546613 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1546613) = 5038848 * k + 2319920 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2319920) = 2519424 * k + 1159960 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1159960) = 1259712 * k + 579980 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 579980) = 629856 * k + 289990 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 289990) = 314928 * k + 144995 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 144995) = 472392 * k + 217493 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 217493) = 708588 * k + 326240 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 326240) = 354294 * k + 163120 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 163120) = 177147 * k + 81560 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (942 + 2048 * k)) - 1 = 42467328 * k + 19552193 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 19552193) = 63700992 * k + 29328290 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 29328290) = 31850496 * k + 14664145 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 14664145) = 47775744 * k + 21996218 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 21996218) = 23887872 * k + 10998109 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 10998109) = 35831808 * k + 16497164 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 16497164) = 17915904 * k + 8248582 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 8248582) = 8957952 * k + 4124291 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4124291) = 13436928 * k + 6186437 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 6186437) = 20155392 * k + 9279656 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (20155392 * k + 9279656) = 10077696 * k + 4639828 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (10077696 * k + 4639828) = 5038848 * k + 2319914 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2319914) = 2519424 * k + 1159957 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1159957) = 3779136 * k + 1739936 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 1739936) = 1889568 * k + 869968 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 869968) = 944784 * k + 434984 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 434984) = 472392 * k + 217492 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 217492) = 236196 * k + 108746 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 108746) = 118098 * k + 54373 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 54373) = 177147 * k + 81560 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_969 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (969 + 2048 * k)) = 531441 * k + 251687 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (969 + 2048 * k)) - 1) = 531441 * k + 251687 := by
  constructor
  · have arg_eq : 2098 + 2304 * (969 + 2048 * k) = 4718592 * k + 2234674 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2234674) = 2359296 * k + 1117337 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1117337) = 3538944 * k + 1676006 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 1676006) = 1769472 * k + 838003 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 838003) = 2654208 * k + 1257005 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1257005) = 3981312 * k + 1885508 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 1885508) = 1990656 * k + 942754 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 942754) = 995328 * k + 471377 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 471377) = 1492992 * k + 707066 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 707066) = 746496 * k + 353533 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 353533) = 1119744 * k + 530300 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 530300) = 559872 * k + 265150 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 265150) = 279936 * k + 132575 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (279936 * k + 132575) = 419904 * k + 198863 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 198863) = 629856 * k + 298295 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 298295) = 944784 * k + 447443 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 447443) = 1417176 * k + 671165 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (1417176 * k + 671165) = 2125764 * k + 1006748 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (2125764 * k + 1006748) = 1062882 * k + 503374 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (1062882 * k + 503374) = 531441 * k + 251687 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (969 + 2048 * k)) - 1 = 42467328 * k + 20112065 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 20112065) = 63700992 * k + 30168098 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 30168098) = 31850496 * k + 15084049 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 15084049) = 47775744 * k + 22626074 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 22626074) = 23887872 * k + 11313037 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 11313037) = 35831808 * k + 16969556 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 16969556) = 17915904 * k + 8484778 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 8484778) = 8957952 * k + 4242389 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 4242389) = 13436928 * k + 6363584 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 6363584) = 6718464 * k + 3181792 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3181792) = 3359232 * k + 1590896 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1590896) = 1679616 * k + 795448 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 795448) = 839808 * k + 397724 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 397724) = 419904 * k + 198862 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 198862) = 209952 * k + 99431 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (209952 * k + 99431) = 314928 * k + 149147 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 149147) = 472392 * k + 223721 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 223721) = 708588 * k + 335582 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 335582) = 354294 * k + 167791 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 167791) = 531441 * k + 251687 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1181 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (1181 + 2048 * k)) = 177147 * k + 102233 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (1181 + 2048 * k)) - 1) = 177147 * k + 102233 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1181 + 2048 * k) = 4718592 * k + 2723122 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 2723122) = 2359296 * k + 1361561 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1361561) = 3538944 * k + 2042342 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2042342) = 1769472 * k + 1021171 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1021171) = 2654208 * k + 1531757 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 1531757) = 3981312 * k + 2297636 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 2297636) = 1990656 * k + 1148818 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 1148818) = 995328 * k + 574409 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 574409) = 1492992 * k + 861614 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 861614) = 746496 * k + 430807 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 430807) = 1119744 * k + 646211 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 646211) = 1679616 * k + 969317 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 969317) = 2519424 * k + 1453976 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1453976) = 1259712 * k + 726988 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 726988) = 629856 * k + 363494 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 363494) = 314928 * k + 181747 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 181747) = 472392 * k + 272621 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 272621) = 708588 * k + 408932 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 408932) = 354294 * k + 204466 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 204466) = 177147 * k + 102233 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (1181 + 2048 * k)) - 1 = 42467328 * k + 24508097 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 24508097) = 63700992 * k + 36762146 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 36762146) = 31850496 * k + 18381073 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 18381073) = 47775744 * k + 27571610 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 27571610) = 23887872 * k + 13785805 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 13785805) = 35831808 * k + 20678708 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 20678708) = 17915904 * k + 10339354 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 10339354) = 8957952 * k + 5169677 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 5169677) = 13436928 * k + 7754516 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 7754516) = 6718464 * k + 3877258 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 3877258) = 3359232 * k + 1938629 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 1938629) = 5038848 * k + 2907944 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (5038848 * k + 2907944) = 2519424 * k + 1453972 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1453972) = 1259712 * k + 726986 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 726986) = 629856 * k + 363493 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 363493) = 944784 * k + 545240 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 545240) = 472392 * k + 272620 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 272620) = 236196 * k + 136310 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 136310) = 118098 * k + 68155 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 68155) = 177147 * k + 102233 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1569 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (1569 + 2048 * k)) = 177147 * k + 135794 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (1569 + 2048 * k)) - 1) = 177147 * k + 135794 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1569 + 2048 * k) = 4718592 * k + 3617074 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3617074) = 2359296 * k + 1808537 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1808537) = 3538944 * k + 2712806 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2712806) = 1769472 * k + 1356403 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1356403) = 2654208 * k + 2034605 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2034605) = 3981312 * k + 3051908 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3051908) = 1990656 * k + 1525954 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 1525954) = 995328 * k + 762977 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 762977) = 1492992 * k + 1144466 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1144466) = 746496 * k + 572233 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 572233) = 1119744 * k + 858350 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 858350) = 559872 * k + 429175 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 429175) = 839808 * k + 643763 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 643763) = 1259712 * k + 965645 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 965645) = 1889568 * k + 1448468 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1448468) = 944784 * k + 724234 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 724234) = 472392 * k + 362117 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 362117) = 708588 * k + 543176 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 543176) = 354294 * k + 271588 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 271588) = 177147 * k + 135794 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (1569 + 2048 * k)) - 1 = 42467328 * k + 32553665 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 32553665) = 63700992 * k + 48830498 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 48830498) = 31850496 * k + 24415249 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 24415249) = 47775744 * k + 36622874 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 36622874) = 23887872 * k + 18311437 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 18311437) = 35831808 * k + 27467156 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 27467156) = 17915904 * k + 13733578 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 13733578) = 8957952 * k + 6866789 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 6866789) = 13436928 * k + 10300184 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 10300184) = 6718464 * k + 5150092 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 5150092) = 3359232 * k + 2575046 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2575046) = 1679616 * k + 1287523 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1287523) = 2519424 * k + 1931285 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 1931285) = 3779136 * k + 2896928 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (3779136 * k + 2896928) = 1889568 * k + 1448464 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (1889568 * k + 1448464) = 944784 * k + 724232 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (944784 * k + 724232) = 472392 * k + 362116 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 362116) = 236196 * k + 181058 := by
      rw [step_even (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 181058) = 118098 * k + 90529 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 90529) = 177147 * k + 135794 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

theorem meet19_1713 (k : ℕ) :
    shortcutStep^[19] (2098 + 2304 * (1713 + 2048 * k)) = 177147 * k + 148250 ∧
    shortcutStep^[19] (9 * (2098 + 2304 * (1713 + 2048 * k)) - 1) = 177147 * k + 148250 := by
  constructor
  · have arg_eq : 2098 + 2304 * (1713 + 2048 * k) = 4718592 * k + 3948850 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (4718592 * k + 3948850) = 2359296 * k + 1974425 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (2359296 * k + 1974425) = 3538944 * k + 2961638 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (3538944 * k + 2961638) = 1769472 * k + 1480819 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (1769472 * k + 1480819) = 2654208 * k + 2221229 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (2654208 * k + 2221229) = 3981312 * k + 3331844 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (3981312 * k + 3331844) = 1990656 * k + 1665922 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (1990656 * k + 1665922) = 995328 * k + 832961 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (995328 * k + 832961) = 1492992 * k + 1249442 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1492992 * k + 1249442) = 746496 * k + 624721 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (746496 * k + 624721) = 1119744 * k + 937082 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (1119744 * k + 937082) = 559872 * k + 468541 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (559872 * k + 468541) = 839808 * k + 702812 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (839808 * k + 702812) = 419904 * k + 351406 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (419904 * k + 351406) = 209952 * k + 175703 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (209952 * k + 175703) = 314928 * k + 263555 := by
      rw [step_odd (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 263555) = 472392 * k + 395333 := by
      rw [step_odd (by omega)]; omega
    have s16 : shortcutStep (472392 * k + 395333) = 708588 * k + 593000 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (708588 * k + 593000) = 354294 * k + 296500 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (354294 * k + 296500) = 177147 * k + 148250 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  · have arg_eq : 9 * (2098 + 2304 * (1713 + 2048 * k)) - 1 = 42467328 * k + 35539649 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (42467328 * k + 35539649) = 63700992 * k + 53309474 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (63700992 * k + 53309474) = 31850496 * k + 26654737 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (31850496 * k + 26654737) = 47775744 * k + 39982106 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (47775744 * k + 39982106) = 23887872 * k + 19991053 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (23887872 * k + 19991053) = 35831808 * k + 29986580 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (35831808 * k + 29986580) = 17915904 * k + 14993290 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (17915904 * k + 14993290) = 8957952 * k + 7496645 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (8957952 * k + 7496645) = 13436928 * k + 11244968 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (13436928 * k + 11244968) = 6718464 * k + 5622484 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (6718464 * k + 5622484) = 3359232 * k + 2811242 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (3359232 * k + 2811242) = 1679616 * k + 1405621 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (1679616 * k + 1405621) = 2519424 * k + 2108432 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (2519424 * k + 2108432) = 1259712 * k + 1054216 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (1259712 * k + 1054216) = 629856 * k + 527108 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (629856 * k + 527108) = 314928 * k + 263554 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (314928 * k + 263554) = 157464 * k + 131777 := by
      rw [step_even (by omega)]; omega
    have s16 : shortcutStep (157464 * k + 131777) = 236196 * k + 197666 := by
      rw [step_odd (by omega)]; omega
    have s17 : shortcutStep (236196 * k + 197666) = 118098 * k + 98833 := by
      rw [step_even (by omega)]; omega
    have s18 : shortcutStep (118098 * k + 98833) = 177147 * k + 148250 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

end CollatzConjecture.OddMeeting23Shard0
