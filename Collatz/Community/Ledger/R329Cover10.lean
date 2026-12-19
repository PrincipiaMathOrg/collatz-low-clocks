/- R329 forest cover group 10 (z % 32 = 10):
   538 leaves in 11 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group10Part1
import Collatz.Community.Ledger.R329Group10Part2
import Collatz.Community.Ledger.R329Group10Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup10 : List (Nat × Nat × List Int) :=
  leavesGlobal10_01 ++
  leavesGlobal10_02 ++
  leavesGlobal10_03 ++
  leavesGlobal10_04 ++
  leavesGlobal10_05 ++
  leavesGlobal10_06 ++
  leavesGlobal10_07 ++
  leavesGlobal10_08 ++
  leavesGlobal10_09 ++
  leavesGlobal10_10 ++
  leavesGlobal10_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie10 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 10 8192) (.node (.leaf 4106 16384) (.node (.leaf 12298 32768) (.leaf 28682 32768)))) (.node (.node (.node (.leaf 2058 32768) (.leaf 18442 32768)) (.node (.node (.leaf 10250 65536) (.leaf 43018 65536)) (.node (.node (.leaf 26634 131072) (.leaf 92170 131072)) (.node (.leaf 59402 131072) (.leaf 124938 131072))))) (.node (.leaf 6154 16384) (.leaf 14346 16384)))) (.node (.node (.leaf 1034 8192) (.leaf 5130 8192)) (.node (.node (.leaf 3082 16384) (.leaf 11274 16384)) (.leaf 7178 8192)))) (.node (.node (.node (.leaf 522 8192) (.node (.leaf 4618 16384) (.node (.leaf 12810 32768) (.leaf 29194 32768)))) (.node (.node (.node (.node (.leaf 2570 65536) (.leaf 35338 65536)) (.node (.node (.leaf 18954 131072) (.leaf 84490 131072)) (.leaf 51722 65536))) (.leaf 10762 16384)) (.node (.node (.leaf 6666 32768) (.leaf 23050 32768)) (.node (.leaf 14858 32768) (.leaf 31242 32768))))) (.node (.leaf 1546 4096) (.node (.node (.leaf 3594 16384) (.node (.leaf 11786 32768) (.leaf 28170 32768))) (.node (.node (.node (.node (.leaf 7690 131072) (.leaf 73226 131072)) (.node (.leaf 40458 131072) (.leaf 105994 131072))) (.node (.leaf 24074 65536) (.leaf 56842 65536))) (.node (.node (.leaf 15882 65536) (.leaf 48650 65536)) (.node (.node (.node (.leaf 32266 262144) (.leaf 163338 262144)) (.leaf 97802 131072)) (.node (.leaf 65034 131072) (.leaf 130570 131072))))))))) (.node (.node (.node (.node (.node (.node (.leaf 266 32768) (.leaf 16650 32768)) (.leaf 8458 16384)) (.node (.leaf 4362 16384) (.leaf 12554 16384))) (.node (.node (.node (.node (.leaf 2314 65536) (.node (.node (.leaf 35082 262144) (.leaf 166154 262144)) (.leaf 100618 131072))) (.node (.node (.node (.leaf 18698 262144) (.leaf 149770 262144)) (.node (.node (.leaf 84234 524288) (.leaf 346378 524288)) (.leaf 215306 262144))) (.leaf 51466 65536))) (.node (.node (.node (.leaf 10506 131072) (.leaf 76042 131072)) (.node (.node (.leaf 43274 262144) (.leaf 174346 262144)) (.node (.leaf 108810 262144) (.leaf 239882 262144)))) (.leaf 26890 32768))) (.node (.node (.node (.leaf 6410 65536) (.leaf 39178 65536)) (.node (.leaf 22794 65536) (.node (.node (.leaf 55562 262144) (.leaf 186634 262144)) (.leaf 121098 131072)))) (.node (.node (.node (.leaf 14602 131072) (.leaf 80138 131072)) (.node (.leaf 47370 131072) (.leaf 112906 131072))) (.leaf 30986 32768))))) (.node (.node (.node (.node (.node (.node (.leaf 1290 131072) (.node (.leaf 66826 262144) (.leaf 197898 262144))) (.node (.node (.node (.node (.node (.leaf 34058 2097152) (.leaf 1082634 2097152)) (.leaf 558346 1048576)) (.leaf 296202 524288)) (.node (.leaf 165130 524288) (.leaf 427274 524288))) (.node (.leaf 99594 262144) (.node (.node (.leaf 230666 1048576) (.leaf 754954 1048576)) (.leaf 492810 524288))))) (.leaf 17674 32768)) (.leaf 9482 16384)) (.leaf 5386 8192)) (.leaf 3338 4096))) (.node (.node (.leaf 778 4096) (.node (.leaf 2826 8192) (.leaf 6922 8192))) (.node (.node (.node (.leaf 1802 16384) (.node (.leaf 9994 32768) (.leaf 26378 32768))) (.leaf 5898 8192)) (.leaf 3850 4096))))) (.node (.node (.leaf 138 1024) (.node (.leaf 650 2048) (.node (.leaf 1674 4096) (.leaf 3722 4096)))) (.node (.node (.node (.leaf 394 4096) (.leaf 2442 4096)) (.leaf 1418 2048)) (.node (.leaf 906 2048) (.leaf 1930 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 74 8192) (.node (.node (.node (.node (.leaf 4170 131072) (.leaf 69706 131072)) (.node (.node (.node (.leaf 36938 524288) (.leaf 299082 524288)) (.leaf 168010 262144)) (.leaf 102474 131072))) (.node (.node (.leaf 20554 131072) (.leaf 86090 131072)) (.leaf 53322 65536))) (.leaf 12362 16384))) (.node (.node (.leaf 2122 16384) (.leaf 10314 16384)) (.node (.leaf 6218 16384) (.node (.node (.node (.node (.leaf 14410 262144) (.leaf 145482 262144)) (.leaf 79946 131072)) (.node (.node (.leaf 47178 262144) (.leaf 178250 262144)) (.node (.node (.leaf 112714 524288) (.leaf 374858 524288)) (.leaf 243786 262144)))) (.leaf 30794 32768))))) (.node (.node (.node (.leaf 1098 16384) (.node (.leaf 9290 32768) (.leaf 25674 32768))) (.node (.node (.node (.leaf 5194 65536) (.leaf 37962 65536)) (.leaf 21578 32768)) (.node (.leaf 13386 32768) (.node (.leaf 29770 65536) (.node (.leaf 62538 131072) (.leaf 128074 131072)))))) (.node (.node (.leaf 3146 16384) (.node (.node (.leaf 11338 65536) (.leaf 44106 65536)) (.node (.node (.leaf 27722 131072) (.leaf 93258 131072)) (.leaf 60490 65536)))) (.node (.node (.leaf 7242 32768) (.node (.leaf 23626 65536) (.leaf 56394 65536))) (.node (.leaf 15434 32768) (.node (.leaf 31818 65536) (.leaf 64586 65536))))))) (.node (.node (.node (.node (.leaf 586 16384) (.leaf 8778 16384)) (.leaf 4682 8192)) (.leaf 2634 4096)) (.leaf 1610 2048))) (.node (.node (.leaf 330 2048) (.node (.node (.leaf 1354 8192) (.leaf 5450 8192)) (.leaf 3402 4096))) (.node (.node (.node (.leaf 842 8192) (.leaf 4938 8192)) (.node (.leaf 2890 8192) (.node (.node (.leaf 6986 32768) (.node (.leaf 23370 65536) (.leaf 56138 65536))) (.node (.leaf 15178 32768) (.leaf 31562 32768))))) (.node (.node (.leaf 1866 8192) (.node (.leaf 5962 16384) (.node (.node (.leaf 14154 65536) (.node (.node (.node (.leaf 46922 524288) (.leaf 309066 524288)) (.node (.node (.leaf 177994 1048576) (.leaf 702282 1048576)) (.node (.leaf 440138 1048576) (.leaf 964426 1048576)))) (.node (.node (.leaf 112458 524288) (.leaf 374602 524288)) (.leaf 243530 262144)))) (.node (.node (.node (.leaf 30538 262144) (.node (.leaf 161610 524288) (.leaf 423754 524288))) (.leaf 96074 131072)) (.node (.node (.leaf 63306 262144) (.leaf 194378 262144)) (.leaf 128842 131072)))))) (.node (.leaf 3914 8192) (.node (.leaf 8010 16384) (.node (.leaf 16202 32768) (.leaf 32586 32768)))))))) (.node (.node (.node (.node (.leaf 202 4096) (.leaf 2250 4096)) (.leaf 1226 2048)) (.node (.node (.leaf 714 4096) (.node (.leaf 2762 8192) (.node (.leaf 6858 16384) (.leaf 15050 16384)))) (.node (.node (.node (.leaf 1738 16384) (.node (.leaf 9930 32768) (.leaf 26314 32768))) (.node (.leaf 5834 16384) (.node (.leaf 14026 32768) (.leaf 30410 32768)))) (.node (.node (.leaf 3786 16384) (.leaf 11978 16384)) (.leaf 7882 8192))))) (.node (.node (.node (.node (.leaf 458 8192) (.node (.node (.node (.node (.leaf 4554 131072) (.leaf 70090 131072)) (.node (.node (.leaf 37322 262144) (.leaf 168394 262144)) (.leaf 102858 131072))) (.node (.leaf 20938 65536) (.leaf 53706 65536))) (.leaf 12746 16384))) (.node (.node (.leaf 2506 16384) (.node (.leaf 10698 32768) (.leaf 27082 32768))) (.leaf 6602 8192))) (.node (.node (.leaf 1482 8192) (.leaf 5578 8192)) (.node (.node (.leaf 3530 16384) (.node (.node (.node (.leaf 11722 131072) (.node (.leaf 77258 262144) (.leaf 208330 262144))) (.node (.leaf 44490 131072) (.node (.node (.node (.leaf 110026 1048576) (.node (.node (.node (.leaf 634314 8388608) (.node (.leaf 4828618 16777216) (.leaf 13217226 16777216))) (.leaf 2731466 4194304)) (.leaf 1682890 2097152))) (.leaf 372170 524288)) (.leaf 241098 262144)))) (.leaf 28106 32768))) (.node (.node (.node (.leaf 7626 65536) (.leaf 40394 65536)) (.node (.node (.leaf 24010 131072) (.leaf 89546 131072)) (.leaf 56778 65536))) (.node (.node (.node (.leaf 15818 131072) (.node (.leaf 81354 262144) (.node (.leaf 212426 524288) (.leaf 474570 524288)))) (.leaf 48586 65536)) (.leaf 32202 32768)))))) (.node (.leaf 970 2048) (.node (.leaf 1994 4096) (.node (.leaf 4042 8192) (.node (.node (.node (.leaf 8138 65536) (.leaf 40906 65536)) (.leaf 24522 32768)) (.node (.leaf 16330 32768) (.leaf 32714 32768)))))))))) (.node (.node (.node (.leaf 42 512) (.node (.node (.node (.leaf 298 4096) (.leaf 2346 4096)) (.leaf 1322 2048)) (.node (.node (.leaf 810 4096) (.leaf 2858 4096)) (.node (.leaf 1834 4096) (.leaf 3882 4096))))) (.node (.node (.leaf 170 1024) (.node (.node (.node (.leaf 682 8192) (.leaf 4778 8192)) (.node (.leaf 2730 8192) (.leaf 6826 8192))) (.node (.node (.node (.leaf 1706 16384) (.node (.leaf 9898 32768) (.leaf 26282 32768))) (.node (.node (.leaf 5802 32768) (.node (.leaf 22186 65536) (.node (.node (.leaf 54954 262144) (.leaf 186026 262144)) (.node (.leaf 120490 262144) (.leaf 251562 262144))))) (.leaf 13994 16384))) (.leaf 3754 4096)))) (.node (.node (.node (.node (.leaf 426 8192) (.leaf 4522 8192)) (.leaf 2474 4096)) (.node (.node (.leaf 1450 8192) (.leaf 5546 8192)) (.node (.node (.node (.leaf 3498 32768) (.leaf 19882 32768)) (.node (.node (.node (.leaf 11690 131072) (.leaf 77226 131072)) (.node (.node (.leaf 44458 262144) (.leaf 175530 262144)) (.node (.leaf 109994 262144) (.leaf 241066 262144)))) (.leaf 28074 32768))) (.node (.leaf 7594 16384) (.leaf 15786 16384))))) (.node (.node (.leaf 938 4096) (.node (.leaf 2986 8192) (.leaf 7082 8192))) (.leaf 1962 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 106 8192) (.leaf 4202 8192)) (.node (.node (.node (.leaf 2154 32768) (.leaf 18538 32768)) (.leaf 10346 16384)) (.node (.leaf 6250 16384) (.node (.node (.leaf 14442 65536) (.leaf 47210 65536)) (.node (.leaf 30826 65536) (.node (.leaf 63594 131072) (.leaf 129130 131072))))))) (.node (.leaf 1130 4096) (.node (.node (.node (.node (.leaf 3178 65536) (.leaf 35946 65536)) (.node (.node (.leaf 19562 131072) (.node (.leaf 85098 262144) (.node (.leaf 216170 524288) (.leaf 478314 524288)))) (.node (.node (.leaf 52330 262144) (.leaf 183402 262144)) (.leaf 117866 131072)))) (.node (.leaf 11370 32768) (.leaf 27754 32768))) (.node (.leaf 7274 16384) (.leaf 15466 16384))))) (.node (.node (.node (.node (.leaf 618 16384) (.node (.leaf 8810 32768) (.leaf 25194 32768))) (.node (.node (.leaf 4714 32768) (.leaf 21098 32768)) (.node (.leaf 12906 32768) (.leaf 29290 32768)))) (.node (.node (.node (.leaf 2666 32768) (.leaf 19050 32768)) (.node (.node (.node (.leaf 10858 131072) (.leaf 76394 131072)) (.leaf 43626 65536)) (.node (.leaf 27242 65536) (.leaf 60010 65536)))) (.leaf 6762 8192))) (.node (.node (.node (.leaf 1642 16384) (.leaf 9834 16384)) (.node (.leaf 5738 16384) (.node (.leaf 13930 32768) (.leaf 30314 32768)))) (.node (.leaf 3690 8192) (.node (.leaf 7786 16384) (.node (.leaf 15978 32768) (.leaf 32362 32768))))))) (.node (.node (.leaf 362 2048) (.node (.node (.leaf 1386 8192) (.leaf 5482 8192)) (.node (.node (.leaf 3434 16384) (.node (.leaf 11626 32768) (.node (.node (.node (.leaf 28010 262144) (.leaf 159082 262144)) (.node (.node (.leaf 93546 524288) (.leaf 355690 524288)) (.leaf 224618 262144))) (.node (.leaf 60778 131072) (.node (.node (.node (.node (.leaf 126314 2097152) (.leaf 1174890 2097152)) (.leaf 650602 1048576)) (.leaf 388458 524288)) (.node (.leaf 257386 524288) (.leaf 519530 524288))))))) (.node (.leaf 7530 16384) (.leaf 15722 16384))))) (.node (.node (.node (.node (.node (.leaf 874 32768) (.node (.node (.node (.leaf 17258 262144) (.node (.leaf 148330 524288) (.leaf 410474 524288))) (.leaf 82794 131072)) (.leaf 50026 65536))) (.node (.node (.leaf 9066 65536) (.node (.leaf 41834 131072) (.leaf 107370 131072))) (.leaf 25450 32768))) (.node (.node (.node (.node (.node (.leaf 4970 262144) (.leaf 136042 262144)) (.node (.leaf 70506 262144) (.leaf 201578 262144))) (.leaf 37738 65536)) (.leaf 21354 32768)) (.leaf 13162 16384))) (.node (.node (.leaf 2922 16384) (.leaf 11114 16384)) (.leaf 7018 8192))) (.node (.leaf 1898 4096) (.node (.node (.node (.node (.node (.leaf 3946 131072) (.node (.leaf 69482 262144) (.node (.leaf 200554 524288) (.leaf 462698 524288)))) (.node (.node (.node (.leaf 36714 524288) (.node (.leaf 298858 1048576) (.leaf 823146 1048576))) (.leaf 167786 262144)) (.node (.node (.node (.leaf 102250 1048576) (.leaf 626538 1048576)) (.leaf 364394 524288)) (.node (.leaf 233322 524288) (.node (.leaf 495466 1048576) (.leaf 1019754 1048576)))))) (.node (.leaf 20330 65536) (.node (.leaf 53098 131072) (.leaf 118634 131072)))) (.node (.node (.node (.node (.node (.leaf 12138 524288) (.leaf 274282 524288)) (.leaf 143210 262144)) (.node (.node (.node (.leaf 77674 1048576) (.leaf 601962 1048576)) (.leaf 339818 524288)) (.leaf 208746 262144))) (.node (.leaf 44906 131072) (.leaf 110442 131072))) (.node (.leaf 28522 65536) (.node (.node (.leaf 61290 262144) (.node (.node (.leaf 192362 1048576) (.node (.leaf 716650 2097152) (.leaf 1765226 2097152))) (.leaf 454506 524288))) (.node (.node (.leaf 126826 524288) (.node (.leaf 388970 1048576) (.leaf 913258 1048576))) (.node (.leaf 257898 524288) (.node (.leaf 520042 1048576) (.leaf 1044330 1048576)))))))) (.node (.node (.node (.node (.node (.leaf 8042 262144) (.node (.leaf 139114 524288) (.leaf 401258 524288))) (.leaf 73578 131072)) (.node (.node (.leaf 40810 262144) (.leaf 171882 262144)) (.node (.node (.node (.leaf 106346 1048576) (.leaf 630634 1048576)) (.leaf 368490 524288)) (.node (.leaf 237418 524288) (.leaf 499562 524288))))) (.node (.node (.leaf 24426 131072) (.leaf 89962 131072)) (.leaf 57194 65536))) (.node (.node (.node (.leaf 16234 131072) (.leaf 81770 131072)) (.leaf 49002 65536)) (.leaf 32618 32768)))))))) (.node (.node (.node (.node (.leaf 234 4096) (.node (.node (.leaf 2282 16384) (.leaf 10474 16384)) (.leaf 6378 8192))) (.node (.node (.leaf 1258 8192) (.node (.leaf 5354 16384) (.leaf 13546 16384))) (.node (.node (.node (.node (.node (.leaf 3306 131072) (.leaf 68842 131072)) (.leaf 36074 65536)) (.leaf 19690 32768)) (.node (.leaf 11498 32768) (.leaf 27882 32768))) (.node (.leaf 7402 16384) (.leaf 15594 16384))))) (.node (.leaf 746 2048) (.node (.leaf 1770 4096) (.node (.node (.leaf 3818 16384) (.leaf 12010 16384)) (.leaf 7914 8192))))) (.node (.node (.leaf 490 2048) (.node (.node (.leaf 1514 8192) (.leaf 5610 8192)) (.node (.node (.node (.node (.node (.leaf 3562 131072) (.node (.node (.leaf 69098 524288) (.node (.node (.node (.node (.node (.node (.node (.leaf 331242 67108864) (.node (.leaf 33885674 134217728) (.leaf 100994538 134217728))) (.leaf 17108458 33554432)) (.node (.leaf 8719850 33554432) (.leaf 25497066 33554432))) (.node (.leaf 4525546 16777216) (.leaf 12914154 16777216))) (.node (.node (.node (.leaf 2428394 33554432) (.leaf 19205610 33554432)) (.leaf 10817002 16777216)) (.leaf 6622698 8388608))) (.leaf 1379818 2097152)) (.node (.node (.leaf 855530 4194304) (.leaf 2952682 4194304)) (.node (.leaf 1904106 4194304) (.leaf 4001258 4194304))))) (.leaf 200170 262144))) (.node (.node (.leaf 36330 262144) (.leaf 167402 262144)) (.leaf 101866 131072))) (.node (.leaf 19946 65536) (.node (.node (.leaf 52714 262144) (.leaf 183786 262144)) (.node (.leaf 118250 262144) (.leaf 249322 262144))))) (.node (.node (.leaf 11754 65536) (.node (.node (.node (.leaf 44522 524288) (.node (.leaf 306666 1048576) (.leaf 830954 1048576))) (.leaf 175594 262144)) (.node (.node (.leaf 110058 524288) (.node (.leaf 372202 1048576) (.leaf 896490 1048576))) (.node (.leaf 241130 524288) (.leaf 503274 524288))))) (.leaf 28138 32768))) (.node (.leaf 7658 16384) (.node (.leaf 15850 32768) (.node (.node (.node (.leaf 32234 262144) (.leaf 163306 262144)) (.node (.node (.leaf 97770 524288) (.leaf 359914 524288)) (.node (.node (.leaf 228842 1048576) (.leaf 753130 1048576)) (.leaf 490986 524288)))) (.node (.leaf 65002 131072) (.node (.leaf 130538 262144) (.node (.leaf 261610 524288) (.node (.node (.node (.leaf 523754 4194304) (.leaf 2620906 4194304)) (.leaf 1572330 2097152)) (.node (.leaf 1048042 2097152) (.leaf 2096618 2097152)))))))))))) (.node (.leaf 1002 2048) (.node (.leaf 2026 4096) (.node (.leaf 4074 8192) (.leaf 8170 8192)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check10 : coverTrie10.check 10 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie10_cylinders :
    coverTrie10.cylinders =
      leavesGroup10.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup10_shape :
    (leavesGroup10.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup10, leavesGlobal10_01, leavesGlobal10_02, leavesGlobal10_03, leavesGlobal10_04, leavesGlobal10_05, leavesGlobal10_06, leavesGlobal10_07, leavesGlobal10_08, leavesGlobal10_09, leavesGlobal10_10, leavesGlobal10_11, List.all_append,
    leavesGlobal_shape_of leavesChunk10_01_shape.2 table10_01_shape,
    leavesGlobal_shape_of leavesChunk10_02_shape.2 table10_02_shape,
    leavesGlobal_shape_of leavesChunk10_03_shape.2 table10_03_shape,
    leavesGlobal_shape_of leavesChunk10_04_shape.2 table10_04_shape,
    leavesGlobal_shape_of leavesChunk10_05_shape.2 table10_05_shape,
    leavesGlobal_shape_of leavesChunk10_06_shape.2 table10_06_shape,
    leavesGlobal_shape_of leavesChunk10_07_shape.2 table10_07_shape,
    leavesGlobal_shape_of leavesChunk10_08_shape.2 table10_08_shape,
    leavesGlobal_shape_of leavesChunk10_09_shape.2 table10_09_shape,
    leavesGlobal_shape_of leavesChunk10_10_shape.2 table10_10_shape,
    leavesGlobal_shape_of leavesChunk10_11_shape.2 table10_11_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global10 :
    (leavesGroup10.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup10, List.all_append,
    leavesGlobal10_01_all endsAt endsAt_natAbs table10_01_endsAt,
    leavesGlobal10_02_all endsAt endsAt_natAbs table10_02_endsAt,
    leavesGlobal10_03_all endsAt endsAt_natAbs table10_03_endsAt,
    leavesGlobal10_04_all endsAt endsAt_natAbs table10_04_endsAt,
    leavesGlobal10_05_all endsAt endsAt_natAbs table10_05_endsAt,
    leavesGlobal10_06_all endsAt endsAt_natAbs table10_06_endsAt,
    leavesGlobal10_07_all endsAt endsAt_natAbs table10_07_endsAt,
    leavesGlobal10_08_all endsAt endsAt_natAbs table10_08_endsAt,
    leavesGlobal10_09_all endsAt endsAt_natAbs table10_09_endsAt,
    leavesGlobal10_10_all endsAt endsAt_natAbs table10_10_endsAt,
    leavesGlobal10_11_all endsAt endsAt_natAbs table10_11_endsAt, Bool.and_self]

theorem path_all_group10 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 10) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie10) (r := 10)
      (d := 5) (z := z) trie_check10 hz
  rw [coverTrie10_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup10_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global10
    (r, d, path) hleaf
  have hadm' : ∀ j ∈ path, ∃ f, endsAt j =
      (runFull 128 f, runFull 128 (up f)) ∧ HelperAdm V W f := by
    intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    exact ⟨helperAt j, rfl,
      helperOK_of_mem (helperAt_mem hjshape),
      helperAt_endsOdd hjshape,
      hadm (helperAt j) (helperAt_mem hjshape)⟩
  have hmod : z % 2 ^ d = r := by
    have h1 : rp.1 = r := congrArg Prod.fst hleaf_eq.symm
    have h2 : rp.2 = 2 ^ d := congrArg Prod.snd hleaf_eq.symm
    rw [h2, h1] at hzrp
    exact hzrp
  have hz' : z = r + 2 ^ d * (z / 2 ^ d) := by
    have hdm := Nat.div_add_mod z (2 ^ d)
    omega
  rw [hz']
  exact leaf_sound_img hadm' hshape.1 hcheck (z / 2 ^ d)

#print axioms trie_check10
#print axioms coverTrie10_cylinders
#print axioms leavesGroup10_shape
#print axioms all_leaves_global10
#print axioms path_all_group10

end R329Forest
