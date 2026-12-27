/- R329 forest cover group 24 (z % 32 = 24):
   513 leaves in 11 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group24Part1
import Collatz.Community.Ledger.R329Group24Part2
import Collatz.Community.Ledger.R329Group24Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup24 : List (Nat × Nat × List Int) :=
  leavesGlobal24_01 ++
  leavesGlobal24_02 ++
  leavesGlobal24_03 ++
  leavesGlobal24_04 ++
  leavesGlobal24_05 ++
  leavesGlobal24_06 ++
  leavesGlobal24_07 ++
  leavesGlobal24_08 ++
  leavesGlobal24_09 ++
  leavesGlobal24_10 ++
  leavesGlobal24_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie24 : CoverTrie :=
  (.node (.node (.node (.node (.leaf 24 512) (.node (.node (.node (.leaf 280 4096) (.leaf 2328 4096)) (.node (.node (.node (.node (.leaf 1304 32768) (.leaf 17688 32768)) (.node (.node (.leaf 9496 65536) (.leaf 42264 65536)) (.node (.leaf 25880 65536) (.node (.leaf 58648 131072) (.leaf 124184 131072))))) (.leaf 5400 8192)) (.node (.node (.node (.node (.leaf 3352 65536) (.node (.leaf 36120 131072) (.leaf 101656 131072))) (.leaf 19736 32768)) (.node (.node (.node (.node (.leaf 11544 262144) (.leaf 142616 262144)) (.node (.leaf 77080 262144) (.node (.node (.leaf 208152 1048576) (.leaf 732440 1048576)) (.leaf 470296 524288)))) (.node (.node (.leaf 44312 262144) (.leaf 175384 262144)) (.leaf 109848 131072))) (.node (.node (.node (.node (.leaf 27928 524288) (.node (.leaf 290072 1048576) (.leaf 814360 1048576))) (.node (.node (.leaf 159000 1048576) (.leaf 683288 1048576)) (.leaf 421144 524288))) (.node (.node (.leaf 93464 524288) (.leaf 355608 524288)) (.leaf 224536 262144))) (.leaf 60696 65536)))) (.node (.leaf 7448 16384) (.leaf 15640 16384))))) (.node (.node (.node (.leaf 792 8192) (.leaf 4888 8192)) (.node (.node (.leaf 2840 16384) (.node (.leaf 11032 32768) (.leaf 27416 32768))) (.node (.node (.leaf 6936 32768) (.leaf 23320 32768)) (.leaf 15128 16384)))) (.node (.node (.node (.node (.node (.node (.leaf 1816 131072) (.leaf 67352 131072)) (.node (.node (.leaf 34584 262144) (.node (.leaf 165656 524288) (.leaf 427800 524288))) (.node (.leaf 100120 262144) (.node (.leaf 231192 524288) (.node (.leaf 493336 1048576) (.leaf 1017624 1048576)))))) (.node (.node (.node (.leaf 18200 262144) (.leaf 149272 262144)) (.leaf 83736 131072)) (.node (.leaf 50968 131072) (.leaf 116504 131072)))) (.node (.node (.node (.node (.leaf 10008 262144) (.node (.leaf 141080 524288) (.node (.leaf 403224 1048576) (.node (.node (.leaf 927512 4194304) (.leaf 3024664 4194304)) (.leaf 1976088 2097152))))) (.leaf 75544 131072)) (.node (.node (.leaf 42776 262144) (.node (.leaf 173848 524288) (.leaf 435992 524288))) (.leaf 108312 131072))) (.node (.leaf 26392 65536) (.node (.node (.node (.node (.node (.leaf 59160 2097152) (.leaf 1107736 2097152)) (.node (.leaf 583448 2097152) (.leaf 1632024 2097152))) (.node (.leaf 321304 1048576) (.leaf 845592 1048576))) (.node (.node (.node (.leaf 190232 2097152) (.node (.leaf 1238808 4194304) (.leaf 3335960 4194304))) (.node (.leaf 714520 2097152) (.node (.node (.node (.leaf 1763096 16777216) (.leaf 10151704 16777216)) (.leaf 5957400 8388608)) (.node (.leaf 3860248 8388608) (.leaf 8054552 8388608))))) (.leaf 452376 524288))) (.node (.node (.leaf 124696 524288) (.node (.leaf 386840 1048576) (.node (.leaf 911128 2097152) (.leaf 1959704 2097152)))) (.node (.leaf 255768 524288) (.node (.leaf 517912 1048576) (.leaf 1042200 1048576)))))))) (.node (.node (.leaf 5912 32768) (.leaf 22296 32768)) (.node (.node (.leaf 14104 65536) (.leaf 46872 65536)) (.node (.node (.leaf 30488 131072) (.leaf 96024 131072)) (.leaf 63256 65536))))) (.node (.leaf 3864 8192) (.node (.node (.leaf 7960 32768) (.leaf 24344 32768)) (.node (.leaf 16152 32768) (.leaf 32536 32768)))))))) (.node (.node (.node (.leaf 152 2048) (.leaf 1176 2048)) (.node (.node (.node (.leaf 664 8192) (.leaf 4760 8192)) (.leaf 2712 4096)) (.node (.node (.node (.node (.leaf 1688 32768) (.leaf 18072 32768)) (.leaf 9880 16384)) (.node (.node (.leaf 5784 32768) (.leaf 22168 32768)) (.leaf 13976 16384))) (.leaf 3736 4096)))) (.node (.node (.node (.node (.leaf 408 8192) (.node (.node (.leaf 4504 32768) (.leaf 20888 32768)) (.node (.leaf 12696 32768) (.leaf 29080 32768)))) (.node (.leaf 2456 8192) (.leaf 6552 8192))) (.node (.node (.leaf 1432 8192) (.leaf 5528 8192)) (.node (.node (.node (.node (.leaf 3480 65536) (.leaf 36248 65536)) (.node (.leaf 19864 65536) (.leaf 52632 65536))) (.leaf 11672 16384)) (.node (.node (.node (.leaf 7576 65536) (.leaf 40344 65536)) (.leaf 23960 32768)) (.leaf 15768 16384))))) (.leaf 920 1024)))) (.node (.node (.node (.node (.leaf 88 2048) (.leaf 1112 2048)) (.node (.leaf 600 2048) (.node (.node (.leaf 1624 8192) (.node (.leaf 5720 16384) (.leaf 13912 16384))) (.leaf 3672 4096)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 344 65536) (.node (.leaf 33112 131072) (.leaf 98648 131072))) (.leaf 16728 32768)) (.leaf 8536 16384)) (.node (.leaf 4440 16384) (.node (.node (.node (.node (.node (.leaf 12632 524288) (.node (.leaf 274776 1048576) (.leaf 799064 1048576))) (.leaf 143704 262144)) (.leaf 78168 131072)) (.leaf 45400 65536)) (.node (.leaf 29016 65536) (.node (.node (.leaf 61784 262144) (.leaf 192856 262144)) (.leaf 127320 131072)))))) (.node (.node (.node (.node (.leaf 2392 65536) (.leaf 35160 65536)) (.node (.leaf 18776 65536) (.node (.leaf 51544 131072) (.leaf 117080 131072)))) (.node (.leaf 10584 32768) (.node (.leaf 26968 65536) (.leaf 59736 65536)))) (.node (.node (.node (.leaf 6488 65536) (.leaf 39256 65536)) (.node (.leaf 22872 65536) (.leaf 55640 65536))) (.node (.node (.leaf 14680 65536) (.node (.leaf 47448 131072) (.node (.leaf 112984 262144) (.leaf 244056 262144)))) (.node (.node (.leaf 31064 131072) (.node (.leaf 96600 262144) (.leaf 227672 262144))) (.node (.leaf 63832 131072) (.node (.leaf 129368 262144) (.leaf 260440 262144)))))))) (.node (.node (.node (.leaf 1368 16384) (.leaf 9560 16384)) (.leaf 5464 8192)) (.node (.node (.leaf 3416 16384) (.leaf 11608 16384)) (.leaf 7512 8192)))) (.node (.node (.node (.node (.leaf 856 16384) (.leaf 9048 16384)) (.node (.leaf 4952 16384) (.leaf 13144 16384))) (.node (.node (.node (.leaf 2904 32768) (.leaf 19288 32768)) (.leaf 11096 16384)) (.node (.leaf 7000 16384) (.leaf 15192 16384)))) (.node (.node (.node (.node (.node (.leaf 1880 65536) (.leaf 34648 65536)) (.node (.leaf 18264 65536) (.leaf 51032 65536))) (.node (.leaf 10072 32768) (.leaf 26456 32768))) (.node (.node (.leaf 5976 32768) (.leaf 22360 32768)) (.node (.node (.leaf 14168 65536) (.leaf 46936 65536)) (.node (.leaf 30552 65536) (.leaf 63320 65536))))) (.node (.node (.node (.leaf 3928 32768) (.node (.node (.leaf 20312 131072) (.leaf 85848 131072)) (.leaf 53080 65536))) (.node (.node (.node (.leaf 12120 131072) (.node (.leaf 77656 262144) (.leaf 208728 262144))) (.leaf 44888 65536)) (.leaf 28504 32768))) (.node (.node (.leaf 8024 32768) (.node (.leaf 24408 65536) (.node (.leaf 57176 131072) (.leaf 122712 131072)))) (.node (.leaf 16216 32768) (.node (.leaf 32600 65536) (.node (.leaf 65368 131072) (.leaf 130904 131072)))))))))) (.leaf 216 256))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 56 16384) (.leaf 8248 16384)) (.node (.node (.leaf 4152 32768) (.node (.leaf 20536 65536) (.node (.node (.leaf 53304 262144) (.leaf 184376 262144)) (.node (.leaf 118840 262144) (.leaf 249912 262144))))) (.leaf 12344 16384))) (.node (.leaf 2104 8192) (.leaf 6200 8192))) (.node (.node (.node (.leaf 1080 16384) (.leaf 9272 16384)) (.leaf 5176 8192)) (.node (.leaf 3128 8192) (.node (.node (.node (.leaf 7224 65536) (.node (.leaf 39992 131072) (.leaf 105528 131072))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 23608 33554432) (.leaf 16800824 33554432)) (.leaf 8412216 16777216)) (.node (.node (.leaf 4217912 33554432) (.node (.leaf 20995128 67108864) (.leaf 54549560 67108864))) (.node (.leaf 12606520 33554432) (.leaf 29383736 33554432)))) (.leaf 2120760 4194304)) (.node (.node (.leaf 1072184 8388608) (.node (.node (.leaf 5266488 33554432) (.node (.leaf 22043704 67108864) (.node (.leaf 55598136 134217728) (.leaf 122707000 134217728)))) (.leaf 13655096 16777216))) (.leaf 3169336 4194304))) (.node (.leaf 547896 2097152) (.node (.node (.node (.node (.leaf 1596472 33554432) (.leaf 18373688 33554432)) (.node (.leaf 9985080 33554432) (.leaf 26762296 33554432))) (.node (.leaf 5790776 16777216) (.leaf 14179384 16777216))) (.node (.node (.node (.node (.node (.leaf 3693624 134217728) (.leaf 70802488 134217728)) (.leaf 37248056 67108864)) (.leaf 20470840 33554432)) (.leaf 12082232 16777216)) (.leaf 7887928 8388608))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 285752 67108864) (.leaf 33840184 67108864)) (.leaf 17062968 33554432)) (.leaf 8674360 16777216)) (.leaf 4480056 8388608)) (.node (.node (.leaf 2382904 16777216) (.node (.leaf 10771512 33554432) (.leaf 27548728 33554432))) (.node (.leaf 6577208 16777216) (.node (.leaf 14965816 33554432) (.leaf 31743032 33554432))))) (.leaf 1334328 2097152)) (.leaf 810040 1048576))) (.leaf 154680 262144)) (.node (.node (.node (.node (.node (.node (.leaf 89144 8388608) (.leaf 4283448 8388608)) (.node (.node (.leaf 2186296 16777216) (.leaf 10574904 16777216)) (.leaf 6380600 8388608))) (.node (.node (.node (.leaf 1137720 16777216) (.node (.node (.node (.leaf 9526328 134217728) (.leaf 76635192 134217728)) (.leaf 43080760 67108864)) (.leaf 26303544 33554432))) (.node (.node (.leaf 5332024 33554432) (.leaf 22109240 33554432)) (.leaf 13720632 16777216))) (.node (.leaf 3234872 8388608) (.leaf 7429176 8388608)))) (.node (.node (.node (.node (.leaf 613432 16777216) (.node (.node (.leaf 9002040 67108864) (.leaf 42556472 67108864)) (.leaf 25779256 33554432))) (.leaf 4807736 8388608)) (.leaf 2710584 4194304)) (.node (.node (.node (.leaf 1662008 16777216) (.leaf 10050616 16777216)) (.node (.leaf 5856312 16777216) (.leaf 14244920 16777216))) (.leaf 3759160 4194304)))) (.leaf 351288 524288)) (.node (.node (.node (.leaf 220216 2097152) (.leaf 1268792 2097152)) (.leaf 744504 1048576)) (.node (.leaf 482360 1048576) (.node (.node (.node (.leaf 1006648 8388608) (.leaf 5200952 8388608)) (.node (.leaf 3103800 8388608) (.leaf 7298104 8388608))) (.node (.leaf 2055224 4194304) (.node (.leaf 4152376 8388608) (.leaf 8346680 8388608)))))))) (.leaf 56376 65536))) (.leaf 15416 16384))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 568 524288) (.leaf 262712 524288)) (.leaf 131640 262144)) (.leaf 66104 131072)) (.leaf 33336 65536)) (.node (.node (.node (.node (.node (.leaf 16952 1048576) (.leaf 541240 1048576)) (.leaf 279096 524288)) (.leaf 148024 262144)) (.leaf 82488 131072)) (.node (.leaf 49720 131072) (.leaf 115256 131072)))) (.node (.node (.node (.node (.node (.leaf 8760 524288) (.leaf 270904 524288)) (.leaf 139832 262144)) (.leaf 74296 131072)) (.node (.node (.node (.leaf 41528 524288) (.leaf 303672 524288)) (.node (.leaf 172600 524288) (.leaf 434744 524288))) (.node (.leaf 107064 262144) (.leaf 238136 262144)))) (.leaf 25144 32768))) (.node (.node (.node (.leaf 4664 65536) (.node (.leaf 37432 131072) (.leaf 102968 131072))) (.node (.leaf 21048 65536) (.leaf 53816 65536))) (.node (.leaf 12856 32768) (.leaf 29240 32768)))) (.node (.node (.leaf 2616 16384) (.leaf 10808 16384)) (.node (.node (.leaf 6712 32768) (.node (.node (.node (.node (.leaf 23096 524288) (.node (.leaf 285240 1048576) (.leaf 809528 1048576))) (.leaf 154168 262144)) (.node (.leaf 88632 262144) (.leaf 219704 262144))) (.leaf 55864 65536))) (.node (.node (.node (.leaf 14904 131072) (.leaf 80440 131072)) (.node (.node (.leaf 47672 262144) (.node (.node (.leaf 178744 1048576) (.leaf 703032 1048576)) (.leaf 440888 524288))) (.node (.leaf 113208 262144) (.leaf 244280 262144)))) (.leaf 31288 32768))))) (.node (.leaf 1592 4096) (.node (.node (.leaf 3640 16384) (.leaf 11832 16384)) (.leaf 7736 8192))))) (.node (.node (.node (.node (.leaf 312 8192) (.node (.node (.leaf 4408 32768) (.node (.node (.node (.leaf 20792 262144) (.node (.node (.leaf 151864 1048576) (.node (.leaf 676152 2097152) (.leaf 1724728 2097152))) (.node (.leaf 414008 1048576) (.leaf 938296 1048576)))) (.leaf 86328 131072)) (.node (.node (.node (.leaf 53560 524288) (.leaf 315704 524288)) (.node (.node (.leaf 184632 1048576) (.node (.node (.leaf 708920 4194304) (.leaf 2806072 4194304)) (.leaf 1757496 2097152))) (.node (.leaf 446776 1048576) (.leaf 971064 1048576)))) (.node (.leaf 119096 262144) (.node (.node (.node (.node (.leaf 250168 4194304) (.leaf 2347320 4194304)) (.node (.node (.leaf 1298744 8388608) (.leaf 5493048 8388608)) (.node (.node (.leaf 3395896 16777216) (.leaf 11784504 16777216)) (.leaf 7590200 8388608)))) (.node (.leaf 774456 2097152) (.leaf 1823032 2097152))) (.leaf 512312 524288)))))) (.node (.node (.node (.node (.leaf 12600 262144) (.node (.leaf 143672 524288) (.node (.leaf 405816 1048576) (.node (.node (.leaf 930104 4194304) (.leaf 3027256 4194304)) (.node (.leaf 1978680 4194304) (.leaf 4075832 4194304)))))) (.leaf 78136 131072)) (.node (.leaf 45368 131072) (.leaf 110904 131072))) (.node (.leaf 28984 65536) (.node (.node (.node (.node (.node (.node (.leaf 61752 4194304) (.node (.leaf 2158904 8388608) (.leaf 6353208 8388608))) (.leaf 1110328 2097152)) (.node (.leaf 586040 2097152) (.leaf 1634616 2097152))) (.leaf 323896 524288)) (.node (.leaf 192824 524288) (.leaf 454968 524288))) (.node (.leaf 127288 262144) (.node (.leaf 258360 524288) (.node (.node (.node (.leaf 520504 4194304) (.leaf 2617656 4194304)) (.leaf 1569080 2097152)) (.leaf 1044792 1048576))))))))) (.leaf 2360 4096)) (.node (.node (.leaf 1336 8192) (.leaf 5432 8192)) (.node (.node (.node (.leaf 3384 32768) (.leaf 19768 32768)) (.leaf 11576 16384)) (.leaf 7480 8192)))) (.node (.leaf 824 2048) (.node (.node (.leaf 1848 8192) (.node (.leaf 5944 16384) (.node (.node (.node (.leaf 14136 131072) (.node (.leaf 79672 262144) (.node (.leaf 210744 524288) (.node (.node (.leaf 472888 2097152) (.node (.leaf 1521464 4194304) (.leaf 3618616 4194304))) (.leaf 997176 1048576))))) (.node (.leaf 46904 131072) (.node (.leaf 112440 262144) (.leaf 243512 262144)))) (.leaf 30520 32768)))) (.node (.leaf 3896 8192) (.node (.node (.node (.node (.leaf 7992 131072) (.leaf 73528 131072)) (.node (.node (.leaf 40760 262144) (.leaf 171832 262144)) (.node (.leaf 106296 262144) (.node (.leaf 237368 524288) (.node (.node (.leaf 499512 2097152) (.leaf 1548088 2097152)) (.node (.leaf 1023800 2097152) (.leaf 2072376 2097152))))))) (.leaf 24376 32768)) (.node (.leaf 16184 32768) (.leaf 32568 32768)))))))) (.node (.node (.node (.node (.node (.leaf 184 8192) (.leaf 4280 8192)) (.leaf 2232 4096)) (.leaf 1208 2048)) (.node (.leaf 696 2048) (.node (.node (.node (.leaf 1720 16384) (.leaf 9912 16384)) (.leaf 5816 8192)) (.leaf 3768 4096)))) (.node (.node (.node (.node (.leaf 440 8192) (.node (.leaf 4536 16384) (.node (.node (.leaf 12728 65536) (.node (.node (.node (.leaf 45496 524288) (.leaf 307640 524288)) (.leaf 176568 262144)) (.node (.leaf 111032 262144) (.node (.node (.leaf 242104 1048576) (.node (.leaf 766392 2097152) (.leaf 1814968 2097152))) (.leaf 504248 524288))))) (.node (.leaf 29112 65536) (.node (.leaf 61880 131072) (.leaf 127416 131072)))))) (.node (.leaf 2488 8192) (.leaf 6584 8192))) (.node (.node (.node (.node (.leaf 1464 32768) (.leaf 17848 32768)) (.node (.node (.node (.leaf 9656 131072) (.leaf 75192 131072)) (.leaf 42424 65536)) (.node (.leaf 26040 65536) (.leaf 58808 65536)))) (.node (.node (.node (.leaf 5560 65536) (.leaf 38328 65536)) (.node (.leaf 21944 65536) (.leaf 54712 65536))) (.leaf 13752 16384))) (.node (.node (.node (.leaf 3512 32768) (.leaf 19896 32768)) (.leaf 11704 16384)) (.node (.leaf 7608 16384) (.leaf 15800 16384))))) (.leaf 952 1024)))) (.leaf 120 128)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check24 : coverTrie24.check 24 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie24_cylinders :
    coverTrie24.cylinders =
      leavesGroup24.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup24_shape :
    (leavesGroup24.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup24, leavesGlobal24_01, leavesGlobal24_02, leavesGlobal24_03, leavesGlobal24_04, leavesGlobal24_05, leavesGlobal24_06, leavesGlobal24_07, leavesGlobal24_08, leavesGlobal24_09, leavesGlobal24_10, leavesGlobal24_11, List.all_append,
    leavesGlobal_shape_of leavesChunk24_01_shape.2 table24_01_shape,
    leavesGlobal_shape_of leavesChunk24_02_shape.2 table24_02_shape,
    leavesGlobal_shape_of leavesChunk24_03_shape.2 table24_03_shape,
    leavesGlobal_shape_of leavesChunk24_04_shape.2 table24_04_shape,
    leavesGlobal_shape_of leavesChunk24_05_shape.2 table24_05_shape,
    leavesGlobal_shape_of leavesChunk24_06_shape.2 table24_06_shape,
    leavesGlobal_shape_of leavesChunk24_07_shape.2 table24_07_shape,
    leavesGlobal_shape_of leavesChunk24_08_shape.2 table24_08_shape,
    leavesGlobal_shape_of leavesChunk24_09_shape.2 table24_09_shape,
    leavesGlobal_shape_of leavesChunk24_10_shape.2 table24_10_shape,
    leavesGlobal_shape_of leavesChunk24_11_shape.2 table24_11_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global24 :
    (leavesGroup24.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup24, List.all_append,
    leavesGlobal24_01_all endsAt endsAt_natAbs table24_01_endsAt,
    leavesGlobal24_02_all endsAt endsAt_natAbs table24_02_endsAt,
    leavesGlobal24_03_all endsAt endsAt_natAbs table24_03_endsAt,
    leavesGlobal24_04_all endsAt endsAt_natAbs table24_04_endsAt,
    leavesGlobal24_05_all endsAt endsAt_natAbs table24_05_endsAt,
    leavesGlobal24_06_all endsAt endsAt_natAbs table24_06_endsAt,
    leavesGlobal24_07_all endsAt endsAt_natAbs table24_07_endsAt,
    leavesGlobal24_08_all endsAt endsAt_natAbs table24_08_endsAt,
    leavesGlobal24_09_all endsAt endsAt_natAbs table24_09_endsAt,
    leavesGlobal24_10_all endsAt endsAt_natAbs table24_10_endsAt,
    leavesGlobal24_11_all endsAt endsAt_natAbs table24_11_endsAt, Bool.and_self]

theorem path_all_group24 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 24) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie24) (r := 24)
      (d := 5) (z := z) trie_check24 hz
  rw [coverTrie24_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup24_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global24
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

#print axioms trie_check24
#print axioms coverTrie24_cylinders
#print axioms leavesGroup24_shape
#print axioms all_leaves_global24
#print axioms path_all_group24

end R329Forest
